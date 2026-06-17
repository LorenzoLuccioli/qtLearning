import Formalization.NC3.SkipLeap
import Mathlib.Tactic.LinearCombination

/-!
# `area`/`skew` on `NC3`

Shows `(area, skew)` and `(area, bounce)` are equidistributed on `NC3 n` by rewriting the
triple/nonnested/nested contributions and matching the resulting sums.
-/

open Finset

namespace NC3

variable {n : ℕ}

/-- Define `S_Triples` as the sum of q^area t^skew over triples in `NC3 n`. -/
def S_Triples (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ i ∈ range (n - 2),
    ∑ j ∈ range (n - 2),
      ∑ k ∈ range (n - 2), if i + j + k ≤ n - 3 then q ^ (2 * j + k) * t ^ (n - 3 - i - j) else 0

/-- Define `S_NonNested` as the sum of q^area t^skew over nonnested pairs in `NC3 n`. -/
def S_NonNested (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ x ∈ P_set_simple n, q ^ (x 1 + x 3) * t ^ (2 * x 0 + x 1 + x 2 + 2)

/-- Define `S_Nested` as the sum of q^area t^skew over nested pairs in `NC3 n`. -/
def S_Nested (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ x ∈ P_set_simple n, q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 0 + x 1)

/-- Define `reverse_vec` as the reversal of a vector of length 5. -/
def reverse_vec (x : Fin 5 → ℕ) : Fin 5 → ℕ :=
  x ∘ Fin.rev

/-- If `x` is in `P_set_simple`, then its reverse is also in `P_set_simple`. -/
lemma reverse_vec_mem (x : Fin 5 → ℕ) (hx : x ∈ P_set_simple n) : reverse_vec x ∈ P_set_simple n := by
  unfold P_set_simple at *
  simp +zetaDelta at *
  refine ⟨fun i ↦ by fin_cases i <;> exact hx.1 _, ?_⟩
  rw [← hx.2, Fin.sum_univ_five]
  simp [Fin.sum_univ_five, reverse_vec]
  ring

/-- Applying `reverse_vec` twice returns the original vector. -/
lemma reverse_vec_inv (x : Fin 5 → ℕ) : reverse_vec (reverse_vec x) = x := by
  exact funext fun i ↦ by fin_cases i <;> rfl

/-- `S_NonNested` equals `P_NL` using the `reverse_vec` bijection. -/
lemma S_NonNested_eq_P_NL (n : ℕ) (q t : ℕ) : S_NonNested n q t = P_NL n q t := by
  have h_idempotent : ∀ x : Fin 5 → ℕ, x ∈ P_set_simple n → reverse_vec (reverse_vec x) = x := by
    exact fun x a ↦ reverse_vec_inv x
  convert sum_bij (fun x _ ↦ reverse_vec x) _ _ _ _ using 2
  convert P_NL_eq_sum_P_set_simple n q t
  · exact fun a ha ↦ reverse_vec_mem a ha
  · grind
  · exact fun x hx ↦ ⟨_, reverse_vec_mem x hx, h_idempotent x hx⟩
  · exact fun x hx ↦ by
      unfold reverse_vec
      ring!

/-- `P_L` equals `t * S_Nested` using the `reverse_vec` bijection. -/
lemma P_L_eq_t_mul_S_Nested (n : ℕ) (q t : ℕ) : P_L n q t = t * S_Nested n q t := by
  convert P_L_eq_sum_P_set_simple n q t using 1
  unfold S_Nested
  rw [mul_sum _ _ _]
  refine' sum_bij (fun x hx ↦ reverse_vec x) _ _ _ _ <;> simp_all
  · exact fun a ha ↦ reverse_vec_mem a ha
  · exact fun a₁ ha₁ a₂ ha₂ h ↦ by
      ext i
      have := congr_fun h (Fin.rev i)
      fin_cases i <;> tauto
  · exact fun b hb ↦
      ⟨reverse_vec b, reverse_vec_mem b hb, by
        ext i
        fin_cases i <;> rfl⟩
  · simp +decide [reverse_vec]
    ring_nf
    tauto

/-- Define `S_Nested_expansion` as the sum over `j, k` of q^{2j+k} times geometric sums in t. -/
def S_Nested_expansion (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ j ∈ range (n - 2),
    ∑ k ∈ range (n - 2),
      q ^ (2 * j + k) * (∑ a ∈ range k, t ^ a) * (∑ b ∈ range (n - 2 - j - k), t ^ b)

/-- `S_Nested` equals `S_Nested_expansion` by regrouping the sum over `P_set_simple`. -/
lemma S_Nested_eq_expansion (n : ℕ) (q t : ℕ) : S_Nested n q t = S_Nested_expansion n q t := by
  have h_group :
    ∑ x ∈ P_set_simple n, q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 0 + x 1) =
      ∑ j ∈ range (n - 2),
        ∑ k ∈ range (n - 2),
          ∑ x ∈ (P_set_simple n).filter (fun x ↦ x 2 = j ∧ x 1 + x 3 + 1 = k),
            q ^ (2 * j + k) * t ^ (x 0 + x 1) := by
    simp +decide only [sum_sigma']
    refine' sum_bij (fun x hx ↦ ⟨x 2, x 1 + x 3 + 1, x⟩) _ _ _ _ <;> simp +decide
    · intro a ha
      have h_sum : a 0 + a 1 + a 2 + a 3 + a 4 = n - 4 := by
        unfold P_set_simple at ha
        simp_all +decide [Fin.sum_univ_five]
      rcases n with (_ | _ | _ | _ | n) <;> simp_all +arith +decide
      · unfold P_set_simple at ha
        aesop
      · unfold P_set_simple at ha
        aesop
      · unfold P_set_simple at ha
        aesop
      · unfold P_set_simple at ha
        simp_all +decide
      · constructor <;> omega
    · aesop
    · exact fun a ha ↦ Or.inl <| congr_arg _ <| by ring
  have h_inner :
    ∀ j k : ℕ,
      j < n - 2 →
        k < n - 2 →
          ∑ x ∈ (P_set_simple n).filter (fun x ↦ x 2 = j ∧ x 1 + x 3 + 1 = k),
              q ^ (2 * j + k) * t ^ (x 0 + x 1) =
            q ^ (2 * j + k) * (∑ a ∈ range k, t ^ a) * (∑ b ∈ range (n - 2 - j - k), t ^ b) := by
    intros j k hj hk
    have h_inner_sum :
      ∑ x ∈ (P_set_simple n).filter (fun x ↦ x 2 = j ∧ x 1 + x 3 + 1 = k), t ^ (x 0 + x 1) =
        (∑ a ∈ range k, t ^ a) * (∑ b ∈ range (n - 2 - j - k), t ^ b) := by
      have h_inner_sum :
        (P_set_simple n).filter (fun x ↦ x 2 = j ∧ x 1 + x 3 + 1 = k) =
          image
            (fun (ab : ℕ × ℕ) ↦ fun i ↦
              match i with
              | 0 => ab.2
              | 1 => ab.1
              | 2 => j
              | 3 => k - 1 - ab.1
              | 4 => n - 4 - ab.2 - ab.1 - j - (k - 1 - ab.1))
            ((range k).product (range (n - 2 - j - k))) := by
        ext x
        constructor
        · simp [P_set_simple]
          intro hx₁ hx₂ hx₃ hx₄
          use x 1, x 0
          simp_all +decide [Fin.sum_univ_five]
          refine' ⟨⟨by omega, _⟩, _⟩
          · omega
          · ext i
            fin_cases i <;> simp +decide [← hx₄, ← hx₂, ← hx₃]
            omega
        · simp +decide [P_set_simple]
          rintro a b ha hb rfl
          simp +decide [Fin.forall_fin_succ, Fin.sum_univ_succ]
          omega
      erw [h_inner_sum, sum_image]
      · erw [sum_product]
        simp +decide [mul_sum _ _ _, mul_comm, pow_add]
        simp +decide only [← mul_sum _ _ _, ← sum_mul]
      · intro x hx y hy
        simp +decide [funext_iff, Fin.forall_fin_succ]
        grind
    simp +decide only [← mul_sum _ _ _, h_inner_sum]
    ring
  exact h_group.trans
      (sum_congr rfl fun j hj ↦
        sum_congr rfl fun k hk ↦ h_inner j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk))

/-- Define `S_Triples_expansion_correct` and prove equality to `S_Triples`. -/
def S_Triples_expansion_correct (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ j ∈ range (n - 2),
    ∑ k ∈ range (n - 2),
      if j + k ≤ n - 3 then
        q ^ (2 * j + k) * t ^ k * (∑ i ∈ range (n - 2), if i ≤ n - 3 - j - k then t ^ i else 0)
      else 0

lemma S_Triples_eq_expansion_correct (n : ℕ) (q t : ℕ) :
    S_Triples n q t = S_Triples_expansion_correct n q t := by
  unfold S_Triples_expansion_correct S_Triples
  ring_nf
  simp [mul_assoc, mul_comm, mul_left_comm, Nat.sub_sub]
  refine'
    Finset.sum_comm.trans
      (sum_congr rfl fun i hi ↦ Finset.sum_comm.trans (sum_congr rfl fun j hj ↦ _))
  split_ifs <;> simp_all [add_comm, add_left_comm, mul_sum _ _ _, sum_ite]
  · refine' sum_bij (fun x hx ↦ n - (i + (x + 3)) - j) _ _ _ _ <;> simp_all [Nat.sub_sub]
    · omega
    · intros
      omega
    · exact fun b hb₁ hb₂ ↦ ⟨n - (i + (j + 3)) - b, ⟨by omega, by omega⟩, by omega⟩
    · intro a ha h
      have : n - (i + (a + 3)) = (n - (i + (a + 3) + j)) + j := by omega
      rw [this]
      ring_nf
      aesop
  · omega

/-- Define `T_L_expansion` and prove equality to `T_L`. -/
def T_L_expansion (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ j ∈ range (n - 2),
    ∑ k ∈ range (n - 2),
      if j + k ≤ n - 3 then
        q ^ (2 * j + k) * (∑ i ∈ range (n - 2), if i ≤ n - 3 - j - k then t ^ i else 0)
      else 0

lemma T_L_eq_expansion (n : ℕ) (q t : ℕ) : T_L n q t = T_L_expansion n q t := by
  unfold T_L_expansion
  simp +decide only [mul_comm, mul_sum _ _ _]
  refine' Finset.sum_comm.trans (sum_congr rfl fun i hi ↦ Finset.sum_comm.trans _)
  refine' sum_congr rfl fun j hj ↦ _
  split_ifs <;> simp_all +decide [Nat.sub_sub, add_assoc, mul_comm]
  · exact sum_congr rfl fun x hx ↦ by split_ifs <;> omega
  · intros
    omega

/-- Prove the identity `t^k + \sum_{i < k} t^i = 1 + t * \sum_{i < k} t^i`. -/
lemma geometric_sum_identity (k t : ℕ) :
    t ^ k + (∑ a ∈ range k, t ^ a) = 1 + t * (∑ a ∈ range k, t ^ a) :=
  Nat.recOn k (by norm_num) fun n ih ↦ by
    simp [sum_range_succ, pow_succ'] at *
    linarith

/-- Prove that `S_Triples + S_Nested = T_L + t * S_Nested` using the expansions and
 geometric sum identity. -/
lemma S_Triples_add_S_Nested_eq (n : ℕ) (q t : ℕ) :
    S_Triples n q t + S_Nested n q t = T_L n q t + t * S_Nested n q t := by
  have h_expand :
    ∀ (j k : ℕ),
      j + k ≤ n - 3 →
        q ^ (2 * j + k) * t ^ k * (∑ i ∈ range (n - 2), if i ≤ n - 3 - j - k then t ^ i else 0) +
            q ^ (2 * j + k) * (∑ a ∈ range k, t ^ a) *
              (∑ i ∈ range (n - 2), if i ≤ n - 3 - j - k then t ^ i else 0) =
          q ^ (2 * j + k) * (∑ i ∈ range (n - 2), if i ≤ n - 3 - j - k then t ^ i else 0) +
            t * q ^ (2 * j + k) * (∑ a ∈ range k, t ^ a) *
              (∑ i ∈ range (n - 2), if i ≤ n - 3 - j - k then t ^ i else 0) := by
    intro j k hk
    linear_combination
      geometric_sum_identity k t * q ^ (2 * j + k) *
        ∑ i ∈ range (n - 2), if i ≤ n - 3 - j - k then t ^ i else 0
  convert sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ h_expand j k ?_ using 1
  rotate_left 2
  · exact range (n - 2)
  · exact fun j ↦ filter (fun k ↦ j + k ≤ n - 3) (range (n - 2))
  · simp_all only [mem_range, mem_filter]
  · convert
      congr_arg₂ (· + ·) (S_Triples_eq_expansion_correct n q t) (S_Nested_eq_expansion n q t) using 1
    unfold S_Triples_expansion_correct S_Nested_expansion
    simp only [sum_add_distrib, sum_filter, Nat.add_left_cancel_iff]
    refine' sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ _
    split_ifs
    · simp_all only [Nat.sub_sub, sum_ite, not_le, sum_const_zero, add_zero, mem_range,
        mul_eq_mul_left_iff, mul_eq_zero, Nat.pow_eq_zero, ne_eq, Nat.add_eq_zero_iff,
        OfNat.ofNat_ne_zero, false_or, not_and, sum_eq_zero_iff]
      rw [show n - (3 + i + j) = n - (2 + i + j) - 1 by omega]
      simp only [Nat.sub_sub]
      rw [show n - (2 + i + j + 1) = n - (2 + i + j) - 1 by omega]
      simp only [sum_filter]
      rw [show n - (2 + i + j) = n - (2 + i + j) - 1 + 1 by omega]
      simp only [add_tsub_cancel_right, sum_range_succ]
      rw [← sum_range_add_sum_Ico _ (show n - (2 + i + j) - 1 ≤ n - 2 from by omega)]
      simp only [sum_Ico_eq_sum_range, add_le_iff_nonpos_right, nonpos_iff_eq_zero, sum_ite_eq',
        mem_range, tsub_pos_iff_lt, add_zero]
      refine Or.inl ?_
      rw [sum_congr rfl fun x hx ↦ if_pos <| mem_range_le hx, if_pos <| by omega]
    · simp_all only [Nat.sub_sub, sum_ite, not_le, sum_const_zero, add_zero, mem_range, zero_eq_mul,
        mul_eq_zero, Nat.pow_eq_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_or,
        not_and, sum_eq_zero_iff]
      exact Or.inr fun x hx ↦ False.elim <| hx.not_ge <| Nat.sub_le_of_le_add <| by omega
  · convert congr_arg₂ (· + ·) (T_L_eq_expansion n q t)
        (congr_arg (fun x ↦ t * x) (S_Nested_eq_expansion n q t)) using 1
    unfold T_L_expansion S_Nested_expansion
    simp only [mul_comm, mul_sum, mul_ite, zero_mul, mul_left_comm, mul_zero, sum_add_distrib,
      sum_filter, Nat.add_left_cancel_iff]
    refine' sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ _
    split_ifs
    · simp only [add_comm, Nat.sub_sub, add_left_comm]
      rw [← sum_filter]
      congr 1 with a
      simp
      omega
    · simp only [add_comm, Nat.sub_sub, add_left_comm]
      rw [Nat.sub_eq_zero_of_le (by omega), sum_range_zero]

/-- Prove that the sum of q^area t^skew over triples equals `S_Triples`. -/
lemma sum_triples_skew_eq_S_Triples (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.area) * t ^ (P.skew) = S_Triples n q t := by
  have h_triples :
    ∀ P : NC3 n,
      is_triple P →
        q ^ (P.area) * t ^ (P.skew) =
          q ^ (2 * (triple_to_TL_func P).2.1 + (triple_to_TL_func P).2.2) *
            t ^ (n - 3 - (triple_to_TL_func P).1 - (triple_to_TL_func P).2.1) := by
    intro P hP
    simp [triple_to_TL_func]
    cases P <;> simp_all +decide [area, skew]
    · congr 2 <;> norm_num [Nat.sub_sub] <;> omega
    · cases hP
    · cases hP
  have h1 :
    (∑ P : NC3 n with is_triple P, q ^ P.area * t ^ P.skew) =
      ∑ x ∈ image (fun P : NC3 n ↦ P.triple_to_TL_func) (filter (fun P : NC3 n ↦ P.is_triple) univ),
        q ^ (2 * x.2.1 + x.2.2) * t ^ (n - 3 - x.1 - x.2.1) := by
    rw [sum_image]
    · exact sum_congr rfl fun x hx ↦ h_triples x <| Finset.mem_filter.mp hx |>.2
    · intro P hP Q hQ h_eq
      have := triple_to_TL_inv P
      have := triple_to_TL_inv Q
      aesop
  have h2 :
    (image (fun P : NC3 n ↦ P.triple_to_TL_func) {P : NC3 n | P.is_triple}) =
      (filter (fun x : ℕ × ℕ × ℕ ↦ x.1 + x.2.1 + x.2.2 ≤ n - 3)
        (range (n - 2) ×ˢ range (n - 2) ×ˢ range (n - 2))) := by
    ext ⟨i, j, k⟩
    simp [triple_to_TL_func]
    constructor
    · rintro ⟨P, hP, h⟩
      rcases P with (_ | _ | _ | P) <;> simp_all +decide
      omega
      · cases hP
      · contradiction
      · cases hP
    · intro h
      use triple (n - i - j - k - 2) (n - i - j - 1) (n - i)
      simp +zetaDelta at *
      exact ⟨by tauto, by omega, by omega, by omega⟩
  rw [h1, h2]
  unfold S_Triples
  simp +decide [sum_filter, sum_product]

/-- For a nonnested partition `P`, q^area t^skew equals the term in `S_NonNested`.
-/
lemma nonnested_skew_val (q t : ℕ) (P : NC3 n) (hP : is_nonnested P) :
    let x := nonnested_to_vec' P
    q ^ (P.area) * t ^ (P.skew) = q ^ (x 1 + x 3) * t ^ (2 * x 0 + x 1 + x 2 + 2) := by
  rcases P with (_ | _ | _ | _ | _ | P) <;> simp_all +arith +decide
  all_goals cases hP
  unfold area skew
  simp +arith +decide [*]
  unfold nonnested_to_vec'
  simp +arith +decide [*]
  congr 2 <;> omega

/-- The sum of q^area t^skew over nonnested partitions equals `S_NonNested`. -/
lemma sum_nonnested_skew_eq_S_NonNested (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.skew) =
      S_NonNested n q t := by
  apply sum_bij (fun P hP ↦ nonnested_to_vec' P)
  · exact fun P hP ↦ nonnested_to_vec'_mem P (Finset.mem_filter.mp hP |>.2)
  · intro P hP Q hQ h_eq
    have := nonnested_to_vec'_inv P (by simpa using hP)
    have := nonnested_to_vec'_inv Q (by simpa using hQ)
    aesop
  · exact fun x hx ↦
      ⟨_, Finset.mem_filter.mpr ⟨mem_univ _, vec_to_nonnested'_is_nonnested x hx⟩,
        vec_to_nonnested'_inv x hx⟩
  · intros P hP
    exact (nonnested_skew_val q t P (by grind))

/-- For a nested partition `P`, q^area t^skew equals the term in `S_Nested`. -/
lemma nested_skew_val (q t : ℕ) (P : NC3 n) (hP : is_nested P) :
    let x := nested_to_vec' P
    q ^ (P.area) * t ^ (P.skew) = q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 0 + x 1) := by
  rcases P with (_ | _ | ⟨a, b, c, d, h, h1, h2, h3, h4, hn⟩)
  · cases hP
  · cases hP
  · congr <;> simp +arith +decide [*, nested_to_vec', area, skew] <;> omega

/-- The sum of q^area t^skew over nested partitions equals `S_Nested`. -/
lemma sum_nested_skew_eq_S_Nested (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.area) * t ^ (P.skew) = S_Nested n q t := by
  refine' sum_bij (fun P hP ↦ nested_to_vec' P) _ _ _ _ <;> simp +decide
  · exact fun a ha ↦ nested_to_vec'_mem a ha
  · refine fun a₁ ha₁ a₂ ha₂ h ↦ ?_
    have := nested_to_vec'_inv a₁ ha₁
    have := nested_to_vec'_inv a₂ ha₂
    aesop
  · intro b hb
    use vec_to_nested' b hb
    unfold vec_to_nested' nested_to_vec' at *
    unfold P_set_simple at hb
    simp_all
    unfold is_nested
    simp at *
    ext i
    fin_cases i <;> simp [Nat.sub_sub]
    simp_all [Fin.sum_univ_five]
    omega
  · exact fun a ha ↦ nested_skew_val q t a ha

/-- The `area` and `skew` statistics are equidistributed with the `area` and
`bounce` statistics on `NC3 n`. -/
lemma area_skew_equallyDistributed (n : ℕ) :
    EquallyDistributed₂ (area (n := n)) (bounce) (area (n := n)) (skew) := by
  have h_sum :
    ∀ q t : ℕ,
      (∑ P : NC3 n, q ^ (P.area) * t ^ (P.bounce)) = (∑ P : NC3 n, q ^ (P.area) * t ^ (P.skew)) := by
    intro q t
    have h_split :
      (∑ P : NC3 n, q ^ (P.area) * t ^ (P.bounce)) =
        (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.area) * t ^ (P.bounce)) +
            (∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.bounce)) +
          (∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.area) * t ^ (P.bounce)) := by
      rw [← sum_union, ← sum_union]
      · rw [← univ_eq_union]
      · simp only [disjoint_left, mem_union, mem_filter, mem_univ, true_and]
        rintro P (hP | hP) <;> unfold is_nested at *
        · apply Aesop.BuiltinRules.not_intro
          intro a
          split at a
          next x a_1 b c d h h1 h2 h3 h4 hn =>
            simp_all only
            exact hP
          next x x_1 => simp_all only [implies_true]
        · apply Aesop.BuiltinRules.not_intro
          intro a
          split at a
          next x a_1 b c d h h1 h2 h3 h4 hn =>
            simp_all only
            exact hP
          next x x_1 => simp_all only [implies_true]
      · simp only [disjoint_left, mem_filter, mem_univ, is_triple, true_and, is_nonnested]
        rintro (_ | _ | _) <;> tauto
    have h_split_skew :
      (∑ P : NC3 n, q ^ (P.area) * t ^ (P.skew)) =
        (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.area) * t ^ (P.skew)) +
            (∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.skew)) +
          (∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.area) * t ^ (P.skew)) := by
      rw [← sum_union, ← sum_union]
      · congr with P
        simp only [mem_univ, union_assoc, mem_union, mem_filter, is_triple, true_and, is_nonnested,
          is_nested, true_iff]
        cases P <;> simp +decide
      · simp only [disjoint_left, mem_union, mem_filter, mem_univ, true_and]
        rintro P (h | h) <;> unfold is_nested
        · unfold is_triple at h
          apply Aesop.BuiltinRules.not_intro
          intro a
          split at h
          next x a_1 b c h_1 h1 h2 hn =>
            split at a
            next x_1 a_2 b_1 c_1 d h_2 h1_1 h2_1 h3 h4 hn_1 heq => simp_all only [reduceCtorEq]
            next x_1 x_2 => simp_all only [reduceCtorEq, implies_true]
          next x x_1 =>
            split at a
            next x_2 a_1 b c d h_1 h1 h2 h3 h4 hn => simp_all only
            next x_2 x_3 => simp_all only [implies_true]
        · apply Aesop.BuiltinRules.not_intro
          intro a
          split at a
          next x a_1 b c d h_1 h1 h2 h3 h4 hn =>
            simp_all only
            exact h
          next x x_1 => simp_all only [implies_true]
      · simp only [disjoint_left, mem_filter, mem_univ, is_triple, true_and, is_nonnested]
        rintro (_ | _ | _) <;> tauto
    have h_triple :
      (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.area) * t ^ (P.bounce)) = T_L n q t :=
      sum_triples_lhs_eq n q t
    have h_nonnested :
      (∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.bounce)) =
        P_NL n q t :=
      sum_nonnested_lhs_eq n q t
    have h_nested :
      (∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.area) * t ^ (P.bounce)) = P_L n q t :=
      sum_nested_lhs_eq n q t
    have h_triple_skew :
      (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.area) * t ^ (P.skew)) =
        S_Triples n q t :=
      sum_triples_skew_eq_S_Triples n q t
    have h_nonnested_skew :
      (∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.skew)) =
        S_NonNested n q t :=
      sum_nonnested_skew_eq_S_NonNested n q t
    have h_nested_skew :
      (∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.area) * t ^ (P.skew)) =
        S_Nested n q t :=
      sum_nested_skew_eq_S_Nested n q t
    have h_S_NonNested_eq_P_NL : S_NonNested n q t = P_NL n q t := S_NonNested_eq_P_NL n q t
    have h_P_L_eq_t_mul_S_Nested : P_L n q t = t * S_Nested n q t := P_L_eq_t_mul_S_Nested n q t
    have h_S_Triples_add_S_Nested_eq :
      S_Triples n q t + S_Nested n q t = T_L n q t + t * S_Nested n q t :=
      S_Triples_add_S_Nested_eq n q t
    omega
  exact (equallyDistributed₂_iff_qtPoly_eq area bounce area skew).mpr h_sum

open Narayana

/-- The `area` and `skew` statistics are a Narayana pair. -/
theorem area_skew_pair (n : ℕ) : pair 3 n (area (n := n + 2)) skew :=
  pair_of_equallyDistributed₂ _ _ _ _ (area_bounce_pair _) (area_skew_equallyDistributed _)
end NC3
