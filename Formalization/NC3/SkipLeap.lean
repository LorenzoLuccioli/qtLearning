import Formalization.NC3.AreaBounce
import Mathlib.Tactic.FinCases

/-!
# `skip`/`leap` on `NC3`

Provides an explicit involution swapping `skip` and `leap`, and a generating-function proof
that `(area, bounce)` and `(skip, leap)` are equidistributed on `NC3 n`.
-/


open Finset

namespace NC3

variable {n : ℕ}

section Swap

/-- A bijection swapping the `skip` and `leap` statistics. -/
def skip_leap_bij : NC3 n → NC3 n
  | triple a b c .. => triple (c - b) (c - a) c
  | nonnested_pair a b c d .. => nested_pair (d - c) d (b + d - a - c) (d - a)
  | nested_pair a b c d .. => nonnested_pair (b - d) (c + b - a - d) (b - a) b

/-- The **swapping bijection** for the `skip` and `leap` statistics. -/
def skip_leap_equiv : NC3 n ≃ NC3 n :=
  { toFun := skip_leap_bij
    invFun := skip_leap_bij
    left_inv p := by
      cases p <;>
        { simp_rw [skip_leap_bij]
          congr
          all_goals { omega
          }
        }
    right_inv p := by
      cases p <;>
        { simp_rw [skip_leap_bij]
          congr
          all_goals { omega
          }
        } }

/-- `skip_leap_equiv` is a bijection that swaps the skip and leap statistics. -/
theorem skip_leap_swap (p : NC3 n) :
    (skip_leap_equiv p).skip = p.leap ∧ (skip_leap_equiv p).leap = p.skip := by
  simp only [skip, Equiv.coe_fn_mk, skip_leap_bij, leap, skip_leap_equiv]
  rcases p with (_ | _ | _)
  · grind
  · grind
  · simp
    omega

end Swap

section Pair

def T_L (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ i ∈ range (n - 2),
    ∑ j ∈ range (n - 2),
      ∑ k ∈ range (n - 2), if i + j + k ≤ n - 3 then q ^ (2 * j + k) * t ^ i else 0

def T_R (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ i ∈ range (n - 2),
    ∑ j ∈ range (n - 2),
      ∑ k ∈ range (n - 2), if i + j + k ≤ n - 3 then q ^ (j + k) * t ^ (n - 3 - i - j) else 0

def P_NL (n : ℕ) (q t : ℕ) : ℕ :=
  ∑
    x ∈
      ((univ : Finset (Fin 5)).pi (fun _ ↦ range (n - 3))).filter
        (fun x ↦ ∑ i, x i (mem_univ i) = n - 4),
    q ^ (x 1 (mem_univ 1) + x 3 (mem_univ 3)) *
      t ^ (x 2 (mem_univ 2) + x 3 (mem_univ 3) + 2 * x 4 (mem_univ 4) + 2)

def P_L (n : ℕ) (q t : ℕ) : ℕ :=
  ∑
    y ∈
      ((univ : Finset (Fin 5)).pi (fun _ ↦ range (n - 3))).filter
        (fun y ↦ ∑ i, y i (mem_univ i) = n - 4),
    q ^ (y 1 (mem_univ 1) + 2 * y 2 (mem_univ 2) + y 3 (mem_univ 3) + 1) *
      t ^ (y 3 (mem_univ 3) + y 4 (mem_univ 4) + 1)

def P_NR (n : ℕ) (q t : ℕ) : ℕ :=
  ∑
    x ∈
      ((univ : Finset (Fin 5)).pi (fun _ ↦ range (n - 3))).filter
        (fun x ↦ ∑ i, x i (mem_univ i) = n - 4),
    q ^ (x 1 (mem_univ 1) + x 3 (mem_univ 3)) *
      t ^ (x 0 (mem_univ 0) + x 1 (mem_univ 1) + 2 * x 2 (mem_univ 2) + 2)

def P_R (n : ℕ) (q t : ℕ) : ℕ :=
  ∑
    y ∈
      ((univ : Finset (Fin 5)).pi (fun _ ↦ range (n - 3))).filter
        (fun y ↦ ∑ i, y i (mem_univ i) = n - 4),
    q ^ (y 1 (mem_univ 1) + 2 * y 2 (mem_univ 2) + y 3 (mem_univ 3) + 2) *
      t ^ (y 0 (mem_univ 0) + y 1 (mem_univ 1))

def T_L_ge (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ i ∈ range (n - 2),
    ∑ j ∈ range (n - 2),
      ∑ k ∈ range (n - 2), if i + j + k ≤ n - 3 ∧ i ≥ j then q ^ (2 * j + k) * t ^ i else 0

def T_L_lt (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ i ∈ range (n - 2),
    ∑ j ∈ range (n - 2),
      ∑ k ∈ range (n - 2), if i + j + k ≤ n - 3 ∧ i < j then q ^ (2 * j + k) * t ^ i else 0

def T_R_ge (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ i ∈ range (n - 2),
    ∑ j ∈ range (n - 2),
      ∑ k ∈ range (n - 2),
        if i + j + k ≤ n - 3 ∧ j ≥ k then q ^ (j + k) * t ^ (n - 3 - i - j) else 0

def T_R_lt (n : ℕ) (q t : ℕ) : ℕ :=
  ∑ i ∈ range (n - 2),
    ∑ j ∈ range (n - 2),
      ∑ k ∈ range (n - 2),
        if i + j + k ≤ n - 3 ∧ j < k then q ^ (j + k) * t ^ (n - 3 - i - j) else 0

lemma T_L_split (n : ℕ) (q t : ℕ) : T_L n q t = T_L_ge n q t + T_L_lt n q t := by
  unfold T_L T_L_ge T_L_lt
  have h_split :
    ∀ i j k : ℕ,
      (if i + j + k ≤ n - 3 then q ^ (2 * j + k) * t ^ i else 0) =
        (if i + j + k ≤ n - 3 ∧ i ≥ j then q ^ (2 * j + k) * t ^ i else 0) +
          (if i + j + k ≤ n - 3 ∧ i < j then q ^ (2 * j + k) * t ^ i else 0) :=
    by grind
  simp [h_split, sum_add_distrib]

lemma T_R_split (n : ℕ) (q t : ℕ) : T_R n q t = T_R_ge n q t + T_R_lt n q t := by
  unfold T_R T_R_ge T_R_lt
  simpa only [← sum_add_distrib] using
    sum_congr rfl fun i hi ↦
      sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ by split_ifs <;> omega

lemma T_L_ge_eq_T_R_ge (n : ℕ) (q t : ℕ) : T_L_ge n q t = T_R_ge n q t := by
  by_contra h_contra
  have h_bij :
    ∑
        x ∈
          ((range (n - 2)).product ((range (n - 2)).product (range (n - 2)))).filter
            (fun (x : ℕ × ℕ × ℕ) ↦ x.1 + x.2.1 + x.2.2 ≤ n - 3 ∧ x.1 ≥ x.2.1),
        q ^ (2 * x.2.1 + x.2.2) * t ^ x.1 =
      ∑
        x ∈
          ((range (n - 2)).product ((range (n - 2)).product (range (n - 2)))).filter
            (fun (x : ℕ × ℕ × ℕ) ↦ x.1 + x.2.1 + x.2.2 ≤ n - 3 ∧ x.2.1 ≥ x.2.2),
        q ^ (x.2.1 + x.2.2) * t ^ (n - 3 - x.1 - x.2.1) := by
    apply sum_bij (fun x hx ↦ (n - 3 - x.1 - x.2.1 - x.2.2, x.2.1 + x.2.2, x.2.1))
    · simp only [ge_iff_le, product_eq_sprod, mem_filter, mem_product, mem_range]
      omega
    · grind
    · simp only [ge_iff_le, product_eq_sprod, mem_filter, mem_product, mem_range, exists_prop,
        Prod.exists, and_imp, Prod.forall, Prod.mk.injEq]
      exact fun a a_1 b _ _ _ _ _ ↦ ⟨n - 3 - a_1 - a, b, a_1 - b, by omega⟩
    · simp only [ge_iff_le, product_eq_sprod, mem_filter, mem_product, and_imp, Prod.forall]
      intro a b c ha hb hc hab hba
      rw [show n - 3 - (n - 3 - a - b - c) - (b + c) = a by omega]
      ring
  convert h_contra _
  convert h_bij using 1
  · simp [sum_filter, sum_product, T_L_ge]
  · simp [sum_filter, sum_product, T_R_ge]

def T_L_set (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n - 2) ×ˢ range (n - 2) ×ˢ range (n - 2)).filter (fun x ↦ x.1 + x.2.1 + x.2.2 ≤ n - 3)

lemma T_L_eq_sum_T_L_set (n : ℕ) (q t : ℕ) :
    T_L n q t = ∑ x ∈ T_L_set n, q ^ (2 * x.2.1 + x.2.2) * t ^ x.1 := by
  simp [T_L, T_L_set, sum_product, sum_filter]

def triple_to_TL_func (P : NC3 n) : ℕ × ℕ × ℕ :=
  match P with
  | triple a b c .. => (n - c, c - b - 1, b - a - 1)
  | _ => (0, 0, 0)

def TL_to_triple_func (x : ℕ × ℕ × ℕ) (hx : x ∈ T_L_set n) : NC3 n := by
  let i := x.1
  let j := x.2.1
  let k := x.2.2
  let c_val := n - i
  let b_val := n - 1 - i - j
  let a_val := n - 2 - i - j - k
  have h3n : 3 ≤ n := by
    refine le_of_not_gt fun h ↦ ?_
    interval_cases n <;> simp_all [T_L_set]
  refine .triple a_val b_val c_val ?_ ?_ ?_ (Nat.sub_le _ _)
  · have h_a_val : n - i - j - k ≥ 3 := by
      have h_i_le_n_minus_3 : i + j + k ≤ n - 3 := mem_filter.mp hx |>.2
      have h_rearrange : n - (i + j + k) ≥ 3 := le_tsub_of_add_le_left (by omega)
      omega
    omega
  · have h_sum : i + j + k ≤ n - 3 := mem_filter.mp hx |>.2
    have h_add_one : i + j + k + 1 ≤ n - 2 := by
      rcases n with (_ | _ | _ | n) <;> simp_all +arith +decide
    omega
  · have h_j_pos : 1 + j ≥ 1 := Nat.le_add_right _ _
    have h_bval_lt_cval : n - 1 - i - j < n - i := by
      have h_simp : n - 1 - i - j = n - i - (1 + j) := by grind
      rw [h_simp]
      refine Nat.sub_lt (Nat.sub_pos_of_lt ?_) h_j_pos
      linarith [mem_filter.mp hx, Nat.sub_add_cancel h3n]
    exact h_bval_lt_cval

lemma triple_to_TL_mem (P : NC3 n) (hP : is_triple P) : triple_to_TL_func P ∈ T_L_set n := by
  simp only [T_L_set, triple_to_TL_func, mem_filter, mem_product, mem_range]
  rcases P with (_ | _ | ⟨a, b, c, hab, hbc, hca, hn⟩) <;> simp_all
  · omega
  · cases hP
  · omega

lemma triple_to_TL_inv (P : NC3 n) (hP : is_triple P) :
    TL_to_triple_func (triple_to_TL_func P) (triple_to_TL_mem P hP) = P := by
  cases P <;> simp [TL_to_triple_func, triple_to_TL_func]
  · omega
  · cases hP
  · cases hP

lemma T_R_eq_sum_T_L_set (n : ℕ) (q t : ℕ) :
    T_R n q t = ∑ x ∈ T_L_set n, q ^ (x.2.1 + x.2.2) * t ^ (n - 3 - x.1 - x.2.1) := by
  unfold T_R
  erw [sum_sigma']
  simp +decide [sum_ite, T_L_set]
  rw [sum_sigma']
  refine' sum_bij (fun x hx ↦ (x.fst.fst, x.fst.snd, x.snd)) _ _ _ _ <;> aesop

lemma sum_triples_lhs_eq (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.area) * t ^ (P.bounce) = T_L n q t := by
  have h_TL_def : T_L n q t = ∑ x ∈ T_L_set n, q ^ (2 * x.2.1 + x.2.2) * t ^ x.1 :=
    T_L_eq_sum_T_L_set n q t
  rw [h_TL_def,
    show
      T_L_set n =
        (univ.filter (fun P : NC3 n ↦ is_triple P)).image (fun P : NC3 n ↦ triple_to_TL_func P)
      from ?_]
  · rw [sum_image]
    · refine' sum_congr rfl fun P hP ↦ _
      cases P <;> simp_all [area, bounce, is_triple]
      unfold triple_to_TL_func
      simp [Nat.sub_sub]
      exact Or.inl (congr_arg _ (by omega))
    · intro P hP Q hQ h_eq
      have := triple_to_TL_inv P (by grind)
      have := triple_to_TL_inv Q (by grind)
      grind
  · ext x
    simp only [T_L_set, mem_filter, mem_product, mem_range, triple_to_TL_func, mem_image, mem_univ,
      true_and]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · use TL_to_triple_func x (by
            exact mem_filter.mpr
                ⟨mem_product.mpr
                    ⟨mem_range.mpr hx.1.1,
                      mem_product.mpr ⟨mem_range.mpr hx.1.2.1, mem_range.mpr hx.1.2.2⟩⟩,
                  hx.2⟩)
      unfold TL_to_triple_func
      exact ⟨by tauto, by ext <;> norm_num <;> omega⟩
    · rintro ⟨P, hP, rfl⟩
      cases P <;> simp_all [is_triple]
      omega

lemma triple_to_TL_eq_vals_rhs (q t : ℕ) (P : NC3 n) (hP : is_triple P) :
    let x := triple_to_TL_func P
    q ^ (P.skip) * t ^ (P.leap) = q ^ (x.2.1 + x.2.2) * t ^ (n - 3 - x.1 - x.2.1) := by
  unfold leap skip
  rcases P with (_ | _ | _) <;> simp_all +decide
  · unfold triple_to_TL_func
    simp +zetaDelta at *
    congr 2 <;> omega
  · cases hP
  · cases hP

lemma sum_triples_rhs_eq (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.skip) * t ^ (P.leap) = T_R n q t := by
  have hT_R_eq_T_L_set :
    T_R n q t = ∑ x ∈ T_L_set n, q ^ (x.2.1 + x.2.2) * t ^ (n - 3 - x.1 - x.2.1) :=
    T_R_eq_sum_T_L_set n q t
  have h_bij : (univ.filter (is_triple (n := n))).image (fun P ↦ triple_to_TL_func P) = T_L_set n := by
    ext ⟨i, j, k⟩
    simp [triple_to_TL_func]
    constructor <;> intro h
    · rcases h with ⟨⟨a, b, c, ha, hb, hc, hn⟩, h⟩
      simp_all +decide [T_L_set]
      · omega
      · cases h.1
      · cases h.1
    · use TL_to_triple_func (i, j, k) h
      simp [TL_to_triple_func]
      unfold T_L_set at h
      simp_all +decide [Nat.sub_sub]
      exact ⟨trivial, Nat.sub_sub_self (by grind), Nat.sub_eq_of_eq_add <| by grind,
          Nat.sub_eq_of_eq_add <| by grind⟩
  rw [hT_R_eq_T_L_set, ← h_bij, sum_image]
  · exact sum_congr rfl fun x hx ↦ triple_to_TL_eq_vals_rhs q t x (mem_filter.mp hx |>.2)
  · intro P hP Q hQ h_eq
    have := triple_to_TL_inv P (mem_filter.mp hP).2
    have := triple_to_TL_inv Q (mem_filter.mp hQ).2
    grind

def P_set_simple (n : ℕ) : Finset (Fin 5 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 5 ↦ range (n - 3))).filter (fun x ↦ ∑ i, x i = n - 4)

lemma P_NL_eq_sum_P_set_simple (n : ℕ) (q t : ℕ) :
    P_NL n q t = ∑ x ∈ P_set_simple n, q ^ (x 1 + x 3) * t ^ (x 2 + x 3 + 2 * x 4 + 2) := by
  simp [P_set_simple, P_NL]
  refine' sum_bij (fun x hx ↦ fun i ↦ x i (mem_univ i)) _ _ _ _ <;> simp
  · intro a₁ ha₁ ha₂ a₂ ha₃ ha₄ h
    ext i
    have := congr_fun h i
    grind
  · exact fun b hb₁ hb₂ ↦ ⟨fun i _ ↦ b i, ⟨hb₁, hb₂⟩, rfl⟩

def nonnested_to_vec' (P : NC3 n) : Fin 5 → ℕ :=
  match P with
  | nonnested_pair a b c d .. => fun i ↦
    match i with
    | 0 => a - 1
    | 1 => b - a - 1
    | 2 => c - b - 1
    | 3 => d - c - 1
    | 4 => n - d
  | _ => fun _ ↦ 0

def vec_to_nonnested' (x : Fin 5 → ℕ) (hx : x ∈ P_set_simple n) : NC3 n := by
  let a_val := x 0 + 1
  let b_val := x 0 + x 1 + 2
  let c_val := x 0 + x 1 + x 2 + 3
  let d_val := x 0 + x 1 + x 2 + x 3 + 4
  refine nonnested_pair a_val b_val c_val d_val ?_ ?_ ?_ ?_ ?_ ?_ <;> try omega
  rcases n with (_ | _ | _ | _ | _ | n) <;> simp_all +arith
  all_goals
    unfold P_set_simple at hx
    simp_all [Fin.sum_univ_five]
  · aesop
  · grind

lemma nonnested_to_vec'_mem (P : NC3 n) (hP : is_nonnested P) :
    nonnested_to_vec' P ∈ P_set_simple n := by
  unfold P_set_simple
  cases P <;> simp_all [Fin.sum_univ_five, is_nonnested]
  unfold nonnested_to_vec'
  simp [Fin.forall_fin_succ]
  omega

lemma vec_to_nonnested'_is_nonnested (x : Fin 5 → ℕ) (hx : x ∈ P_set_simple n) :
    is_nonnested (vec_to_nonnested' x hx) := by simp [vec_to_nonnested', is_nonnested]

lemma nonnested_to_vec'_inv (P : NC3 n) (hP : is_nonnested P) :
    vec_to_nonnested' (nonnested_to_vec' P) (nonnested_to_vec'_mem P hP) = P := by
  cases P
  · cases hP
  · unfold vec_to_nonnested' nonnested_to_vec'
    norm_num
    omega
  · cases hP

lemma vec_to_nonnested'_inv (x : Fin 5 → ℕ) (hx : x ∈ P_set_simple n) :
    nonnested_to_vec' (vec_to_nonnested' x hx) = x := by
  funext i
  simp [nonnested_to_vec', vec_to_nonnested']
  fin_cases i <;> simp [Nat.sub_sub]
  simp_all [Fin.sum_univ_five, P_set_simple]
  omega

lemma nonnested_to_vec_eq_vals_lhs (q t : ℕ) (P : NC3 n) (hP : is_nonnested P) :
    let x := nonnested_to_vec' P
    q ^ (P.area) * t ^ (P.bounce) = q ^ (x 1 + x 3) * t ^ (x 2 + x 3 + 2 * x 4 + 2) := by
  cases P
  · tauto
  · simp [*, area, bounce, nonnested_to_vec']
    congr 2 <;> omega
  · cases hP

lemma sum_nonnested_lhs_eq (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.bounce) = P_NL n q t := by
  have h_sum_eq :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.bounce) =
      ∑ x ∈ P_set_simple n, q ^ (x 1 + x 3) * t ^ (x 2 + x 3 + 2 * x 4 + 2) := by
    refine' sum_bij (fun x hx ↦ nonnested_to_vec' x) _ _ _ _ <;> simp
    · exact fun a ha ↦ nonnested_to_vec'_mem a ha
    · intro a ha b hb h
      have := nonnested_to_vec'_inv a ha
      have := nonnested_to_vec'_inv b hb
      aesop
    · exact fun x hx ↦ ⟨_, vec_to_nonnested'_is_nonnested x hx, vec_to_nonnested'_inv x hx⟩
    · intros P hP
      apply nonnested_to_vec_eq_vals_lhs q t P hP
  exact h_sum_eq.trans (by rw [P_NL_eq_sum_P_set_simple])

lemma P_NR_eq_sum_P_set_simple (n : ℕ) (q t : ℕ) :
    P_NR n q t = ∑ x ∈ P_set_simple n, q ^ (x 1 + x 3) * t ^ (x 0 + x 1 + 2 * x 2 + 2) := by
  unfold P_NR P_set_simple
  convert rfl
  refine' sum_bij (fun x hx ↦ fun i _ ↦ x i) _ _ _ _ <;> simp
  · simp [funext_iff]
  · exact fun b hb₁ hb₂ ↦ ⟨fun i ↦ b i (mem_univ i), ⟨fun i ↦ hb₁ i, hb₂⟩, rfl⟩

def TL_lt_to_PR (n : ℕ) (x : ℕ × ℕ × ℕ) : Fin 5 → ℕ := fun idx ↦
  match idx with
  | 0 => 0
  | 1 => x.1
  | 2 => x.2.1 - x.1 - 1
  | 3 => x.1 + x.2.2
  | 4 => n - 3 - x.1 - x.2.1 - x.2.2

lemma nonnested_to_vec'_eq_vals_rhs (q t : ℕ) (P : NC3 n) (hP : is_nonnested P) :
    let x := nonnested_to_vec' P
    q ^ (P.skip) * t ^ (P.leap) = q ^ (x 1 + x 3) * t ^ (x 0 + x 1 + 2 * x 2 + 2) := by
  simp [nonnested_to_vec']
  rcases P with (_ | _ | ⟨a, b, c, d, h₁, h₂, h₃, h₄, h₅, h₆⟩)
  · cases hP
  · unfold skip leap
    simp [Nat.sub_sub]
    exact Or.inl (congr_arg _ (by omega))
  · cases hP

lemma sum_nonnested_rhs_eq (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.skip) * t ^ (P.leap) = P_NR n q t := by
  have h_bij :
    ∑ x ∈ P_set_simple n, q ^ (x 1 + x 3) * t ^ (x 0 + x 1 + 2 * x 2 + 2) =
      ∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.skip) * t ^ (P.leap) := by
    apply sum_bij vec_to_nonnested'
    · exact fun x hx ↦ mem_filter.mpr ⟨mem_univ _, vec_to_nonnested'_is_nonnested x hx⟩
    · intro a₁ ha₁ a₂ ha₂ h
      have := congr_arg (fun P ↦ nonnested_to_vec' P) h
      have := vec_to_nonnested'_inv a₁ ha₁
      have := vec_to_nonnested'_inv a₂ ha₂
      aesop
    · exact fun P hP ↦
        ⟨nonnested_to_vec' P, nonnested_to_vec'_mem P (mem_filter.mp hP).2,
          nonnested_to_vec'_inv P (mem_filter.mp hP).2⟩
    · intro x hx
      have :=
        nonnested_to_vec'_eq_vals_rhs q t (vec_to_nonnested' x hx)
          (vec_to_nonnested'_is_nonnested x hx)
      rw [this, vec_to_nonnested'_inv]
  rw [← h_bij, P_NR_eq_sum_P_set_simple]

def nested_to_vec' (P : NC3 n) : Fin 5 → ℕ :=
  match P with
  | nested_pair a b c d .. => fun i ↦
    match i with
    | 0 => a - 1
    | 1 => c - a - 1
    | 2 => d - c - 1
    | 3 => b - d - 1
    | 4 => n - b
  | _ => fun _ ↦ 0

def vec_to_nested' (x : Fin 5 → ℕ) (hx : x ∈ P_set_simple n) : NC3 n := by
  let a_val := x 0 + 1
  let c_val := x 0 + x 1 + 2
  let d_val := x 0 + x 1 + x 2 + 3
  let b_val := x 0 + x 1 + x 2 + x 3 + 4
  refine nested_pair a_val b_val c_val d_val ?_ ?_ ?_ ?_ ?_ ?_ <;> try omega
  unfold P_set_simple at hx
  have h_sum : x 0 + x 1 + x 2 + x 3 + x 4 = n - 4 := by
    have h_sum : ∑ i, x i = n - 4 := by aesop
    rw [← h_sum, Fin.sum_univ_five]
  rcases n with (_ | _ | _ | _ | n) <;> aesop

lemma nested_to_vec'_mem (P : NC3 n) (hP : is_nested P) : nested_to_vec' P ∈ P_set_simple n := by
  revert P
  unfold nested_to_vec' P_set_simple
  rintro (P | P | P) H <;> simp [Fin.sum_univ_succ, is_nested] at H ⊢
  constructor
  · rintro (_ | _ | _ | _ | _ | a) <;> norm_num <;> omega
  · grind

lemma nested_to_vec'_inv (P : NC3 n) (hP : is_nested P) :
    vec_to_nested' (nested_to_vec' P) (nested_to_vec'_mem P hP) = P := by
  cases P
  · cases hP
  · cases hP
  · norm_num [Fin.ext_iff, vec_to_nested', nested_to_vec']
    omega

lemma nested_to_vec_eq_vals_lhs (q t : ℕ) (P : NC3 n) (hP : is_nested P) :
    let x := nested_to_vec' P
    q ^ (P.area) * t ^ (P.bounce) = q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 3 + x 4 + 1) := by
  cases P <;> simp_all [is_nested]
  simp_all [nested_to_vec', area, bounce]
  congr 2 <;> omega

lemma P_L_eq_sum_P_set_simple (n : ℕ) (q t : ℕ) :
    P_L n q t = ∑ x ∈ P_set_simple n, q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 3 + x 4 + 1) := by
  unfold P_L P_set_simple
  refine' sum_bij (fun x hx ↦ fun i ↦ x i (mem_univ i)) _ _ _ _ <;> simp
  · exact fun a₁ ha₁ ha₂ a₂ ha₃ ha₄ h ↦ by
      ext i hi
      simpa using congr_fun h i
  · exact fun b hb₁ hb₂ ↦ ⟨fun i _ ↦ b i, ⟨hb₁, hb₂⟩, rfl⟩

lemma sum_nested_lhs_eq (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.area) * t ^ (P.bounce) = P_L n q t := by
  rw [P_L_eq_sum_P_set_simple]
  have h_bij : ((.univ : Finset (NC3 n)).filter is_nested).image nested_to_vec' = P_set_simple n := by
    ext x
    simp [nested_to_vec', P_set_simple]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases a with (_ | _ | ⟨a, b, c, d, h₁, h₂, h₃, h₄, h₅, h₆⟩)
      · cases ha
      · cases ha
      · refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp +decide <;> omega
        · simp [Fin.sum_univ_five] at *
          omega
    · refine fun hx ↦
          ⟨nested_pair (x 0 + 1) (x 0 + x 1 + x 2 + x 3 + 4) (x 0 + x 1 + 2) (x 0 + x 1 + x 2 + 3)
              ?_ ?_ ?_ ?_ ?_ ?_,
            ?_⟩ <;>
        try omega
      · cases n <;> simp_all +arith +decide [Fin.sum_univ_five]
        grind
      generalize_proofs at *
      unfold is_nested
      simp
      ext i
      fin_cases i <;> simp [Nat.sub_sub]
      refine Nat.sub_eq_of_eq_add ?_
      linarith [Nat.sub_add_cancel <| show 4 ≤ n from by grind, Fin.sum_univ_five x]
  rw [← h_bij, sum_image]
  · exact sum_congr rfl fun x hx ↦ nested_to_vec_eq_vals_lhs q t x (mem_filter.mp hx).2 ▸ rfl
  · intro P hP Q hQ h_eq
    have := nested_to_vec'_inv P (mem_filter.mp hP).2
    have := nested_to_vec'_inv Q (mem_filter.mp hQ).2
    aesop

lemma nested_to_vec_eq_vals_rhs (q t : ℕ) (P : NC3 n) (hP : is_nested P) :
    let x := nested_to_vec' P
    q ^ (P.skip) * t ^ (P.leap) = q ^ (x 1 + 2 * x 2 + x 3 + 2) * t ^ (x 0 + x 1) := by
  cases P <;> simp_all [is_nested, skip, leap, nested_to_vec']
  congr 2 <;> omega

lemma sum_nested_rhs_eq (n : ℕ) (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.skip) * t ^ (P.leap) = P_R n q t := by
  have hP_R_def :
    P_R n q t = ∑ x ∈ P_set_simple n, q ^ (x 1 + 2 * x 2 + x 3 + 2) * t ^ (x 0 + x 1) := by
    unfold P_R P_set_simple
    simp [Fintype.piFinset, sum_filter]
  have h_bij :
    (univ.filter (fun P : NC3 n ↦ is_nested P)).image (fun P : NC3 n ↦ nested_to_vec' P) =
      P_set_simple n := by
    ext x
    simp only [nested_to_vec', mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨vec_to_nested' x hx, ?_⟩⟩
    · obtain ⟨P, hP₁, hP₂⟩ := hx
      exact hP₂ ▸ nested_to_vec'_mem P hP₁
    · unfold vec_to_nested'
      unfold P_set_simple at hx
      refine ⟨by tauto, ?_⟩
      simp_all
      ext i
      fin_cases i <;>
        simp only [Nat.sub_sub, Nat.reduceSubDiff, add_tsub_cancel_left, Fin.reduceFinMk]
      simp [Fin.sum_univ_five] at hx
      omega
  have h_sum_eq :
    ∑ P ∈ univ.filter (fun P : NC3 n ↦ is_nested P), q ^ (P.skip) * t ^ (P.leap) =
      ∑ x ∈ (univ.filter (fun P : NC3 n ↦ is_nested P)).image (fun P : NC3 n ↦ nested_to_vec' P),
        q ^ (x 1 + 2 * x 2 + x 3 + 2) * t ^ (x 0 + x 1) := by
    rw [sum_image]
    · exact sum_congr rfl fun x hx ↦ nested_to_vec_eq_vals_rhs q t x (mem_filter.mp hx).2
    · intro P hP Q hQ h_eq
      have := nested_to_vec'_inv P (by aesop)
      have := nested_to_vec'_inv Q (by aesop)
      aesop
  grind

lemma P_NL_eq_P_NR (n : ℕ) (q t : ℕ) : P_NL n q t = P_NR n q t := by
  have hPNL : P_NL n q t = ∑ x ∈ P_set_simple n, q ^ (x 1 + x 3) * t ^ (x 2 + x 3 + 2 * x 4 + 2) :=
    by apply P_NL_eq_sum_P_set_simple
  have hPNR : P_NR n q t = ∑ x ∈ P_set_simple n, q ^ (x 1 + x 3) * t ^ (x 0 + x 1 + 2 * x 2 + 2) :=
    by convert P_NR_eq_sum_P_set_simple n q t using 1
  rw [hPNL, hPNR]
  apply sum_bij
      (fun x hx i ↦
        match i with
        | 0 => x 2
        | 1 => x 3
        | 2 => x 4
        | 3 => x 1
        | 4 => x 0)
  · simp only [P_set_simple, mem_filter, Fintype.mem_piFinset, mem_range, Fin.isValue, and_imp]
    refine fun a ha₁ ha₂ ↦ ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact ha₁ _
    · simp [Fin.sum_univ_five, ← ha₂]
      ring
  · intro a₁ ha₁ a₂ ha₂ h
    ext i
    fin_cases i <;> simp [funext_iff, Fin.forall_fin_succ] at h ⊢ <;> tauto
  · refine fun b hb ↦
      ⟨fun i ↦
        match i with
        | 0 => b 4
        | 1 => b 3
        | 2 => b 0
        | 3 => b 1
        | 4 => b 2,
        ?_⟩
    simp [P_set_simple] at hb ⊢
    refine ⟨⟨fun a ↦ ?_, ?_⟩, ?_⟩
    · fin_cases a <;> exact hb.1 _
    · rw [← hb.2, Fin.sum_univ_five, Fin.sum_univ_five]
      ring
    · ext i
      fin_cases i <;> rfl
  · exact fun x hx ↦ by ring

lemma TL_lt_to_PR_mem (x : ℕ × ℕ × ℕ) (h : x.1 + x.2.1 + x.2.2 ≤ n - 3 ∧ x.1 < x.2.1) :
    TL_lt_to_PR n x ∈ P_set_simple n ∧ (TL_lt_to_PR n x) 0 = 0 := by
  unfold TL_lt_to_PR P_set_simple
  simp [mem_filter]
  refine ⟨fun a ↦ ?_, ?_⟩
  · fin_cases a <;> simp <;> omega
  · rw [Fin.sum_univ_five]
    grind

def P_R_subset_correct (n : ℕ) : Finset (Fin 5 → ℕ) :=
  (P_set_simple n).filter (fun x ↦ x 0 = 0 ∧ x 1 ≤ x 3)
def P_L_subset_correct (n : ℕ) : Finset (Fin 5 → ℕ) :=
  (P_set_simple n).filter (fun x ↦ x 1 = 0 ∧ x 2 ≤ x 4)

lemma TL_lt_to_PR_mem_correct (x : ℕ × ℕ × ℕ) (h : x.1 + x.2.1 + x.2.2 ≤ n - 3 ∧ x.1 < x.2.1) :
    TL_lt_to_PR n x ∈ P_R_subset_correct n := by
  simp only [P_R_subset_correct, Fin.isValue, mem_filter, TL_lt_to_PR, le_add_iff_nonneg_right,
    zero_le, and_self, and_true]
  exact (TL_lt_to_PR_mem x h).1

lemma T_L_lt_eq_sum_P_R_subset_correct (n : ℕ) (q t : ℕ) :
    T_L_lt n q t = ∑ x ∈ P_R_subset_correct n, q ^ (x 1 + 2 * x 2 + x 3 + 2) * t ^ (x 0 + x 1) := by
  unfold T_L_lt
  rw [show
      P_R_subset_correct n =
        ((range (n - 2) ×ˢ range (n - 2) ×ˢ range (n - 2)).filter
              (fun x : ℕ × ℕ × ℕ ↦ x.1 + x.2.1 + x.2.2 ≤ n - 3 ∧ x.1 < x.2.1)).image
          (fun x : ℕ × ℕ × ℕ ↦ TL_lt_to_PR n x)
      from ?_]
  · rw [sum_image]
    · simp only [TL_lt_to_PR, zero_add, sum_filter, sum_product]
      simp only [sum_ite, not_and, not_lt, sum_const_zero, add_zero]
      refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ ?_
      rw [show 2 * j + k = i + 2 * (j - i - 1) + (i + k) + 2 by grind]
    · unfold TL_lt_to_PR
      intro x hx y hy hxy
      have := congr_fun hxy 1
      have := congr_fun hxy 2
      have := congr_fun hxy 3
      have := congr_fun hxy 4
      simp_all
      exact Prod.ext ‹_› (Prod.ext (by omega) ‹_›)
  · ext x
    simp +zetaDelta
    refine ⟨fun hx ↦ ?_, fun ⟨a, b, c, h, h'⟩ ↦ ?_⟩
    · unfold P_R_subset_correct P_set_simple at hx
      simp_all [Fin.sum_univ_five]
      refine' ⟨x 1, x 1 + x 2 + 1, x 3 - x 1, _, _⟩ <;> simp_all [Fin.forall_fin_succ]
      · omega
      · ext i
        fin_cases i <;> simp [*, Nat.sub_sub, TL_lt_to_PR]
        omega
    · exact h' ▸ TL_lt_to_PR_mem_correct ⟨a, b, c⟩ h.2

lemma T_R_lt_eq_sum_P_L_subset_correct (n : ℕ) (q t : ℕ) :
    T_R_lt n q t =
      ∑ x ∈ P_L_subset_correct n, q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 3 + x 4 + 1) := by
  have := @T_L_lt_eq_sum_P_R_subset_correct
  contrapose! this
  refine ⟨5, 1, 1, ?_⟩
  simp +decide
  apply this
  unfold P_L_subset_correct P_set_simple
  rw [show
      ((Fintype.piFinset fun _ ↦ range (n - 3)).filter
            (fun x : Fin 5 → ℕ ↦ ∑ i, x i = n - 4) |>.filter
          fun x : Fin 5 → ℕ ↦ x 1 = 0 ∧ x 2 ≤ x 4) =
        (((range (n - 2)).product ((range (n - 2)).product (range (n - 2)))).filter
              (fun x : ℕ × ℕ × ℕ ↦ x.1 + x.2.1 + x.2.2 ≤ n - 3 ∧ x.2.1 < x.2.2)).image
          (fun x : ℕ × ℕ × ℕ ↦ fun i ↦
            if i = 0 then x.1
            else
              if i = 1 then 0
              else
                if i = 2 then x.2.1 else if i = 3 then x.2.2 - x.2.1 - 1 else n - 3 - x.1 - x.2.2)
      from ?_]
  · rw [sum_image]
    · simp [sum_filter, sum_product]
      refine' sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ _
      split_ifs <;> simp_all [Nat.sub_sub]
      rw [show j + k = 2 * j + (k - (j + 1)) + 1 by omega,
        show n - (3 + i + j) = k - (j + 1) + (n - (3 + i + k)) + 1 by omega]
    · intros x hx y hy hxy
      simp [funext_iff, Fin.forall_fin_succ] at hxy
      grind
  · ext
    simp [Fin.sum_univ_five, mem_image]
    refine ⟨fun h ↦ ⟨‹Fin 5 → ℕ› 0, ‹Fin 5 → ℕ› 2, ‹Fin 5 → ℕ› 2 + ‹Fin 5 → ℕ› 3 + 1, ?_⟩, ?_⟩
    · simp_all [Fin.forall_fin_succ]
      exact ⟨by omega, by
          ext i
          fin_cases i <;> simp [Nat.sub_sub] <;> omega⟩
    · rintro ⟨a, b, c, h, rfl⟩
      simp [Fin.forall_fin_succ]
      omega

def bij_L_to_R (x : Fin 5 → ℕ) : Fin 5 → ℕ :=
  if x 1 > 0 then fun i ↦
    match i with
    | 0 => x 4 + 1
    | 1 => x 3
    | 2 => x 2
    | 3 => x 1 - 1
    | 4 => x 0
  else fun i ↦
    match i with
    | 0 => 0
    | 1 => x 3 + x 4 + 1
    | 2 => x 2 - x 4 - 1
    | 3 => x 4
    | 4 => x 0

def bij_R_to_L (y : Fin 5 → ℕ) : Fin 5 → ℕ :=
  if y 0 > 0 then fun i ↦
    match i with
    | 0 => y 4
    | 1 => y 3 + 1
    | 2 => y 2
    | 3 => y 1
    | 4 => y 0 - 1
  else fun i ↦
    match i with
    | 0 => y 4
    | 1 => 0
    | 2 => y 2 + y 3 + 1
    | 3 => y 1 - y 3 - 1
    | 4 => y 3

def P_L_complement (n : ℕ) : Finset (Fin 5 → ℕ) :=
  (P_set_simple n).filter (fun x ↦ x 1 > 0 ∨ x 4 < x 2)
def P_R_complement (n : ℕ) : Finset (Fin 5 → ℕ) :=
  (P_set_simple n).filter (fun x ↦ x 0 > 0 ∨ x 3 < x 1)

lemma bij_L_to_R_mem (x : Fin 5 → ℕ) (hx : x ∈ P_L_complement n) :
    bij_L_to_R x ∈ P_R_complement n := by
  unfold P_L_complement bij_L_to_R P_R_complement at *
  split_ifs <;> simp_all [P_set_simple]
  · simp_all [Fin.sum_univ_five]
    exact ⟨fun a ↦ by fin_cases a <;> simp <;> omega, by omega⟩
  · simp_all [Fin.forall_fin_succ, Fin.sum_univ_succ]
    omega

lemma bij_R_to_L_mem (y : Fin 5 → ℕ) (hy : y ∈ P_R_complement n) :
    bij_R_to_L y ∈ P_L_complement n := by
  revert y hy
  unfold P_R_complement P_L_complement bij_R_to_L P_set_simple
  simp [Fin.sum_univ_five]
  intro y hy₁ hy₂ hy₃
  split_ifs <;> simp [Fin.forall_fin_succ, *] at * <;> omega

lemma bij_L_to_R_inv (x : Fin 5 → ℕ) (hx : x ∈ P_L_complement n) : bij_R_to_L (bij_L_to_R x) = x := by
  unfold P_L_complement bij_L_to_R bij_R_to_L at *
  grind

lemma bij_R_to_L_inv (y : Fin 5 → ℕ) (hy : y ∈ P_R_complement n) : bij_L_to_R (bij_R_to_L y) = y := by
  unfold bij_R_to_L bij_L_to_R at *
  split_ifs <;> ext i <;> fin_cases i <;> simp +decide [*] <;> try omega
  all_goals
    unfold P_R_complement at hy
    simp_all
  omega

lemma bij_L_to_R_eq_vals (q t : ℕ) (x : Fin 5 → ℕ) (hx : x ∈ P_L_complement n) :
    let y := bij_L_to_R x
    q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 3 + x 4 + 1) =
      q ^ (y 1 + 2 * y 2 + y 3 + 2) * t ^ (y 0 + y 1) := by
  unfold bij_L_to_R
  split_ifs <;> simp_all +arith
  · exact Or.inl (congr_arg _ (by grind))
  · simp_all [mem_filter, P_L_complement]
    exact Or.inl (congr_arg _ (by omega))

lemma sum_P_L_complement_eq_sum_P_R_complement (n : ℕ) (q t : ℕ) :
    ∑ x ∈ P_L_complement n, q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 3 + x 4 + 1) =
      ∑ y ∈ P_R_complement n, q ^ (y 1 + 2 * y 2 + y 3 + 2) * t ^ (y 0 + y 1) := by
  apply sum_bij (fun x hx ↦ bij_L_to_R x) (fun x hx ↦ (bij_L_to_R_mem x hx)) ?_ ?_ ?_
  · intros a₁ ha₁ a₂ ha₂ h_eq
    have h_inv : bij_R_to_L (bij_L_to_R a₁) = a₁ ∧ bij_R_to_L (bij_L_to_R a₂) = a₂ :=
      ⟨bij_L_to_R_inv a₁ ha₁, bij_L_to_R_inv a₂ ha₂⟩
    grind
  · exact fun b hb ↦ ⟨bij_R_to_L b, bij_R_to_L_mem b hb, bij_R_to_L_inv b hb⟩
  · exact fun a ha ↦ bij_L_to_R_eq_vals q t a ha

lemma algebraic_identity_aux (n : ℕ) (q t : ℕ) :
    T_L_lt n q t + P_L n q t = T_R_lt n q t + P_R n q t := by
  have h_sum_eq :
    ∑ x ∈ P_L_complement n, q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 3 + x 4 + 1) =
      ∑ y ∈ P_R_complement n, q ^ (y 1 + 2 * y 2 + y 3 + 2) * t ^ (y 0 + y 1) :=
    sum_P_L_complement_eq_sum_P_R_complement n q t
  have hPL :
    P_L n q t =
      ∑ x ∈ P_L_complement n, q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 3 + x 4 + 1) +
        ∑ x ∈ P_L_subset_correct n, q ^ (x 1 + 2 * x 2 + x 3 + 1) * t ^ (x 3 + x 4 + 1) := by
    rw [← sum_union]
    · rw [show P_L_complement n ∪ P_L_subset_correct n = P_set_simple n from ?_,
        P_L_eq_sum_P_set_simple n q t]
      ext x
      simp [P_L_complement, P_L_subset_correct]
      grind
    · simp [disjoint_left, P_L_complement, P_L_subset_correct]
      aesop
  have hPR :
    P_R n q t =
      ∑ y ∈ P_R_complement n, q ^ (y 1 + 2 * y 2 + y 3 + 2) * t ^ (y 0 + y 1) +
        ∑ y ∈ P_R_subset_correct n, q ^ (y 1 + 2 * y 2 + y 3 + 2) * t ^ (y 0 + y 1) := by
    simp [sum_filter, P_R, P_R_complement, P_R_subset_correct]
    rw [← sum_add_distrib, P_set_simple, sum_filter]
    refine' sum_bij (fun x hx ↦ fun i ↦ x i (mem_univ i)) _ _ _ _ <;> simp [mem_univ]
    · simp [funext_iff]
    · exact fun b hb ↦ ⟨fun i _ ↦ b i, hb, rfl⟩
    · grind
  linarith [T_L_lt_eq_sum_P_R_subset_correct n q t, T_R_lt_eq_sum_P_L_subset_correct n q t]

lemma algebraic_identity (n : ℕ) (q t : ℕ) :
    T_L n q t + P_NL n q t + P_L n q t = T_R n q t + P_NR n q t + P_R n q t := by
  rw [T_L_split, T_R_split, P_NL_eq_P_NR, T_L_ge_eq_T_R_ge]
  linarith [algebraic_identity_aux n q t]

theorem skip_leap_pair' (n : ℕ) (q t : ℕ) :
    ∑ P : NC3 n, q ^ (P.area) * t ^ (P.bounce) = ∑ P : NC3 n, q ^ (P.skip) * t ^ (P.leap) := by
  rw [univ_eq_union, sum_union, sum_union]
  · have := @algebraic_identity n q t
    have := @sum_triples_lhs_eq n q t
    have := @sum_triples_rhs_eq n q t
    have := @sum_nonnested_lhs_eq n q t
    have := @sum_nonnested_rhs_eq n q t
    have := @sum_nested_lhs_eq n q t
    have := @sum_nested_rhs_eq n q t
    have := @T_L_split n q t
    rw [sum_union, sum_union] <;> simp [*, disjoint_left]
    grind
    · rintro (_ | _ | _) <;> simp [is_triple, is_nonnested]
    · rintro (_ | _ | _) <;> simp [is_triple, is_nonnested, is_nested]
  · simp [disjoint_left]
    rintro (_ | _ | _) <;> simp [is_triple, is_nonnested]
  · simp [disjoint_left]
    rintro (_ | _ | _) <;> simp [is_triple, is_nonnested, is_nested]

/-- The `skip` and `leap` statistics are equidistributed with the `area` and
`bounce` statistics on `NC3 n`. -/
lemma skip_leap_equallyDistributed (n : ℕ) :
    EquallyDistributed₂ (area (n := n)) (bounce) (skip (n := n)) (leap) := by
  simp_rw [equallyDistributed₂_iff_qtPoly_eq, qtPoly]
  exact fun q t ↦ skip_leap_pair' n q t

open Narayana

/-- The `skip` and `leap` statistics are a Narayana pair. -/
theorem skip_leap_pair (n : ℕ) : pair 3 n (skip (n := n + 2)) leap :=
  pair_of_equallyDistributed₂ _ _ _ _ (area_bounce_pair _) (skip_leap_equallyDistributed _)

end Pair

end NC3
