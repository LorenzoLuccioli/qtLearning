import Formalization.NC3.SkipLeap

/-!
# `(area,leap)` pair on `NC3`

`(area, leap)` on `NC3` form a Narayana pair.
-/

open Finset
namespace NC3

variable {n : ℕ}

/-- For nonnested partitions, area equals skip. For nested partitions, skip equals area + 1. -/
lemma area_eq_skip_nonnested (P : NC3 n) (h : is_nonnested P) : P.area = P.skip := by
  cases P <;> simp_all [is_nonnested, area, skip]
  omega

lemma skip_eq_area_succ_nested (P : NC3 n) (h : is_nested P) : P.skip = P.area + 1 := by
  cases P <;> simp_all [is_nested, area, skip]
  omega

def sum_triples_diff_term (n k q : ℕ) : ℕ :=
  ∑ c ∈ Ioc (k + 3) n, ∑ a ∈ Ico 1 (k + 2), (q ^ (2 * c - k - a - 5) - q ^ (c - a - 2))

def sum_nested_diff_term (n k q : ℕ) : ℕ :=
  ∑ b ∈ Ioc (k + 3) n,
    ∑ d ∈ Ioo (k + 2) b, ∑ a ∈ Ico 1 (k + 2), (q ^ (b + d - a - k - 4) - q ^ (b + d - a - k - 5))

lemma telescoping_sum {k a b q : ℕ} (hb : k + 2 < b) (ha : a ≤ k + 1) :
    ∑ d ∈ Ioo (k + 2) b, (q ^ (b + d - a - k - 4) - q ^ (b + d - a - k - 5)) =
      q ^ (2 * b - k - a - 5) - q ^ (b - a - 2) := by
  have h_telescope :
    ∑ d ∈ Ioo (k + 2) b, (q ^ (b + d - a - k - 4) - q ^ (b + d - a - k - 5)) =
      ∑ x ∈ Ico (b - a - 2) (2 * b - k - a - 5), (q ^ (x + 1) - q ^ x) := by
    apply sum_bij (fun d hd ↦ b + d - a - k - 5)
    · simp +zetaDelta at *
      omega
    · intro x hx y hy hxy
      norm_num at *
      omega
    · simp +zetaDelta at *
      exact fun n hn₁ hn₂ ↦ ⟨n + a + k + 5 - b, ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      rw [tsub_add_eq_add_tsub]
      ring_nf
      · grind
      · refine le_tsub_of_add_le_left <| le_tsub_of_add_le_left ?_
        linarith [Finset.mem_Ioo.mp hx]
  rw [h_telescope, sum_Ico_eq_sum_range]
  have h_telescope : ∀ (n : ℕ), ∑ k ∈ range n, (q ^ (k + 1) - q ^ k) = q ^ n - 1 := by
    intro n
    induction' n with n ih
    · norm_num
    · rw [sum_range_succ, ih, pow_succ']
      rcases q with (_ | _ | q)
      · by_cases hn : n = 0 <;> norm_num [hn]
      . norm_num [Nat.succ_mul] at *
      · grind
  convert
    congr_arg (fun x ↦ x * q ^ (b - a - 2)) (h_telescope (2 * b - k - a - 5 - (b - a - 2))) using 1
  · rw [sum_mul _ _ _]
    congr
    ext
    ring_nf
    rw [Nat.mul_sub_left_distrib]
    ring_nf
  · have : b - a - 2 ≤ 2 * b - k - a - 5 := by omega
    rw [tsub_mul, one_mul, ← pow_add, Nat.sub_add_cancel this]

lemma sum_triples_diff_term_eq_sum_nested_diff_term (k q : ℕ) :
    sum_triples_diff_term n k q = sum_nested_diff_term n k q := by
  have h_inner_sum :
    ∀ (b : ℕ),
      b ∈ Ioc (k + 3) n →
        ∑ d ∈ Ioo (k + 2) b,
            ∑ a ∈ Ico 1 (k + 2), (q ^ (b + d - a - k - 4) - q ^ (b + d - a - k - 5)) =
          ∑ a ∈ Ico 1 (k + 2),
            ∑ d ∈ Ioo (k + 2) b, (q ^ (b + d - a - k - 4) - q ^ (b + d - a - k - 5)) :=
    fun b hb ↦ sum_comm
  have h_telescoping :
    ∀ (b : ℕ),
      b ∈ Ioc (k + 3) n →
        ∀ a ∈ Ico 1 (k + 2),
          ∑ d ∈ Ioo (k + 2) b, (q ^ (b + d - a - k - 4) - q ^ (b + d - a - k - 5)) =
            q ^ (2 * b - k - a - 5) - q ^ (b - a - 2) := by
    intros b hb a ha
    have h_telescoping :
      ∑ d ∈ Ioo (k + 2) b, (q ^ (b + d - a - k - 4) - q ^ (b + d - a - k - 5)) =
        q ^ (2 * b - k - a - 5) - q ^ (b - a - 2) := by
      simp at ha hb
      convert telescoping_sum (show k + 2 < b by omega) (show a ≤ k + 1 by omega) using 1
    convert h_telescoping using 1
  convert sum_congr rfl fun b hb ↦
      h_inner_sum b hb |> Eq.trans <| sum_congr rfl (fun a ha ↦ h_telescoping b hb a ha) using 1
  · rw [sum_congr rfl fun b hb ↦ h_inner_sum b hb]
    exact sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ h_telescoping x hx y hy ▸ rfl
  · exact
      sum_congr rfl fun x hx ↦ h_inner_sum x hx ▸ sum_congr rfl fun y hy ↦ h_telescoping x hx y hy 

def triples_sigma_set (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n - 2)).biUnion
    (fun k ↦ (Ioc (k + 2) n).biUnion (fun c ↦ (Ico 1 (k + 2)).image (fun a ↦ (k, c, a))))

def triple_to_sigma_fun (P : NC3 n) : ℕ × ℕ × ℕ :=
  match P with
  | triple a b c .. => (b - 2, c, a)
  | _ => (0, 0, 0)

lemma triple_to_sigma_mem (P : NC3 n) (h : is_triple P) :
    triple_to_sigma_fun P ∈ triples_sigma_set n := by
  cases P <;> simp_all [triples_sigma_set]
  · refine' ⟨_, _, _, ⟨_, _⟩, _, ⟨_, _⟩, rfl⟩ <;> omega
  · cases h
  · cases h

def sum_triples_diff_term_extended (n k q : ℕ) : ℕ :=
  ∑ c ∈ Ioc (k + 2) n, ∑ a ∈ Ico 1 (k + 2), (q ^ (2 * c - k - a - 5) - q ^ (c - a - 2))

lemma sum_triples_diff_term_eq_extended {n k q : ℕ} :
    sum_triples_diff_term n k q = sum_triples_diff_term_extended n k q := by
  convert Set.ext_iff.mp ?_ (k, k + 3, 1) using 1
  simp [sum_triples_diff_term, sum_triples_diff_term_extended]
  any_goals exact {x | x.1 = k ∧ k + 2 < x.2.1 ∧ x.2.1 ≤ n ∧ 1 ≤ x.2.2 ∧ x.2.2 < k + 2}
  · by_cases hk : k + 3 ≤ n <;> simp_all [Nat.sub_sub]
    · have : Ioc (k + 2) n = Ioc (k + 3) n ∪ {(k + 3)} := by
        ext
        aesop
      rw [this, sum_union] <;> norm_num
      intro i hi₁ hi₂
      rw [show 2 * (k + 3) - (k + i + 5) = k + 3 - (i + 2) by omega]
      exact Nat.sub_self _
    · rw [Ioc_eq_empty_of_le (by omega), Ioc_eq_empty_of_le (by omega)]
  · rfl

def sigma_to_triple (x : ℕ × ℕ × ℕ) (hx : x ∈ triples_sigma_set n) : NC3 n :=
  let k := x.1
  let c := x.2.1
  let a := x.2.2
  triple a (k + 2) c (by
      unfold triples_sigma_set at hx
      aesop) (by
      unfold triples_sigma_set at hx
      aesop) (by
      unfold triples_sigma_set at hx
      aesop) (by
      unfold triples_sigma_set at hx
      aesop)

/-- Bijection properties for the mapping between triples and the sigma set. -/
lemma sigma_to_triple_is_triple (x : ℕ × ℕ × ℕ) (hx : x ∈ triples_sigma_set n) :
    is_triple (sigma_to_triple x hx) :=
  trivial

lemma sigma_to_triple_inv (x : ℕ × ℕ × ℕ) (hx : x ∈ triples_sigma_set n) :
    triple_to_sigma_fun (sigma_to_triple x hx) = x := by
  cases x
  aesop

lemma triple_to_sigma_inv (P : NC3 n) (h : is_triple P) :
    sigma_to_triple (triple_to_sigma_fun P) (triple_to_sigma_mem P h) = P := by
  simp +decide [*, sigma_to_triple, triple_to_sigma_fun]
  rcases P with (_ | _ | _ | P) <;> simp_all
  · omega
  · cases h
  · contradiction
  · cases h

lemma sum_triples_diff_rhs_eq_sigma_sum (q t : ℕ) :
    (∑ k ∈ range (n - 2), t ^ k * sum_triples_diff_term n k q) =
      ∑ x ∈ triples_sigma_set n,
        t ^ (x.1) * (q ^ (2 * x.2.1 - x.1 - x.2.2 - 5) - q ^ (x.2.1 - x.2.2 - 2)) := by
  have :
    triples_sigma_set n =
      Finset.biUnion (range (n - 2))
        (fun k ↦
          Finset.biUnion (Ioc (k + 2) n) (fun c ↦ image (fun a ↦ (k, c, a)) (Ico 1 (k + 2)))) :=
    by rfl
  rw [this, sum_biUnion]
  · refine' sum_congr rfl fun k hk ↦ _
    rw [sum_biUnion]
    · simp [sum_image, mul_comm]
      simp +decide only [sum_triples_diff_term_eq_extended, sum_triples_diff_term_extended,
        mul_sum _ _ _]
      ac_rfl
    · exact fun x hx y hy hxy ↦ Finset.disjoint_left.mpr fun z ↦ by aesop
  · intro k hk l hl hkl
    simp_all [disjoint_left]
    grind

lemma sum_triples_diff_eq (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, (q ^ (P.area) - q ^ (P.skip)) * t ^ (P.leap) =
      ∑ k ∈ range (n - 2), t ^ k * sum_triples_diff_term n k q := by
  convert sum_triples_diff_rhs_eq_sigma_sum q t using 1
  convert sum_triples_diff_rhs_eq_sigma_sum q t using 1
  rw [sum_bij (fun P _ ↦ triple_to_sigma_fun P)]
  any_goals exact n
  rw [sum_triples_diff_rhs_eq_sigma_sum]
  all_goals norm_num +zetaDelta at *
  exact fun a ha ↦ triple_to_sigma_mem a ha
  · refine fun a₁ ha₁ a₂ ha₂ h ↦ ?_
    have := triple_to_sigma_inv a₁ ha₁
    have := triple_to_sigma_inv a₂ ha₂
    aesop
  · exact fun a b c h ↦
      ⟨sigma_to_triple (a, b, c) h, sigma_to_triple_is_triple _ h, sigma_to_triple_inv _ h⟩
  · rintro ⟨a, b, c, h, h1, h2, hn⟩ hP
    simp +decide [*, triple_to_sigma_fun]
    · unfold area skip leap
      ring_nf
      rw [show c * 2 - (b - 2) - a - 5 = c * 2 - a - b - 3 by omega]
      ring
    · cases hP
    · cases hP
  · exact sum_triples_diff_rhs_eq_sigma_sum q t
  · exact sum_triples_diff_rhs_eq_sigma_sum q t

def nested_sigma_set (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range (n - 2)).biUnion
    (fun k ↦
      (Ioc (k + 3) n).biUnion
        (fun b ↦ (Ioo (k + 2) b).biUnion (fun d ↦ (Ico 1 (k + 2)).image (fun a ↦ (k, b, d, a)))))

def nested_to_sigma_fun (P : NC3 n) : ℕ × ℕ × ℕ × ℕ :=
  match P with
  | nested_pair a b c d .. => (c - 2, b, d, a)
  | _ => (0, 0, 0, 0)

lemma nested_to_sigma_mem (P : NC3 n) (h : is_nested P) :
    nested_to_sigma_fun P ∈ nested_sigma_set n := by
  rcases P with (_ | _ | ⟨a, b, c, d, h, h1, h2, h3, h4, hn⟩) <;> simp_all [nested_to_sigma_fun]
  · cases h
  · cases h
  · simp_all [nested_sigma_set]
    omega

def sigma_to_nested (x : ℕ × ℕ × ℕ × ℕ) (hx : x ∈ nested_sigma_set n) : NC3 n := by
  let k := x.1
  let b := x.2.1
  let d := x.2.2.1
  let a := x.2.2.2
  refine nested_pair a b (k + 2) d ?_ ?_ ?_ ?_ ?_ ?_ <;>
    { simp only [nested_sigma_set, mem_biUnion, mem_range, mem_image, Prod.ext_iff] at hx
      rcases hx with ⟨k', hk', b', hb', d', hd', a', ha', ⟨h1, h2, h3, h4⟩⟩
      simp_all
      omega
    }

lemma sum_nested_diff_rhs_eq_sigma_sum (q t : ℕ) :
    (∑ k ∈ range (n - 2), t ^ k * sum_nested_diff_term n k q) =
      ∑ x ∈ nested_sigma_set n,
        t ^ (x.1) *
          (q ^ (x.2.1 + x.2.2.1 - x.2.2.2 - x.1 - 4) - q ^ (x.2.1 + x.2.2.1 - x.2.2.2 - x.1 - 5)) := by
  unfold sum_nested_diff_term nested_sigma_set
  rw [sum_biUnion]
  · refine' sum_congr rfl fun k hk ↦ _
    rw [sum_biUnion, mul_sum]
    · refine' sum_congr rfl fun x hx ↦ _
      rw [sum_biUnion]
      · simp [mul_sum _ _ _]
      · intro a ha b hb hab
        simp_all +decide [disjoint_left]
        intros
        subst_vars
        omega
    · intros b hb c hc hbc
      simp_all [disjoint_left]
      intros
      subst_vars
      omega
  · intro k hk l hl hkl s
    simp_all only [coe_range, Set.mem_Iio, ne_eq, le_eq_subset, bot_eq_empty, subset_empty]
    grind

lemma sum_nested_diff_eq (q t : ℕ) :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, (q ^ (P.skip) - q ^ (P.area)) * t ^ (P.leap) =
      ∑ k ∈ range (n - 2), t ^ k * sum_nested_diff_term n k q := by
  -- Apply the bijection between the nested partitions and the sigma set.
  have h_bij :
    ∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, (q ^ (P.skip) - q ^ (P.area)) * t ^ (P.leap) =
      ∑ x ∈ nested_sigma_set n,
        (q ^ (x.2.1 + x.2.2.1 - x.2.2.2 - x.1 - 4) - q ^ (x.2.1 + x.2.2.1 - x.2.2.2 - x.1 - 5)) *
          t ^ x.1 := by
    apply sum_bij (fun P _ ↦ nested_to_sigma_fun P)
    · exact fun P hP ↦ nested_to_sigma_mem P <| Finset.mem_filter.mp hP |>.2
    · intro P hP Q hQ h_eq
      rcases P with (_ | _ | P) <;> rcases Q with (_ | _ | Q) <;> norm_num at *
      all_goals
        unfold nested_to_sigma_fun at h_eq
        simp_all +decide [Prod.ext_iff]
      all_goals
        unfold is_nested at *
        simp_all
      omega
    · intro b hb
      use sigma_to_nested b hb
      exact ⟨Finset.mem_filter.mpr ⟨mem_univ _, by exact trivial⟩, rfl⟩
    · intro P hP
      rcases P with (_ | _ | ⟨a, b, c, d, h, h1, h2, h3, h4, hn⟩) <;> simp_all [nested_to_sigma_fun]
      · cases hP
      · cases hP
      · simp +arith [skip, area, leap]
        have h1 : b - a - 1 + (d - c - 1) = b + d - a - (c - 2) - 4 := by omega
        have h2 : b + d - a - c - 3 = b + d - a - (c - 2) - 5 := by omega
        exact Or.inl (by rw [h1, h2])
  rw [h_bij, sum_nested_diff_rhs_eq_sigma_sum]
  ac_rfl

lemma area_ge_skip_triple (P : NC3 n) (h : is_triple P) (q : ℕ) : q ^ (P.skip) ≤ q ^ (P.area) := by
  by_contra h_negop
  have h_q_gt_one : 1 < q := by
    rcases q with (_ | _ | q) <;> simp_all +decide
    cases h : P.area <;> cases h' : P.skip <;> simp_all +decide
    cases P <;> simp_all +decide [area, skip]
    · omega
    · cases ‹(nonnested_pair _ _ _ _ _ _ _ _ _ _).is_triple›
    · omega
  exact h_negop <|
      pow_le_pow_right₀ h_q_gt_one.le <| by
        cases P <;> simp_all +decide [skip, area]
        omega
        · exact absurd h (by rintro ⟨⟩)
        · cases h

lemma area_pos_nested (P : NC3 n) (h : is_nested P) : 1 ≤ P.area := by
  rcases P with (_ | _ | _ | _ | _ | P) <;> norm_num at *
  all_goals
    norm_cast at * <;>
      first
      | linarith
      | unfold area
        simp +arith +decide [*] at *
  · omega
  · omega
  · omega

lemma skip_ge_area_nested (P : NC3 n) (h : is_nested P) (q : ℕ) : q ^ (P.area) ≤ q ^ (P.skip) := by
  -- Apply the lemma that states skip equals area + 1 for nested partitions.
  have h_skip_eq_area_plus_one : P.skip = P.area + 1 := skip_eq_area_succ_nested P h
  by_cases hq : q = 0 <;> simp_all +decide [pow_succ']
  · rcases P with (_ | _ | _ | _ | _ | _ | _) <;> simp_all! +arith +decide
    · contradiction
    · omega
    · omega
    · omega
    · omega
  · exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_iff_ne_zero.mpr hq)

/-- The `area` and `leap` statistics are equidistributed with the `area` and
`bounce` statistics on `NC3 n`. -/
theorem area_leap_equallyDistributed (n : ℕ) :
    EquallyDistributed₂ (area (n := n)) (bounce) (area (n := n)) (leap) := by
  have h_eq_poly :
    ∀ (q t : ℕ),
      (∑ P : NC3 n, q ^ (P.area) * t ^ (P.bounce)) = (∑ P : NC3 n, q ^ (P.area) * t ^ (P.leap)) := by
    intros q t
    have h_eq_poly :
      (∑ P : NC3 n, q ^ (P.area) * t ^ (P.leap)) = (∑ P : NC3 n, q ^ (P.skip) * t ^ (P.leap)) := by
      have h_union :
        (filter is_triple univ ∪ filter is_nested univ ∪ filter is_nonnested univ :
            Finset (NC3 n)) =
          univ := by
        ext P
        simp [mem_union, mem_filter]
        cases P <;> tauto
      have h_split :
        (∑ P : NC3 n, q ^ (P.area) * t ^ (P.leap)) =
          (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.area) * t ^ (P.leap)) +
              (∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.area) * t ^ (P.leap)) +
            (∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.leap)) := by
        rw [← sum_union, ← sum_union]
        · rw [h_union]
        · simp +contextual [disjoint_left]
          rintro P (h | h) <;> cases P <;> tauto
        · simp +contextual [disjoint_left]
          rintro (_ | _ | _) <;> tauto
      have h_split' :
        (∑ P : NC3 n, q ^ (P.skip) * t ^ (P.leap)) =
          (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.skip) * t ^ (P.leap)) +
              (∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.skip) * t ^ (P.leap)) +
            (∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.skip) * t ^ (P.leap)) := by
        rw [← sum_union, ← sum_union]
        · rw [h_union]
        · simp +contextual [disjoint_left]
          rintro P (h | h) <;> cases P <;> tauto
        · simp +contextual [disjoint_left]
          rintro (_ | _ | _) <;> tauto
      have h_eq_triples :
        (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.area) * t ^ (P.leap)) =
          (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple, q ^ (P.skip) * t ^ (P.leap)) +
            (∑ k ∈ range (n - 2), t ^ k * sum_triples_diff_term n k q) := by
        have h_eq_triples :
          (∑ P ∈ (univ : Finset (NC3 n)).filter is_triple,
              (q ^ (P.area) - q ^ (P.skip)) * t ^ (P.leap)) =
            (∑ k ∈ range (n - 2), t ^ k * sum_triples_diff_term n k q) :=
          by convert sum_triples_diff_eq q t using 1
        rw [← h_eq_triples, ← sum_add_distrib]
        refine' sum_congr rfl fun P hP ↦ _
        rw [← add_mul, Nat.add_sub_of_le (area_ge_skip_triple P (Finset.mem_filter.mp hP).2 q)]
      have h_eq_nested :
        (∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.skip) * t ^ (P.leap)) =
          (∑ P ∈ (univ : Finset (NC3 n)).filter is_nested, q ^ (P.area) * t ^ (P.leap)) +
            (∑ k ∈ range (n - 2), t ^ k * sum_nested_diff_term n k q) := by
        rw [← sum_nested_diff_eq, ← sum_add_distrib]
        refine' sum_congr rfl fun P hP ↦ _
        rw [← add_mul, Nat.add_sub_of_le (skip_ge_area_nested P (Finset.mem_filter.mp hP).2 q)]
      have h_eq_nonnested :
        (∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.area) * t ^ (P.leap)) =
          (∑ P ∈ (univ : Finset (NC3 n)).filter is_nonnested, q ^ (P.skip) * t ^ (P.leap)) := by
        apply sum_congr rfl
        intro P hP
        rw [area_eq_skip_nonnested P (Finset.mem_filter.mp hP).2]
      have :
        ∑ k ∈ range (n - 2), t ^ k * sum_triples_diff_term n k q =
          ∑ k ∈ range (n - 2), t ^ k * sum_nested_diff_term n k q :=
        sum_congr rfl fun x hx ↦ by rw [sum_triples_diff_term_eq_sum_nested_diff_term]
      omega
    convert skip_leap_pair' n q t using 1
  apply (equallyDistributed₂_iff_qtPoly_eq area bounce area leap).mpr h_eq_poly

open Narayana

/-- The `area` and `leap` statistics are a Narayana pair. -/
theorem area_leap_pair (n : ℕ) : pair 3 n (area (n := n + 2)) leap :=
  pair_of_equallyDistributed₂ _ _ _ _ (area_bounce_pair _) (area_leap_equallyDistributed _)

end NC3
