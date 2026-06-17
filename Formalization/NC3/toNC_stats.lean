import Formalization.NC3.toNC
import Formalization.Noncrossing.Stats
import Mathlib.Tactic.IntervalCases

/-!
# Statistics under the equivalence between `NC n 3` and `NC3 n`

This module proves that the `NC3.toNC` / `NC.toNC3` equivalence preserves the
statistics used in the `k = 3` comparisons: `skip`, `area`, and the min-gap-arc
statistic `mingarc`.
-/

open NC3 NC Finset

variable {n k : ℕ}

section Skip

def NC.block_skip (B : Finset ℕ) : ℕ :=
  if h : B.Nonempty then (B.max' h - B.min' h + 1) - B.card else 0

lemma NC.skip_eq_sum_parts (P : NC n k) : P.skip = ∑ B ∈ P.parts, NC.block_skip B := by
  simp [NC.skip]
  have h_attach : ∀ (f : Finset ℕ → ℕ), (∑ x ∈ P.parts.attach, f x.val) = (∑ B ∈ P.parts, f B) := by
    exact fun f ↦ sum_attach P.parts f
  convert h_attach _ using 2
  unfold NC.block_skip
  aesop

lemma NC.skip_eq_sum_sorted_non_singletons (P : NC n k) :
    P.skip = ((P.sorted_blocks.filter (fun (B : Finset ℕ) ↦ B.card > 1)).map NC.block_skip).sum := by
  have h_sum_eq :
    ∑ B ∈ P.parts, NC.block_skip B = ∑ B ∈ P.sorted_blocks.toFinset, NC.block_skip B := by
    unfold sorted_blocks
    simp_all only [sort_toFinset]
      -- Since the sorted blocks are a permutation of the parts, their sums are equal.
  have h_sum_eq :
    ∑ B ∈ P.sorted_blocks.toFinset, NC.block_skip B =
      ∑ B ∈ (P.sorted_blocks.filter (fun B ↦ B.card > 1)).toFinset, NC.block_skip B := by
    have h_sum_eq :
      ∑ B ∈ P.sorted_blocks.toFinset, NC.block_skip B =
        ∑
          B ∈
            (P.sorted_blocks.filter (fun B ↦ B.card > 1)).toFinset ∪
              (P.sorted_blocks.filter (fun B ↦ B.card ≤ 1)).toFinset,
          NC.block_skip B := by
      congr with B
      by_cases h : B.card > 1 <;> aesop
    rw [h_sum_eq, sum_union]
    · simp +zetaDelta at *
      intro B hB hB'
      rcases B.eq_empty_or_nonempty with (rfl | hB'') <;> simp_all [NC.block_skip]
      rw [card_le_one_iff_subset_singleton] at hB'
      simp_all only [subset_singleton_iff]
      obtain ⟨w, h⟩ := hB'
      cases h with
      | inl h_1 =>
        subst h_1
        simp_all only [le_min'_iff, notMem_empty, max'_le_iff, forall_const,
          not_isEmpty_of_nonempty, IsEmpty.forall_iff, Nat.sub_eq_zero_of_le, zero_add, card_empty,
          tsub_zero, one_ne_zero]
        simp_all only [Finset.not_nonempty_empty]
      | inr h_2 =>
        subst h_2
        simp_all only [max'_singleton, min'_singleton, tsub_self, zero_add, card_singleton]
    · simp +contextual [disjoint_left]
  have h_sum_eq :
    (List.map NC.block_skip (P.sorted_blocks.filter (fun B ↦ B.card > 1))).sum =
      ∑ B ∈ (List.filter (fun B ↦ B.card > 1) P.sorted_blocks).toFinset, NC.block_skip B := by
    rw [List.sum_toFinset]
    exact List.Nodup.filter _ (sort_nodup _ _)
  rw [NC.skip_eq_sum_parts, h_sum_eq, ←
    ‹∑ B ∈ P.sorted_blocks.toFinset, NC.block_skip B =
        ∑ B ∈ (List.filter (fun B ↦ decide (B.card > 1)) P.sorted_blocks).toFinset,
          NC.block_skip B›,
    ← ‹∑ B ∈ P.parts, NC.block_skip B = ∑ B ∈ P.sorted_blocks.toFinset, NC.block_skip B›]

lemma NC.block_skip_triple {a b c : ℕ} (h1 : a < b) (h2 : b < c) :
    NC.block_skip {a, b, c} = c - a - 2 := by
  unfold NC.block_skip
  have h_max_min :
    ({a, b, c} : Finset ℕ).max' (by exact ⟨a, by simp⟩) = c ∧
      ({a, b, c} : Finset ℕ).min' (by exact ⟨a, by simp⟩) = a := by
    simp [max', min', h1.le, h2.le]
    exact (h1.trans h2).le
  grind

lemma NC.block_skip_pair {u v : ℕ} (h : u < v) : NC.block_skip {u, v} = v - u - 1 := by
  -- By definition of `block_skip`, we have:
  simp [NC.block_skip]
  grind

lemma NC.block_skip_of_sort_eq_triple {B : Finset ℕ} {a b c : ℕ} (h : B.sort (· ≤ ·) = [a, b, c]) :
    NC.block_skip B = c - a - 2 := by
  have hB : B = {a, b, c} := by
    ext x
    replace h := congr_arg List.toFinset h
    rw [Finset.ext_iff] at h
    specialize h x
    aesop
  unfold block_skip
  simp [hB]
  have h_sorted : a ≤ b ∧ b ≤ c := by
    have h_sorted : List.Pairwise (· ≤ ·) (B.sort (· ≤ ·)) := by exact pairwise_sort _ _
    aesop
  grind +suggestions

lemma NC.block_skip_of_sort_eq_pair {B : Finset ℕ} {u v : ℕ} (h : B.sort (· ≤ ·) = [u, v]) :
    NC.block_skip B = v - u - 1 := by
  unfold block_skip
  simp +decide [min', max']
  have hB_eq : B = {u, v} := by exact sort_eq_pair_imp_eq_pair h
  by_cases hu : u = v <;> simp_all +decide
  cases le_total u v <;> simp_all +decide [sort]
  cases lt_or_gt_of_ne hu <;> simp_all +decide [Multiset.sort]
  · lia
  · erw [Quot.liftOn_mk] at h
    simp_all +decide [List.mergeSort]

lemma NC.toNC3_triple_skip_eq {B : Finset ℕ} (hB_subset : B ⊆ Icc 1 n) (hB_card : B.card = 3) :
    (toNC3_triple B hB_subset hB_card).skip = NC.block_skip B := by
  rw [toNC3_triple]
    -- Since `B` has cardinality 3, its sorted list `B.sort (·≤·)` is a list of length 3.
  obtain ⟨a, b, c, h_sorted⟩ : ∃ (a b c : ℕ), B.sort (· ≤ ·) = [a, b, c] := by
    have hB_sort : (B.sort (· ≤ ·)).length = 3 := by simp [hB_card]
    exact List.length_eq_three.mp hB_sort
  rw [NC.block_skip_of_sort_eq_triple h_sorted]
  split
  next a_1 b_1 c_1 heq =>
    simp_all only [List.cons.injEq, and_true]
    obtain ⟨left, right⟩ := h_sorted
    obtain ⟨left_1, right⟩ := right
    subst right left_1 left
    rfl
  next x =>
    simp_all only [List.cons.injEq, and_true, imp_false, not_and, forall_apply_eq_imp_iff₂,
      forall_apply_eq_imp_iff, forall_eq']

lemma NC.toNC3_pair_skip_eq {B1 B2 : Finset ℕ} (hB1_subset : B1 ⊆ Icc 1 n)
    (hB2_subset : B2 ⊆ Icc 1 n) (hB1_card : B1.card = 2) (hB2_card : B2.card = 2)
    (h_disjoint : Disjoint B1 B2)
    (h_noncrossing : ∀ a ∈ B1, ∀ b ∈ B2, ∀ c ∈ B1, ∀ d ∈ B2, a < b → b < c → c < d → False)
    (h_order :
      B1.max' (by
            rw [← card_pos, hB1_card]
            norm_num) <
        B2.max' (by
            rw [← card_pos, hB2_card]
            norm_num)) :
    (toNC3_pair B1 B2 hB1_subset hB2_subset hB1_card hB2_card h_disjoint h_noncrossing
          h_order).skip =
      NC.block_skip B1 + NC.block_skip B2 := by
  have h_transform : ∃ u v x y : ℕ, B1.sort (· ≤ ·) = [u, v] ∧ B2.sort (· ≤ ·) = [x, y] := by
    have h_sorted : ∀ (B : Finset ℕ), B.card = 2 → ∃ u v : ℕ, B.sort (· ≤ ·) = [u, v] := by
      intro B hB_card
      have :=
        List.length_eq_two.mp (show List.length (B.sort (· ≤ ·)) = 2 from by simp +decide [hB_card])
      aesop
    exact ⟨_, _, _, _, h_sorted B1 hB1_card |> Classical.choose_spec |> Classical.choose_spec,
        h_sorted B2 hB2_card |> Classical.choose_spec |> Classical.choose_spec⟩
  obtain ⟨u, v, x, y, hu, hv⟩ := h_transform
  unfold toNC3_pair
  have h_block_skip_B1 : NC.block_skip B1 = v - u - 1 := by
    convert NC.block_skip_of_sort_eq_pair hu using 1
  have h_block_skip_B2 : NC.block_skip B2 = y - x - 1 := by
    convert NC.block_skip_of_sort_eq_pair hv using 1
  unfold NC3.skip at *
  grind

/-- The skip statistic is preserved under the equivalence from `NC n 3` to `NC3 n`.
-/
theorem NC.toNC3_skip (hn : 3 ≤ n) (P : NC n 3) : (P.toNC3 hn).skip = P.skip := by
  have := length_non_singletons_eq_one_or_two hn P
  rcases this with h | h <;> simp_all +decide [NC.skip_eq_sum_sorted_non_singletons]
  · rw [List.length_eq_one_iff] at h
    obtain ⟨a, ha⟩ := h
    simp_all +decide [toNC3]
    apply_rules [NC.toNC3_triple_skip_eq]
  · rw [List.length_eq_two] at h
    obtain ⟨a, b, h⟩ := h
    simp_all +decide [toNC3]
    apply_rules [NC.toNC3_pair_skip_eq]

/-- The skip statistic is preserved under the equivalence from `NC3 n` to `NC n 3`. -/
theorem NC3.toNC_skip (hn : 3 ≤ n) (P : NC3 n) : P.toNC.skip = P.skip := by
  rw [← P.toNC_toNC3 hn, NC.toNC3_skip hn, P.toNC_toNC3 hn]

end Skip

section Area

/-- Define `NC.area_term` as the term in the area sum, and show `NC.area` is the sum of
these terms minus `n`. -/
def NC.area_term (P : NC n k) (B : Finset ℕ) : ℕ :=
  let maxB := if h : B.Nonempty then B.max' h else 0
  let smaller_blocks_size :=
    (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < maxB else False)).sum card
  maxB - smaller_blocks_size

lemma NC.area_eq_sum_area_term (P : NC n k) : NC.area P = (∑ B ∈ P.parts, NC.area_term P B) - n := by
  refine' congr_arg₂ _ (sum_bij (fun B _ ↦ B.val) _ _ _ _) rfl <;> simp
  unfold NC.area_term
  aesop

/-- The area term for the triple block `{a, b, c}` in the corresponding NC partition is 3. -/
lemma NC3.toNC_triple_area_term_block {n : ℕ} (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : b < c)
    (hn : c ≤ n) :
    let P := (triple a b c).toNC
    NC.area_term P {a, b, c} = 3 := by
  have h_smaller_blocks :
    let P := (triple a b c).toNC
    P.parts.filter (fun B' ↦ if h' : B'.Nonempty then B'.max' h' < c else False) =
      image (fun x ↦ {x}) (Icc 1 (c - 1) \ {a, b}) := by
    have h_parts :
      let P := (triple a b c).toNC
      P.parts = {{a, b, c}} ∪ image (fun x ↦ {x}) (Icc 1 n \ {a, b, c}) := by
      unfold toNC
      aesop
    ext
    simp [h_parts]
    constructor <;> intro h
    · grind
    · rcases h with ⟨x, ⟨⟨hx₁, hx₂⟩, hx₃, hx₄⟩, rfl⟩
      exact ⟨Or.inr ⟨x, ⟨⟨hx₁, by omega⟩, hx₃, hx₄, by omega⟩, rfl⟩, by simp, by
          simp
          omega⟩
  have h_card : (Icc 1 (c - 1) \ {a, b}).card = c - 3 := by
    rw [card_sdiff]
    norm_num [subset_iff, h, h1, h2]
    rw [show {a, b} ∩ Icc 1 (c - 1) = {a, b} from ?_]
    norm_num [card_insert_of_notMem, show a ≠ b by omega]
    omega
    exact Finset.inter_eq_left.mpr
        (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_sub_one_of_lt (by omega)⟩,
            Finset.singleton_subset_iff.mpr
              (Finset.mem_Icc.mpr ⟨by omega, Nat.le_sub_one_of_lt (by omega)⟩)⟩)
  unfold NC.area_term
  simp_all
    -- Substitute the cardinality of the set into the expression for the smaller blocks' size.
  have h_smaller_blocks_size :
    ∑ x ∈ (triple a b c).toNC.parts with
        x.Nonempty ∧ ((∀ y ∈ x, y < a) ∨ (∀ y ∈ x, y < b) ∨ ∀ y ∈ x, y < c), x.card =
      c - 3 := by
    convert congr_arg (fun s ↦ ∑ x ∈ s, x.card) h_smaller_blocks using 1
    · congr! 2
      grind
    · rw [sum_image] <;> aesop
  rw [h_smaller_blocks_size, max_def, max_def]
  split_ifs <;> omega

/-- For `x > c`, the area term for the singleton `{x}` in the triple partition is 1. -/
lemma NC3.toNC_triple_area_term_singleton_gt {n : ℕ} (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : b < c) (hn : c ≤ n) (x : ℕ) (hx : c < x) (hxn : x ≤ n) :
    let P := (triple a b c).toNC
    NC.area_term P {x} = 1 := by
  unfold NC.area_term
  have h_smaller_blocks_size :
    (((Icc 1 n \ ({a, b, c} : Finset ℕ)).image (fun x ↦ {x} : ℕ → Finset ℕ)) ∪
            {{a, b, c}}).filter
        (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      {{a, b, c}} ∪
        (Icc 1 (x - 1) \ ({a, b, c} : Finset ℕ)).image (fun x ↦ {x} : ℕ → Finset ℕ) := by
    ext
    simp [mem_image]
    constructor <;> intro h
    · grind
    · rcases h with (rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5⟩, rfl⟩) <;> simp_all
      · grind
      · exact ⟨Or.inr (by omega), by omega⟩
  simp_all
  erw [show
      (triple a b c).toNC.parts = {{a, b, c}} ∪ (Icc 1 n \ {a, b, c}).image (fun x ↦ {x}) from
      ?_]
  simp_all
  · rw [sum_insert] <;> norm_num
    · rw [card_sdiff]
      norm_num [subset_iff, *]
      rw [show ({a, b, c} ∩ Icc 1 (x - 1)) = {a, b, c} from ?_]
      simp +arith [*, card_insert_of_notMem, show a ≠ b by omega, show a ≠ c by omega,
        show b ≠ c by omega]
      · omega
      · ext
        simp [mem_inter, mem_Icc]
        rintro (rfl | rfl | rfl) <;> omega
    · grind
  · unfold toNC
    aesop

/-- For `1 ≤ x < a`, the area term for `{x}` is 1. -/
lemma NC3.toNC_triple_area_term_singleton_lt_a {n : ℕ} (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : b < c) (hn : c ≤ n) (x : ℕ) (hx : x < a) (hx1 : 1 ≤ x) :
    let P := (triple a b c).toNC
    NC.area_term P {x} = 1 := by
  have h_blocks :
    (triple a b c).toNC.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      image (fun y ↦ {y}) (Ico 1 x) := by
    have h_parts :
      (triple a b c).toNC.parts = {{a, b, c}} ∪ image (fun y ↦ {y}) (Icc 1 n \ {a, b, c}) := by
      unfold toNC
      aesop
    ext
    simp [h_parts]
    constructor
    · rintro ⟨(rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5⟩, rfl⟩), hy6, hy7⟩ <;> simp_all
      omega
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨Or.inr ⟨y, ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩, rfl⟩, by aesop⟩
  unfold NC.area_term
  simp_all
  rw [Nat.sub_sub_self (by omega)]

/-- For `a < x < b`, the area term for `{x}` is 2. -/
lemma NC3.toNC_triple_area_term_singleton_between_a_b {n : ℕ} (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : b < c) (hn : c ≤ n) (x : ℕ) (hx1 : a < x) (hx2 : x < b) :
    let P := (triple a b c).toNC
    NC.area_term P {x} = 2 := by
  have h_area_term :
    let P := (triple a b c).toNC
    NC.area_term P {x} =
      x -
        (∑
          B ∈
            filter
              (fun B ↦
                let maxB := if h : B.Nonempty then B.max' h else 0;
                maxB < x ∧ B ≠ {x})
              P.parts,
          B.card) := by
    unfold NC.area_term
    congr! 2
    ext
    aesop
      -- The set of blocks B in the partition where B is not {x} and the maximum
            -- of B is less than x is exactly the set of singletons {y} where y is in
            -- the range 1 to x-1 and y is not equal to a or b.
  have h_blocks :
    filter
        (fun B ↦
          let maxB := if h : B.Nonempty then B.max' h else 0;
          maxB < x ∧ B ≠ {x})
        (triple a b c).toNC.parts =
      image (fun y ↦ {y}) (Ico 1 x \ {a, b}) := by
    ext B
    simp [toNC]
    constructor <;> intro h
    · rcases h.1 with (rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5⟩, rfl⟩) <;> simp_all [max']
      omega
    · rcases h with ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4⟩, rfl⟩
      simp_all [Finset.ext_iff]
      grind
  simp_all
  rw [show Ico 1 x \ {a, b} = Ico 1 x \ {a} from ?_]
  · rw [card_sdiff]
    norm_num [subset_iff, hx1.le, hx2.le]
    rw [show {a} ∩ Ico 1 x = {a} from
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_inter.mpr ⟨mem_singleton_self _, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩,
            fun y hy ↦ by aesop⟩]
    norm_num [Nat.sub_sub, hx1.le]
    omega
  · ext y
    simp [mem_sdiff, mem_insert, mem_singleton]
    intros
    omega

/-- For `b < x < c`, the area term for `{x}` is 3. -/
lemma NC3.toNC_triple_area_term_singleton_between_b_c {n : ℕ} (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : b < c) (hn : c ≤ n) (x : ℕ) (hx1 : b < x) (hx2 : x < c) :
    let P := (triple a b c).toNC
    NC.area_term P {x} = 3 := by
  have h_card :
    ((triple a b c).toNC.parts.filter
            (fun B' ↦ if h' : B'.Nonempty then B'.max' h' < x else False)).sum
        card =
      x - 3 := by
    -- The blocks `B'` with `max(B') < x` are singletons `{y}` with `y < x`
            -- and `y \notin \{a, b, c\}`.
    have h_blocks :
      (triple a b c).toNC.parts.filter
          (fun B' ↦ if h' : B'.Nonempty then B'.max' h' < x else False) =
        image (fun y ↦ {y}) (Ico 1 x \ {a, b}) := by
      ext B'
      simp [toNC]
      constructor <;> intro h'
      · rcases h' with ⟨rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5⟩, rfl⟩, hB', hB''⟩ <;> simp_all
        omega
      · rcases h' with ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4⟩, rfl⟩
        exact ⟨Or.inr ⟨y, ⟨⟨hy1, by omega⟩, hy3, hy4, by omega⟩, rfl⟩, by simp, by
            simp
            omega⟩
    rw [h_blocks, sum_image] <;> norm_num
    rw [card_sdiff]
    norm_num [subset_iff]
    rw [show {a, b} ∩ Ico 1 x = {a, b} from ?_]
    simp +arith [*, Nat.sub_sub]
    · grind
    · exact Finset.inter_eq_left.mpr
          (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              Finset.singleton_subset_iff.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩)
  refine Nat.sub_eq_of_eq_add ?_
  simp_all
  omega

lemma NC3.toNC_area_triple {n : ℕ} (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : b < c) (hn : c ≤ n) :
    (triple a b c).toNC.area = 2 * c - a - b - 3 := by
  -- Apply the lemma that states the area of the triple partition is equal
        -- to the sum of the area terms minus n.
  have h_area_triple :
    (triple a b c).toNC.area =
      (∑ B ∈ (triple a b c).toNC.parts, NC.area_term (triple a b c).toNC B) - n :=
    (triple a b c).toNC.area_eq_sum_area_term
  have h_split_sum :
    ∑ B ∈ (triple a b c).toNC.parts, NC.area_term (triple a b c).toNC B =
      3 + ∑ x ∈ Icc 1 n \ {a, b, c}, NC.area_term (triple a b c).toNC {x} := by
    have h_split_sum :
      (triple a b c).toNC.parts = {{a, b, c}} ∪ image (fun x ↦ {x}) (Icc 1 n \ {a, b, c}) := by
      unfold toNC
      aesop
    rw [h_split_sum, sum_union] <;> norm_num
    · convert toNC_triple_area_term_block a b c h h1 h2 hn using 1
    · simp +contextual [Subset.antisymm_iff, subset_iff]
        -- Split the sum over the singletons into three parts: those less than a,
              -- those between a and b, and those between b and c.
  have h_split_sum_singletons :
    ∑ x ∈ Icc 1 n \ {a, b, c}, NC.area_term (triple a b c).toNC {x} =
      (∑ x ∈ Icc 1 (a - 1), NC.area_term (triple a b c).toNC {x}) +
            (∑ x ∈ Icc (a + 1) (b - 1), NC.area_term (triple a b c).toNC {x}) +
          (∑ x ∈ Icc (b + 1) (c - 1), NC.area_term (triple a b c).toNC {x}) +
        (∑ x ∈ Icc (c + 1) n, NC.area_term (triple a b c).toNC {x}) := by
    have h_split_sum_singletons :
      Icc 1 n \ {a, b, c} =
        Icc 1 (a - 1) ∪ Icc (a + 1) (b - 1) ∪ Icc (b + 1) (c - 1) ∪ Icc (c + 1) n := by
      ext x
      simp [mem_Icc, mem_sdiff, mem_union]
      exact ⟨fun hx ↦ by omega, fun hx ↦ by omega⟩
    rw [h_split_sum_singletons, sum_union, sum_union, sum_union] <;> norm_num [disjoint_right]
    omega
    · exact fun x hx₁ hx₂ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · exact fun x hx₁ hx₂ ↦
        ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
          -- Evaluate each sum separately.
  have h_sum_lt_a : ∑ x ∈ Icc 1 (a - 1), NC.area_term (triple a b c).toNC {x} = a - 1 := by
    have h_sum_lt_a : ∀ x ∈ Icc 1 (a - 1), NC.area_term (triple a b c).toNC {x} = 1 := by
      intro x hx
      simp at hx
      exact NC3.toNC_triple_area_term_singleton_lt_a a b c h h1 h2 hn x (by omega) (by omega)
    simpa using sum_congr rfl h_sum_lt_a
  have h_sum_between_a_b :
    ∑ x ∈ Icc (a + 1) (b - 1), NC.area_term (triple a b c).toNC {x} = 2 * (b - a - 1) := by
    have h_sum_between_a_b :
      ∀ x ∈ Icc (a + 1) (b - 1), NC.area_term (triple a b c).toNC {x} = 2 := by
      intro x hx
      simp at hx
      exact NC3.toNC_triple_area_term_singleton_between_a_b a b c h h1 h2 hn x (by omega) (by omega)
    rw [sum_congr rfl h_sum_between_a_b, sum_const, card_eq_sum_ones]
    norm_num
    omega
  have h_sum_between_b_c :
    ∑ x ∈ Icc (b + 1) (c - 1), NC.area_term (triple a b c).toNC {x} = 3 * (c - b - 1) := by
    -- For each $x$ in the range $b+1$ to $c-1$, the area term is $3$.
    have h_area_term_between_b_c :
      ∀ x ∈ Icc (b + 1) (c - 1), NC.area_term (triple a b c).toNC {x} = 3 := by
      intros x hx
      simp at hx
      apply NC3.toNC_triple_area_term_singleton_between_b_c a b c h h1 h2 hn x (by omega) (by omega)
    rw [sum_congr rfl h_area_term_between_b_c, sum_const, card_eq_sum_ones]
    norm_num
    omega
  have h_sum_gt_c : ∑ x ∈ Icc (c + 1) n, NC.area_term (triple a b c).toNC {x} = n - c := by
    rw [sum_congr rfl fun x hx ↦
        NC3.toNC_triple_area_term_singleton_gt a b c h h1 h2 hn x (Finset.mem_Icc.mp hx |>.1)
          (Finset.mem_Icc.mp hx |>.2)]
    simp
  omega

/-- The area term for the block `{a, b}` in the nonnested pair partition is 2. -/
lemma NC3.toNC_nonnested_area_term_block_ab {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    let P := (nonnested_pair a b c d).toNC
    NC.area_term P {a, b} = 2 := by
  simp
  convert NC3.toNC_triple_area_term_singleton_between_a_b a c d h h3 h2 (by omega) b (by omega)
      (by omega) using 1
  unfold NC.area_term toNC
  simp only [insert_nonempty, ↓reduceDIte, singleton_nonempty, max'_insert, max'_singleton,
    lt_sup_iff, max'_lt_iff, dite_eq_ite, if_false_right, union_insert, union_singleton, mem_insert,
    mem_singleton, not_or, filter_and, filter_or]
  rw [max_eq_right h1.le]
  have (s t : Finset (Finset ℕ)) : s = t → b - ∑ x ∈ s, x.card = b - ∑ x ∈ t, x.card := fun h ↦ by
    rw [h]
  apply this
  ext
  simp only [mem_inter, mem_filter, mem_insert, mem_image, mem_Icc, mem_union]
  constructor <;> rintro ⟨⟨rfl | rfl | ⟨x, hx, rfl⟩, hx'⟩, hx''⟩
  · simp at hx''
  · simp at hx''
    omega
  · simp at hx'' ⊢
    grind
  · simp at hx'' ⊢
    grind
  · simp_all
  · rename_i a_1 h_1
    simp_all only [zero_add, le_refl, true_and, and_true, implies_true]
    obtain ⟨left, right⟩ := hx''
    obtain ⟨⟨⟨left_1, right_3⟩, ⟨⟨left_2, right_4⟩, ⟨left_3, right_2⟩⟩⟩, rfl⟩ := h_1
    simp_all only [singleton_nonempty, singleton_inj, exists_eq_right, le_refl, and_self,
      not_false_eq_true, or_true, mem_singleton, forall_eq, true_and]
    refine ⟨Or.inr <| Or.inr ?_, Or.inr <| Or.inr <| Or.inr ?_⟩
    · apply Aesop.BuiltinRules.not_intro
      intro rfl
      simp_all only [Nat.lt_one_iff, lt_self_iff_false]
    · apply Aesop.BuiltinRules.not_intro
      intro rfl
      simp_all only [Nat.lt_one_iff, lt_self_iff_false]
  · simp_all only [Finset.Nonempty, le_add_iff_nonneg_left, zero_le, true_and, and_true,
      implies_true]
    grind

/-- The area term for the block `{c, d}` in the nonnested pair partition is 2. -/
lemma NC3.toNC_nonnested_area_term_block_cd {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    let P := (nonnested_pair a b c d).toNC
    NC.area_term P {c, d} = 2 := by
  unfold NC.area_term
  simp +zetaDelta at *
  rw [sum_eq_add_sum_diff_singleton]
  any_goals exact {a, b}
  · rw [show
        ({B' ∈ (nonnested_pair a b c d).toNC.parts |
              B'.Nonempty ∧ ((∀ y ∈ B', y < c) ∨ ∀ y ∈ B', y < d)} \
            {{a, b}}) =
          image (fun x ↦ {x} : ℕ → Finset ℕ) (Icc 1 d \ {a, b, c, d})
        from ?_]
    · rw [sum_image] <;> norm_num
      rw [card_sdiff]
      simp +arith [*]
      rw [show ({a, b, c, d} ∩ Icc 1 d) = {a, b, c, d} from ?_]
      · grind
      · ext x
        simp [mem_inter, mem_Icc]
        rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by omega, by omega⟩
    · ext B'
      simp [toNC]
      constructor
      · rintro ⟨⟨rfl | rfl | ⟨x, hx, rfl⟩, hB', hB''⟩, hB'''⟩ <;> simp_all [Finset.Nonempty]
        cases hB'' <;> omega
      · rintro ⟨x, hx, rfl⟩
        simp_all [Finset.ext_iff]
        exact ⟨⟨Or.inr <| Or.inr <| by omega, by omega⟩, x, by aesop⟩
  · unfold toNC
    aesop

/-- The set of blocks with max element less than `x` (where `x < a`) in the
  nonnested pair partition is exactly the set of singletons `{y}` for `y < x`. -/
lemma NC3.toNC_nonnested_smaller_blocks_lt_a {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx : x < a) (hx1 : 1 ≤ x) :
    let P := (nonnested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      image (fun y ↦ {y}) (Ico 1 x) := by
  ext B'
  simp [toNC]
  constructor <;> intro h
  · grind
  · rcases h with ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact
      ⟨Or.inr <| Or.inr <| ⟨y, ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩, rfl⟩,
        by aesop⟩

/-- For `x < a`, the area term for `{x}` in the nonnested pair partition is 1. -/
lemma NC3.toNC_nonnested_area_term_singleton_lt_a {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx : x < a) (hx1 : 1 ≤ x) :
    let P := (nonnested_pair a b c d).toNC
    NC.area_term P {x} = 1 := by
  unfold NC.area_term
  have h_smaller_blocks :
    let P := (nonnested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      image (fun y ↦ {y}) (Ico 1 x) := by
    exact let P := (nonnested_pair a b c d).toNC
      toNC_nonnested_smaller_blocks_lt_a a b c d h h1 h2 h3 h4 hn x hx hx1
  simp_all [sum_image]
  grind

/-- The set of blocks with max element less than `x` (where `a < x < b`) in the nonnested pair
partition is exactly the set of singletons `{y}` for `y < x` and `y ≠ a`.
-/
lemma NC3.toNC_nonnested_smaller_blocks_between_a_b {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx2 : x < b) :
    let P := (nonnested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      image (fun y ↦ {y}) (Ico 1 x \ {a}) := by
  ext
  constructor
  · simp +zetaDelta at *
    unfold toNC
    grind
  · simp +zetaDelta at *
    rintro y hy₁ hy₂ hy₃ rfl
    unfold toNC
    simp +decide [mem_insert, mem_singleton]
    grind

/-- For `a < x < b`, the area term for `{x}` in the nonnested pair partition is 2. -/
lemma NC3.toNC_nonnested_area_term_singleton_between_a_b {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a)
    (h1 : a < b) (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx1 : a < x)
    (hx2 : x < b) :
    let P := (nonnested_pair a b c d).toNC
    NC.area_term P {x} = 2 := by
  unfold NC.area_term
  have h_smaller_blocks :
    (nonnested_pair a b c d).toNC.parts.filter
        (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      image (fun y ↦ {y}) (Ico 1 x \ {a}) :=
    by convert NC3.toNC_nonnested_smaller_blocks_between_a_b a b c d h h1 h2 h3 h4 hn x hx2 using 1
  simp_all [sum_image, card_sdiff]
  omega

/-- The set of blocks with max element less than `x` (where `b < x < c`) in the nonnested pair
partition is exactly `{ {a, b} }` union the set of singletons `{y}` for `y < x` and `y ∉ {a, b}`. -/
lemma NC3.toNC_nonnested_smaller_blocks_between_b_c {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx1 : b < x) (hx2 : x < c) :
    let P := (nonnested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      {{a, b}} ∪ image (fun y ↦ {y}) (Ico 1 x \ {a, b}) := by
  have hB :
    let P := (nonnested_pair a b c d).toNC;
    P.parts =
      {{a, b}, {c, d}} ∪ (Icc 1 n \ ({a, b, c, d} : Finset ℕ)).image (fun y ↦ {y}) := by
    unfold toNC
    aesop
  ext B'
  simp [hB]
  constructor <;> intro h
  · rcases h with ⟨rfl | rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩, rfl⟩, ⟨y, hy⟩, hy'⟩ <;>
      simp_all [Finset.ext_iff]
    omega
  · rcases h with (rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4⟩, rfl⟩) <;> simp_all [Finset.Nonempty]
    · exact Nat.lt_trans h1 hx1
    · grind

/-- For `b < x < c`, the area term for `{x}` in the nonnested pair partition is 1. -/
lemma NC3.toNC_nonnested_area_term_singleton_between_b_c {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a)
    (h1 : a < b) (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx1 : b < x)
    (hx2 : x < c) :
    let P := (nonnested_pair a b c d).toNC
    NC.area_term P {x} = 1 := by
  have := @NC3.toNC_nonnested_smaller_blocks_between_b_c n a b c d h h1 h2 h3 h4 hn x hx1 hx2
  simp +zetaDelta at *
      -- Substitute the sum of the sizes of the smaller blocks into the area term formula.
  have h_area_term :
    let P := (nonnested_pair a b c d).toNC;
    P.area_term {x} = x - (2 + (x - 1 - 2)) := by
    convert congr_arg (fun s ↦ x - s.sum card) this using 1
    · unfold NC.area_term
      aesop
    · rw [sum_insert, sum_image] <;> norm_num
      · rw [card_sdiff]
        norm_num [subset_iff, h, h1.le, h3.le, h4.le]
        rw [show ({a, b} ∩ Ico 1 x) = {a, b} from ?_]
        norm_num [card_insert_of_notMem, show a ≠ b by omega]
        exact Finset.inter_eq_left.mpr
            (Finset.insert_subset_iff.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                Finset.singleton_subset_iff.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩)
      · intro y hy1 hy2 hy3 hy4 H
        simp_all [Subset.antisymm_iff, subset_iff]
  exact h_area_term.trans (Nat.sub_eq_of_eq_add <| by omega)

/-- The set of blocks with max element less than `x` (where `c < x < d`) in the nonnested pair
partition is exactly `{ {a, b} }` union the set of singletons `{y}` for `y < x`
and `y ∉ {a, b, c}`. -/
lemma NC3.toNC_nonnested_smaller_blocks_between_c_d {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx1 : c < x) (hx2 : x < d) :
    let P := (nonnested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      {{a, b}} ∪ image (fun y ↦ {y}) (Ico 1 x \ {a, b, c}) := by
  -- The blocks in the partition are {a, b}, {c, d}, and all singletons {y}
        -- where y is not a, b, c, or d.
  have h_blocks :
    (nonnested_pair a b c d).toNC.parts =
      {{a, b}, {c, d}} ∪ image (fun y ↦ {y}) (Icc 1 n \ {a, b, c, d}) := by
    unfold toNC
    aesop
  simp_all [Finset.ext_iff]
  intro B
  constructor <;> intro hB
  rcases hB with ⟨hB₁, hB₂, hB₃⟩
  rcases hB₁ with (hB₁ | hB₁ | ⟨y, ⟨⟨hy₁, hy₂⟩, hy₃, hy₄, hy₅, hy₆⟩, hy₇⟩) <;>
    simp_all [Finset.Nonempty]
  · omega
  · exact Or.inr ⟨y, ⟨⟨hy₁, by simpa [← hy₇] using hB₃ y (by simp [← hy₇])⟩, hy₃, hy₄, hy₅⟩, hy₇⟩
  · rcases hB with (hB | ⟨y, ⟨⟨hy₁, hy₂⟩, hy₃, hy₄, hy₅⟩, hy₆⟩) <;> simp_all [Finset.Nonempty]
    · constructor <;> omega
    · exact ⟨Or.inr <| Or.inr <| ⟨y, ⟨⟨hy₁, by omega⟩, hy₃, hy₄, hy₅, by omega⟩, hy₆⟩,
          ⟨y, by simp [← hy₆]⟩, fun z hz ↦ by grind⟩

/-- For `c < x < d`, the area term for `{x}` in the nonnested pair partition is 2. -/
lemma NC3.toNC_nonnested_area_term_singleton_between_c_d {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a)
    (h1 : a < b) (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx1 : c < x)
    (hx2 : x < d) :
    let P := (nonnested_pair a b c d).toNC
    NC.area_term P {x} = 2 := by
  have h_smaller_blocks :
    let P := (nonnested_pair a b c d).toNC;
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      {{a, b}} ∪ image (fun y ↦ {y}) (Ico 1 x \ {a, b, c}) := by
    exact let P := (nonnested_pair a b c d).toNC
      toNC_nonnested_smaller_blocks_between_c_d a b c d h h1 h2 h3 h4 hn x hx1 hx2
  have h_card_smaller_blocks :
    (let P := (nonnested_pair a b c d).toNC;
      (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False)).sum card) =
      2 + (x - 1) - 3 := by
    have h_card_smaller_blocks :
      (let P := (nonnested_pair a b c d).toNC;
        (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False)).sum card) =
        2 + (card (Ico 1 x \ {a, b, c})) := by
      field_simp
      rw [h_smaller_blocks, sum_union] <;> norm_num
      · rw [card_pair (by omega)]
      · simp +contextual [Subset.antisymm_iff, subset_iff]
    rw [h_card_smaller_blocks, card_sdiff]
    norm_num [subset_iff]
    rw [show {a, b, c} ∩ Ico 1 x = {a, b, c} from ?_]
    norm_num [card_insert_of_notMem, show a ≠ b by omega, show a ≠ c by omega, show b ≠ c by omega]
    omega
    ext
    simp [mem_inter, mem_Ico]
    rintro (rfl | rfl | rfl) <;> omega
  convert congr_arg (fun y ↦ x - y) h_card_smaller_blocks using 1
  omega

/-- The set of blocks with max element less than `x` (where `x > d`) in the nonnested pair
partition is exactly `{ {a, b}, {c, d} }` union the set of singletons `{y}` for `y < x`
and `y ∉ {a, b, c, d}`. -/
lemma NC3.toNC_nonnested_smaller_blocks_gt_d {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx : d < x) (hxn : x ≤ n) :
    let P := (nonnested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      {{a, b}, {c, d}} ∪ image (fun y ↦ {y}) (Ico 1 x \ {a, b, c, d}) := by
  have h_parts :
    (nonnested_pair a b c d).toNC.parts =
      {{a, b}, {c, d}} ∪ image (fun y ↦ {y} : ℕ → Finset ℕ) (Icc 1 n \ {a, b, c, d}) := by
    unfold toNC
    aesop
  simp_all [Finset.ext_iff]
  intro B
  constructor
  · rintro ⟨hB₁, hB₂, hB₃⟩
    rcases hB₁ with (hB₁ | hB₁ | ⟨y, ⟨⟨hy₁, hy₂⟩, hy₃, hy₄, hy₅, hy₆⟩, hy₇⟩) <;>
      simp_all [Finset.Nonempty]
    exact Or.inr <| Or.inr <| ⟨y, ⟨⟨hy₁, by grind⟩, hy₃, hy₄, hy₅, hy₆⟩, hy₇⟩
  · rintro (h | h | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩, hy7⟩) <;> simp_all [Finset.Nonempty]
    · constructor <;> omega
    · omega
    · exact ⟨Or.inr <| Or.inr <| ⟨y, ⟨⟨hy1, by omega⟩, hy3, hy4, hy5, hy6⟩, hy7⟩,
          ⟨y, by simpa using hy7 y |>.1 rfl⟩, fun z hz ↦ by grind⟩

/-- For `x < a`, the area term for `{x}` in the nonnested pair partition is 1. -/
lemma NC3.toNC_nonnested_area_term_singleton_lt_a' {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx : x < a) (hx1 : 1 ≤ x) :
    let P := (nonnested_pair a b c d).toNC
    NC.area_term P {x} = 1 :=
  by convert NC3.toNC_nonnested_area_term_singleton_lt_a a b c d h h1 h2 h3 h4 hn x hx hx1 using 1

/-- For `x > d`, the area term for `{x}` in the nonnested pair partition is 1. -/
lemma NC3.toNC_nonnested_area_term_singleton_gt_d {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : b < c) (hn : d ≤ n) (x : ℕ) (hx : d < x) (hxn : x ≤ n) :
    let P := (nonnested_pair a b c d).toNC
    NC.area_term P {x} = 1 := by
  have h_sum_smaller_blocks :
    (let P := (nonnested_pair a b c d).toNC;
          P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False)).sum
        card =
      x - 1 := by
    have h_sum_smaller_blocks :
      (let P := (nonnested_pair a b c d).toNC;
        P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False)) =
        {{a, b}, {c, d}} ∪ image (fun y ↦ {y}) (Ico 1 x \ {a, b, c, d}) :=
      by convert NC3.toNC_nonnested_smaller_blocks_gt_d a b c d h h1 h2 h3 h4 hn x hx hxn using 1
    rw [h_sum_smaller_blocks, sum_union] <;> norm_num
    · rw [card_sdiff]
      norm_num [subset_iff]
      rw [sum_pair] <;>
        norm_num [inter_comm, inter_left_comm, inter_assoc,
          show a ∈ Ico 1 x from Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          show b ∈ Ico 1 x from Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          show c ∈ Ico 1 x from Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          show d ∈ Ico 1 x from Finset.mem_Ico.mpr ⟨by omega, by omega⟩]
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem] <;>
          simp +arith [*, ne_of_lt]
        · grind
        · grind
      · grind
    · simp +contextual [Subset.antisymm_iff, subset_iff]
  convert h_sum_smaller_blocks.symm ▸ tsub_tsub_cancel_of_le _ using 1
  omega

lemma NC3.toNC_area_nonnested {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    (nonnested_pair a b c d).toNC.area = b + d - a - c - 2 := by
  rw [NC.area_eq_sum_area_term]
    -- Split the sum into the sum over the blocks {a, b} and {c, d}, and the sum over the singletons.
  have h_split_sum :
    ∑ B ∈ (nonnested_pair a b c d).toNC.parts, NC.area_term (nonnested_pair a b c d).toNC B =
      2 * 2 + ∑ x ∈ Icc 1 n \ {a, b, c, d}, NC.area_term (nonnested_pair a b c d).toNC {x} := by
    have h_split_sum :
      (nonnested_pair a b c d).toNC.parts =
        {{a, b}, {c, d}} ∪ image (fun x ↦ {x}) (Icc 1 n \ {a, b, c, d}) := by
      unfold toNC
      simp_all only [union_insert, union_singleton, mem_insert, mem_singleton, not_or, insert_union,
        singleton_union]
      ext a_1 : 1
      simp_all only [mem_insert, mem_image, mem_filter, mem_Icc, mem_sdiff, mem_singleton, not_or]
      apply Iff.intro
      · intro a_2
        cases a_2 with
        | inl h_1 =>
          subst h_1
          simp_all only [true_or]
        | inr h_2 =>
          cases h_2 with
          | inl h_1 =>
            subst h_1
            simp_all only [true_or, or_true]
          | inr h_3 =>
            obtain ⟨w, ⟨left, rfl⟩⟩ := h_3
            simp_all only [singleton_inj, exists_eq_right, and_self, not_false_eq_true, or_true]
      · intro a_2
        cases a_2 with
        | inl h_1 =>
          subst h_1
          simp_all only [true_or]
        | inr h_2 =>
          cases h_2 with
          | inl h_1 =>
            subst h_1
            simp_all only [true_or, or_true]
          | inr h_3 =>
            obtain ⟨w, ⟨left, rfl⟩⟩ := h_3
            simp_all only [singleton_inj, exists_eq_right, and_self, not_false_eq_true, or_true]
    rw [h_split_sum, sum_union] <;> norm_num [sum_image]
    · rw [sum_pair]
      · norm_num [NC3.toNC_nonnested_area_term_block_ab, NC3.toNC_nonnested_area_term_block_cd]
      simp only [ne_eq, Subset.antisymm_iff, subset_iff, mem_insert, mem_singleton,
        forall_eq_or_imp, forall_eq, not_and, not_or, and_imp]
      omega
    · refine ⟨fun x _ _ h _ _ _ ↦ ?_, fun x _ _ _ _ h _ ↦ ?_⟩ <;>
        { contrapose! h
          simp only [Subset.antisymm_iff, subset_iff, mem_singleton, mem_insert,
            forall_eq_or_imp] at h
          exact h.2.1.symm
        }
  have h_split_singletons :
    ∑ x ∈ Icc 1 n \ {a, b, c, d}, NC.area_term (nonnested_pair a b c d).toNC {x} =
      (∑ x ∈ Ico 1 a, NC.area_term (nonnested_pair a b c d).toNC {x}) +
              (∑ x ∈ Ico (a + 1) b, NC.area_term (nonnested_pair a b c d).toNC {x}) +
            (∑ x ∈ Ico (b + 1) c, NC.area_term (nonnested_pair a b c d).toNC {x}) +
          (∑ x ∈ Ico (c + 1) d, NC.area_term (nonnested_pair a b c d).toNC {x}) +
        (∑ x ∈ Ico (d + 1) (n + 1), NC.area_term (nonnested_pair a b c d).toNC {x}) := by
    have h_split_singletons :
      Icc 1 n \ {a, b, c, d} =
        Ico 1 a ∪ Ico (a + 1) b ∪ Ico (b + 1) c ∪ Ico (c + 1) d ∪ Ico (d + 1) (n + 1) := by
      ext x
      simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, not_or, union_assoc, mem_union,
        mem_Ico]
      grind
    rw [h_split_singletons, sum_union, sum_union, sum_union, sum_union] <;> simp [disjoint_right]
    · intros
      omega
    · exact fun x hx₁ hx₂ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · exact fun x hx₁ hx₂ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
    · exact fun x hx₁ hx₂ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
  have h_eval_intervals :
    (∑ x ∈ Ico 1 a, NC.area_term (nonnested_pair a b c d).toNC {x}) = (a - 1) * 1 ∧
      (∑ x ∈ Ico (a + 1) b, NC.area_term (nonnested_pair a b c d).toNC {x}) = (b - a - 1) * 2 ∧
        (∑ x ∈ Ico (b + 1) c, NC.area_term (nonnested_pair a b c d).toNC {x}) = (c - b - 1) * 1 ∧
          (∑ x ∈ Ico (c + 1) d, NC.area_term (nonnested_pair a b c d).toNC {x}) =
              (d - c - 1) * 2 ∧
            (∑ x ∈ Ico (d + 1) (n + 1), NC.area_term (nonnested_pair a b c d).toNC {x}) =
              (n - d) * 1 := by
    refine' ⟨_, _, _, _, _⟩
    · rw [sum_congr rfl fun x hx ↦
          NC3.toNC_nonnested_area_term_singleton_lt_a' a b c d h h1 h2 h3 h4 hn x (by
              simp at hx
              omega) (by
              simp at hx
              omega)]
      simp
    · rw [sum_congr rfl fun x hx ↦
          NC3.toNC_nonnested_area_term_singleton_between_a_b a b c d h h1 h2 h3 h4 hn x (by
              simp at hx
              omega) (by
              simp at hx
              omega)]
      simp +arith [Nat.sub_sub]
    · rw [sum_congr rfl fun x hx ↦
          NC3.toNC_nonnested_area_term_singleton_between_b_c a b c d h h1 h2 h3 h4 hn x (by
              simp at hx
              omega) (by
              simp at hx
              omega)]
      simp +arith [Nat.sub_sub]
    · rw [sum_congr rfl fun x hx ↦
          NC3.toNC_nonnested_area_term_singleton_between_c_d a b c d h h1 h2 h3 h4 hn x (by
              simp at hx
              omega) (by
              simp at hx
              omega)]
      simp +arith [Nat.sub_sub]
    · rw [sum_congr rfl fun x hx ↦
          NC3.toNC_nonnested_area_term_singleton_gt_d a b c d h h1 h2 h3 h4 hn x (by
              simp at hx
              omega) (by
              simp at hx
              omega)]
      simp +arith
  grind

/-- The area term for the block `{c, d}` in the nested pair partition is 3.
-/
lemma NC3.toNC_nested_area_term_block_cd {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : d < b) (hn : b ≤ n) :
    let P := (nested_pair a b c d).toNC
    NC.area_term P {c, d} = 3 := by
  unfold NC.area_term
  simp +decide [*]
  unfold toNC
  simp +decide [filter_insert, *]
  split_ifs <;> simp_all +decide [filter_image, filter_filter]
  · omega
  · rw [show
        filter (fun x ↦ (¬x = c ∧ ¬x = a ∧ ¬x = b ∧ ¬x = d) ∧ (x < c ∨ x < d)) (Icc 1 n) =
          Icc 1 (d - 1) \ {a, c, d}
        from ?_]
    · rw [card_sdiff]
      norm_num [subset_iff, h3.le, h2.le]
      grind
    · grind

/-- For `x < a`, the area term for `{x}` in the nested pair partition is 1.
-/
lemma NC3.toNC_nested_area_term_singleton_lt_a {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx : x < a) (hx1 : 1 ≤ x) :
    let P := (nested_pair a b c d).toNC
    NC.area_term P {x} = 1 := by
  convert NC3.toNC_triple_area_term_singleton_lt_a _ _ _ _ _ _ _ _ using 1
  rotate_left
  exact n
  exact a
  exact c
  exact b
  all_goals try linarith
  exact x
  unfold NC.area_term
  simp +decide [hx, hx1]
  unfold toNC
  simp +decide [*]
  congr! 2
  refine' sum_bij (fun x hx ↦ x) _ _ _ _ <;> simp +decide [*, mem_insert, mem_image]
  · grind +revert
  · grind

/-- The set of blocks with max element less than `x` (where `a < x < c`) in the nested pair
partition is exactly the set of singletons `{y}` for `y < x` and `y ≠ a`. -/
lemma NC3.toNC_nested_smaller_blocks_between_a_c {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx2 : x < c) :
    let P := (nested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      image (fun y ↦ {y}) (Ico 1 x \ {a}) := by
  -- The partition P consists of blocks {a, b}, {c, d}, and singletons {y} for y ∉ {a, b, c, d}.
  have h_parts :
    (nested_pair a b c d).toNC.parts =
      {{a, b}, {c, d}} ∪ image (fun y ↦ {y}) (Icc 1 n \ {a, b, c, d}) := by
    unfold toNC
    aesop
  ext B'
  simp [h_parts]
  constructor
  · rintro ⟨rfl | rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩, rfl⟩, hB₁, hB₂⟩ <;>
      simp_all [Finset.ext_iff]
    · omega
    · omega
  · rintro ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, rfl⟩
    refine' ⟨_, _, _⟩ <;> simp_all [Finset.ext_iff]
    grind

/-- For `a < x < c`, the area term for `{x}` in the nested pair partition is 2. -/
lemma NC3.toNC_nested_area_term_singleton_between_a_c {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx1 : a < x) (hx2 : x < c) :
    let P := (nested_pair a b c d).toNC
    NC.area_term P {x} = 2 := by
  unfold NC.area_term
  have h_smaller_blocks :
    let P := (nested_pair a b c d).toNC
    (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False)).sum card =
      (Ico 1 x \ {a}).card := by
    have h_smaller_blocks :
      let P := (nested_pair a b c d).toNC
      (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False)) =
        image (fun y ↦ {y}) (Ico 1 x \ {a}) := by
      exact let P := (nested_pair a b c d).toNC
        toNC_nested_smaller_blocks_between_a_c a b c d h h1 h2 h3 h4 hn x hx2
    aesop
  simp_all [card_sdiff, card_singleton]
  omega

/-- For `x < a`, the area term for `{x}` in the nested pair partition is 1. -/
lemma NC3.toNC_nested_area_term_singleton_lt_a' {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx : x < a) (hx1 : 1 ≤ x) :
    let P := (nested_pair a b c d).toNC
    NC.area_term P {x} = 1 :=
  by convert NC3.toNC_nested_area_term_singleton_lt_a a b c d h h1 h2 h3 h4 hn x hx hx1 using 1

/-- The set of blocks with max element less than `x` (where `c < x < d`) in the nested pair
partition is exactly the set of singletons `{y}` for `y < x` and `y ∉ {a, c}`. -/
lemma NC3.toNC_nested_smaller_blocks_between_c_d {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx2 : x < d) :
    let P := (nested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      image (fun y ↦ {y}) (Ico 1 x \ {a, c}) := by
  -- The set of blocks with max element less than `x` (where `c < x < d`) in
        -- the nested pair partition is exactly the set of singletons `{y}` for
        -- `y < x` and `y \notin \{a, c\}`. This follows from the definition of
        -- the nested pair partition.
  ext B'
  simp [toNC]
  constructor <;> intro hB'
  · rcases hB' with ⟨rfl | rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩, rfl⟩, hB'1, hB'2⟩ <;>
        simp_all [Finset.ext_iff] <;>
      omega
  · rcases hB' with ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4⟩, rfl⟩
    exact ⟨Or.inr <| Or.inr ⟨y, by omega, rfl⟩, by aesop⟩

/-- The set of blocks with max element less than `x` (where `d < x < b`) in the nested pair
partition is exactly `{ {c, d} }` union the set of singletons `{y}` for `y < x`
and `y ∉ {a, c, d}`. -/
lemma NC3.toNC_nested_smaller_blocks_between_d_b {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx1 : d < x) (hx2 : x < b) :
    let P := (nested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      {{c, d}} ∪ image (fun y ↦ {y}) (Ico 1 x \ {a, c, d}) := by
  ext B'
  simp [toNC]
  constructor
  · rintro ⟨(rfl | rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩, rfl⟩), hB₁, hB₂⟩ <;> simp_all
    omega
  · rintro (rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5⟩, rfl⟩) <;> simp_all [Finset.ext_iff]
    · omega
    · exact Or.inr <| Or.inr ⟨by omega, by omega⟩

/-- For `c < x < d`, the area term for `{x}` in the nested pair partition is 3. -/
lemma NC3.toNC_nested_area_term_singleton_between_c_d {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx1 : c < x) (hx2 : x < d) :
    let P := (nested_pair a b c d).toNC
    NC.area_term P {x} = 3 := by
  unfold NC.area_term
  have h_smaller_blocks :
    let P := (nested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      image (fun y ↦ {y}) (Ico 1 x \ {a, c}) := by
    exact let P := (nested_pair a b c d).toNC
      toNC_nested_smaller_blocks_between_c_d a b c d h h1 h2 h3 h4 hn x hx2
  simp_all [sum_image]
  rw [card_sdiff]
  norm_num [subset_iff, hx1.le, hx2.le, h3.le, h4.le]
  rw [show ({a, c} ∩ Ico 1 x) = {a, c} from ?_]
  simp +arith [*, Nat.sub_sub]
  · rw [card_insert_of_notMem, card_singleton] <;> norm_num
    omega
    omega
  · exact Finset.inter_eq_left.mpr
        (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩)

/-- For `d < x < b`, the area term for `{x}` in the nested pair partition is 2. -/
lemma NC3.toNC_nested_area_term_singleton_between_d_b {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx1 : d < x) (hx2 : x < b) :
    let P := (nested_pair a b c d).toNC
    NC.area_term P {x} = 2 := by
  unfold NC.area_term
  have h_smaller_blocks :
    (let P := (nested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ (if h : B'.Nonempty then B'.max' h < x else False)) =
      {{c, d}} ∪ image (fun y ↦ {y}) (Ico 1 x \ {a, c, d})) := by
    exact let P := (nested_pair a b c d).toNC
      toNC_nested_smaller_blocks_between_d_b a b c d h h1 h2 h3 h4 hn x hx1 hx2
  have h_card_smaller_blocks :
    (let P := (nested_pair a b c d).toNC
    (P.parts.filter (fun B' ↦ (if h : B'.Nonempty then B'.max' h < x else False))).sum card =
      2 + (x - 1 - 3)) := by
    simp_all
    rw [sum_insert] <;> norm_num
    · rw [card_sdiff]
      norm_num [subset_iff]
      rw [show {a, c, d} ∩ Ico 1 x = {a, c, d} from ?_]
      norm_num [card_insert_of_notMem, show a ≠ c by omega, show a ≠ d by omega,
        show c ≠ d by omega]
      ext
      simp
      rintro (rfl | rfl | rfl) <;> exact ⟨by omega, by omega⟩
    · grind
  simp +zetaDelta at *
  omega

/-- The set of blocks with max element less than `x` (where `x > b`) in the nested pair partition
is exactly `{ {a, b}, {c, d} }` union the set of singletons `{y}` for `y < x`
and `y ∉ {a, b, c, d}`. -/
lemma NC3.toNC_nested_smaller_blocks_gt_b {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx : b < x) (hxn : x ≤ n) :
    let P := (nested_pair a b c d).toNC
    P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < x else False) =
      {{a, b}, {c, d}} ∪ image (fun y ↦ {y}) (Ico 1 x \ {a, b, c, d}) := by
  rw [eq_comm]
  ext B'
  simp [toNC]
  constructor <;> intro hB'
  rcases hB' with (rfl | rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩, rfl⟩) <;>
    simp_all [nonempty_iff_ne_empty]
  · omega
  · grind
  · exact Or.inr <| Or.inr <| by omega
  · grind

/-- For `x > b`, the area term for `{x}` in the nested pair partition is 1. -/
lemma NC3.toNC_nested_area_term_singleton_gt_b {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b)
    (h2 : c < d) (h3 : a < c) (h4 : d < b) (hn : b ≤ n) (x : ℕ) (hx : b < x) (hxn : x ≤ n) :
    let P := (nested_pair a b c d).toNC
    NC.area_term P {x} = 1 := by
  have := @toNC_nested_smaller_blocks_gt_b n a b c d
  unfold NC.area_term
  simp_all
  rw [sum_insert, sum_insert] <;> norm_num
  · rw [card_sdiff]
    simp +arith [*]
    rw [show ({a, b, c, d} ∩ Ico 1 x) = {a, b, c, d} from ?_]
    · grind
    · ext
      simp [mem_inter, mem_Ico]
      rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by omega, by omega⟩
  · intro y hy₁ hy₂ hy₃ hy₄ hy₅ hy₆ H
    rw [Finset.ext_iff] at H
    have := H y
    have := H c
    have := H d
    aesop
  · grind

set_option maxHeartbeats 800000 in
/-- The area of the nested pair partition is `d + b - a - c - 3`.
-/
lemma NC3.toNC_area_nested {n : ℕ} (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : d < b) (hn : b ≤ n) : (nested_pair a b c d).toNC.area = d + b - a - c - 3 := by
  convert NC.area_eq_sum_area_term (nested_pair a b c d h h1 h2 h3 h4 hn |> toNC) using 1
  have h_area_terms :
    ∀ x ∈ Icc 1 n \ {a, b, c, d},
      NC.area_term (nested_pair a b c d h h1 h2 h3 h4 hn).toNC {x} =
        if x < a then 1 else if x < c then 2 else if x < d then 3 else if x < b then 2 else 1 :=
    by grind +suggestions
  have h_area_terms :
    ∑ B ∈ (nested_pair a b c d h h1 h2 h3 h4 hn).toNC.parts,
        NC.area_term (nested_pair a b c d h h1 h2 h3 h4 hn).toNC B =
      2 + 3 +
        ∑ x ∈ Icc 1 n \ {a, b, c, d},
          (if x < a then 1 else if x < c then 2 else if x < d then 3 else if x < b then 2 else 1) := by
    have h_area_terms :
      (nested_pair a b c d h h1 h2 h3 h4 hn).toNC.parts =
        {{a, b}, {c, d}} ∪ image (fun x ↦ {x}) (Icc 1 n \ {a, b, c, d}) := by
      ext B
      simp [toNC]
      grind
    rw [h_area_terms, sum_union]
    · rw [sum_pair]
      · rw [sum_image] <;> norm_num
        rw [sum_congr rfl ‹_›]
        rw [show (nested_pair a b c d h h1 h2 h3 h4 hn).toNC.area_term {a, b} = 2 from ?_,
          show (nested_pair a b c d h h1 h2 h3 h4 hn).toNC.area_term {c, d} = 3 from ?_]
        · exact toNC_nested_area_term_block_cd a b c d h h1 h2 h3 h4 hn
        · unfold NC.area_term
          simp +decide [max', h1.le]
          rw [show
              (nested_pair a b c d h h1 h2 h3 h4 hn).toNC.parts.filter
                  (fun x ↦ x.Nonempty ∧ ∀ i ∈ x, i < b) =
                {{c, d}} ∪ image (fun x ↦ {x}) (Ico 1 b \ {a, b, c, d})
              from ?_]
          · rw [sum_union] <;> norm_num
            · rw [card_sdiff]
              norm_num [subset_iff, h1.le, h2.le, h3.le, h4.le]
              grind
            · simp +contextual [Subset.antisymm_iff, subset_iff]
          · ext
            simp [h_area_terms]
            constructor
            · rintro ⟨rfl | rfl | ⟨x, hx, rfl⟩, hx', hx''⟩ <;> simp_all +decide
            · rintro (rfl | ⟨x, hx, rfl⟩) <;> simp_all +decide
              · linarith
              · grind
      · grind
    · simp +contextual [Subset.antisymm_iff, subset_iff]
  rw [h_area_terms]
  rw [show (Icc 1 n \ {a, b, c, d}) = Icc 1 n \ {a, b, c, d} from rfl, sum_ite]
  simp +arith +decide
  rw [show (filter (fun x ↦ x < a) (Icc 1 n \ {a, b, c, d})) = Ico 1 a from ?_, card_eq_sum_ones]
  norm_num [sum_ite]
  ring_nf
  · rw [show
        (filter (fun x ↦ x < c) (filter (fun x ↦ a ≤ x) (Icc 1 n \ {a, b, c, d}))) = Ico (a + 1) c
        from ?_,
      show
        (filter (fun x ↦ x < d)
            (filter (fun x ↦ c ≤ x) (filter (fun x ↦ a ≤ x) (Icc 1 n \ {a, b, c, d})))) =
          Ico (c + 1) d
        from ?_,
      show
        (filter (fun x ↦ x < b)
            (filter (fun x ↦ d ≤ x)
              (filter (fun x ↦ c ≤ x) (filter (fun x ↦ a ≤ x) (Icc 1 n \ {a, b, c, d}))))) =
          Ico (d + 1) b
        from ?_]
    · rw [show
          (filter (fun x ↦ b ≤ x)
              (filter (fun x ↦ d ≤ x)
                (filter (fun x ↦ c ≤ x) (filter (fun x ↦ a ≤ x) (Icc 1 n \ {a, b, c, d}))))) =
            Icc (b + 1) n
          from ?_]
      norm_num [card_sdiff, card_singleton, card_range]
      ring_nf
      · omega
      · ext
        simp [mem_Icc]
        grind +qlia
    · grind
    · grind
    · grind
  · grind

/-- The area statistic is preserved under the equivalence from `NC3 n` to `NC n 3`. -/
theorem NC3.toNC_area (P : NC3 n) : P.toNC.area = P.area := by
  rcases P with ⟨a, b, c, h, h1, h2, hn⟩ | ⟨a, b, c, d, h, h1, h2, h3, h4, hn⟩ |
    ⟨a, b, c, d, h, h1, h2, h3, h4, hn⟩
  · convert toNC_area_triple a b c h h1 h2 hn using 1
  · convert toNC_area_nonnested a b c d h h1 h2 h3 h4 hn using 1
  · convert toNC_area_nested a b c d h h1 h2 h3 h4 hn using 1

/-- The area statistic is preserved under the equivalence from `NC n 3` to `NC3 n`. -/
theorem NC.toNC3_area (hn : 3 ≤ n) (P : NC n 3) : (P.toNC3 hn).area = P.area := by
  rw [← NC3.toNC_area, toNC3_toNC]

end Area

/-! ## Mingarc -/

section Mingarc

/-- The block maxima finset for a triple partition `{a,b,c}` is `Icc 1 n \ {a, b}`. -/
lemma NC3.toNC_triple_blockMaximaFinset (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : b < c)
    (hn : c ≤ n) : (triple a b c h h1 h2 hn : NC3 n).toNC.blockMaximaFinset = Icc 1 n \ {a, b} := by
  ext x
  simp +decide [blockMaximaFinset, toNC]
  grind

/-- The block maxima finset for a nonnested pair partition is `Icc 1 n \ {a, c}`. -/
lemma NC3.toNC_nonnested_blockMaximaFinset (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    (nonnested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.blockMaximaFinset = Icc 1 n \ {a, c} := by
  ext x
  constructor
  · unfold blockMaximaFinset
    simp +decide [mem_image, mem_sdiff]
    rintro B hB rfl
    rcases Finset.mem_insert.mp hB with (rfl | hB) <;> simp_all +decide [max']
    · exact ⟨⟨by linarith, by linarith⟩, by
          rw [max_eq_right (by linarith)]
          linarith⟩
    · rcases hB with (rfl | ⟨x, hx, rfl⟩) <;> simp_all +decide [sup'_eq_sup]
      exact ⟨⟨Or.inl (by linarith), by linarith⟩, by
          rw [max_eq_right (by linarith)]
          linarith⟩
  · simp +decide [blockMaximaFinset]
    intro hx₁ hx₂ hx₃ hx₄
    by_cases hx₅ : x = b ∨ x = d
    · rcases hx₅ with (rfl | rfl) <;> simp_all +decide [max']
      · use {a, x}
        simp +decide [toNC]
        linarith
      · use {c, x}
        simp +decide [*, toNC]
        linarith
    · use {x}
      simp +decide [*, toNC]
      tauto

/-- The block maxima finset for a nested pair partition is `Icc 1 n \ {a, c}`. -/
lemma NC3.toNC_nested_blockMaximaFinset (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : d < b) (hn : b ≤ n) :
    (nested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.blockMaximaFinset = Icc 1 n \ {a, c} := by
  -- The block maxima of the non-singleton blocks are b and d.
  have h_non_singletons :
    (nested_pair a b c d h h1 h2 h3 h4 hn).toNC.blockMaximaFinset =
      {b, d} ∪ (Icc 1 n \ {a, b, c, d}) := by
    ext x
    simp [blockMaximaFinset]
    constructor
    · unfold toNC
      simp +decide
      rintro x (rfl | rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩, rfl⟩) <;> simp +decide [*, max']
      · grind
      · grind +qlia
      · grind
    · rintro (rfl | rfl | ⟨⟨hx₁, hx₂⟩, hx₃, hx₄, hx₅, hx₆⟩)
      · unfold toNC
        simp +decide [max']
        exact ⟨_, Or.inl rfl, by simp +decide [sup'_eq_sup, h1.le]⟩
      · simp +decide [toNC]
        exact ⟨_, Or.inr <| Or.inl rfl, by simp +decide [max', h2.le]⟩
      · use {x}
        simp +decide [toNC]
        aesop
  grind

/-- The block minima finset for a triple partition `{a,b,c}` is `Icc 1 n \ {b, c}`. -/
lemma NC3.toNC_triple_blockMinimaFinset (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : b < c)
    (hn : c ≤ n) : (triple a b c h h1 h2 hn : NC3 n).toNC.blockMinimaFinset = Icc 1 n \ {b, c} := by
  -- The parts of the partition are `{a, b, c}` and all singletons `{x}` for `x ∈ Icc 1 n \ {a, b, c}`.
  have h_parts :
    ((triple a b c h h1 h2 hn).toNC).parts =
      {{a, b, c}} ∪ image (fun x ↦ {x}) (Icc 1 n \ {a, b, c}) := by
    ext x
    unfold toNC
    simp +decide [mem_image]
  ext x
  simp [blockMinimaFinset, toNC]
  grind

/-- The block minima finset for a nonnested pair is `Icc 1 n \ {b, d}`. -/
lemma NC3.toNC_nonnested_blockMinimaFinset (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    (nonnested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.blockMinimaFinset = Icc 1 n \ {b, d} := by
  ext x
  constructor
  · unfold blockMinimaFinset
    simp +decide [mem_image]
    unfold toNC
    simp +decide [min', *]
    rintro x (rfl | rfl | ⟨y, ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩, rfl⟩) <;>
      simp_all +decide [inf'_eq_csInf_image]
    · grind
    · grind
    · grind
  · intro hx
    by_cases hx' : x = a ∨ x = c
    · rcases hx' with (rfl | rfl) <;> simp_all +decide [blockMinimaFinset]
      · use {x, b}
        simp +decide [min']
        exact ⟨mem_insert_self _ _, by linarith⟩
      · use {x, d}
        simp +decide [min']
        exact ⟨mem_insert_of_mem (mem_insert_self _ _), by linarith⟩
    · unfold blockMinimaFinset
      by_cases hx'' : x = b ∨ x = d <;> simp_all +decide [mem_sdiff, mem_singleton]
      use {x}
      unfold toNC
      simp +decide [*, min']

/-- The block minima finset for a nested pair is `Icc 1 n \ {b, d}`. -/
lemma NC3.toNC_nested_blockMinimaFinset (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : d < b) (hn : b ≤ n) :
    (nested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.blockMinimaFinset = Icc 1 n \ {b, d} := by
  refine' Subset.antisymm _ _
  · intro x hx
    simp_all +decide
    unfold blockMinimaFinset at hx
    simp_all +decide [mem_image, mem_attach]
    rcases hx with ⟨B, hB, rfl⟩
    simp_all +decide [min']
      -- Since B is in the parts of the nested pair, it must be either {a, b}, {c, d}, or a singleton.
    have hB_cases :
      B = {a, b} ∨
        B = {c, d} ∨ ∃ x, B = {x} ∧ 1 ≤ x ∧ x ≤ n ∧ x ≠ a ∧ x ≠ c ∧ x ≠ b ∧ x ≠ d := by
      unfold toNC at hB
      simp_all +decide [mem_insert, mem_singleton]
      grind
    rcases hB_cases with (rfl | rfl | ⟨x, rfl, hx₁, hx₂, hx₃, hx₄, hx₅, hx₆⟩) <;>
      simp_all +decide [inf'_eq_csInf_image]
    · exact ⟨by linarith, by
          rw [min_eq_left (by linarith)]
          linarith⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, Or.inl <| by linarith⟩, by rw [min_eq_left] <;> linarith⟩
  · intro x hx
    simp_all +decide
    by_cases hx' : x = a ∨ x = c
    · rcases hx' with (rfl | rfl) <;> simp +decide [*, blockMinimaFinset]
      · use {x, b}
        unfold toNC
        simp +decide
        grind
      · use {x, d}
        unfold toNC
        simp +decide [*, min']
        grobner
    · unfold blockMinimaFinset
      simp_all +decide [mem_image, mem_attach]
      unfold toNC
      simp +decide [*]
      exact ⟨{x}, Or.inr <| Or.inr <| ⟨x, ⟨hx.1, by tauto⟩, rfl⟩, by simp +decide [min']⟩

/-! ### Left endpoints -/

lemma NC3.toNC_triple_leftEndpoints (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : b < c) (hn : c ≤ n) :
    (triple a b c h h1 h2 hn : NC3 n).toNC.leftEndpoints = [a, b] := by
  convert NC3.toNC_triple_blockMaximaFinset a b c h h1 h2 hn using 1
  constructor <;> intro h <;> simp_all +decide [leftEndpoints, blockMaximaFinset]
  · convert NC3.toNC_triple_blockMaximaFinset a b c ‹_› h1 h2 hn using 1
  · rw [show (Icc 1 n ∩ {a, b} : Finset ℕ) = {a, b} from ?_]
    · simp +decide [sort]
      rw [Multiset.ndinsert_of_notMem] <;> norm_num [h1.ne]
      rw [Multiset.sort_cons]
      aesop
      exact fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]
        linarith
    · grind

lemma NC3.toNC_nonnested_leftEndpoints (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    (nonnested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.leftEndpoints = [a, c] := by
  convert NC3.toNC_nonnested_blockMaximaFinset a b c d h h1 h2 h3 h4 hn using 1
  constructor <;> intro h <;> simp_all +decide [leftEndpoints, blockMaximaFinset]
  · convert NC3.toNC_nonnested_blockMaximaFinset a b c d ‹_› h1 h2 h3 h4 hn using 1
  · rw [show (Icc 1 n ∩ {a, c} : Finset ℕ) = {a, c} from ?_]
    · rw [sort_insert]
      · simp +decide [sort]
      · grind
      · grind
    · grind

lemma NC3.toNC_nested_leftEndpoints (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : d < b) (hn : b ≤ n) :
    (nested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.leftEndpoints = [a, c] := by
  have h_blockMaximaFinset :
    (nested_pair a b c d h h1 h2 h3 h4 hn).toNC.blockMaximaFinset = Icc 1 n \ {a, c} :=
    toNC_nested_blockMaximaFinset a b c d h h1 h2 h3 h4 hn
  unfold leftEndpoints
  rw [h_blockMaximaFinset, Finset.sdiff_sdiff_eq_self]
  · rw [sort_insert]
    aesop
    · grind
    · grind +qlia
  · exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)⟩

/-! ### Sorting helper -/

/-- The sorted list of `Icc 1 n \ S` equals the filtered range `[1, ..., n]` minus `S`.
-/
lemma sort_Icc_sdiff_filter (n : ℕ) (S : Finset ℕ) :
    (Icc 1 n \ S).sort (· ≤ ·) = (List.range' 1 n).filter (· ∉ S) := by
  have h_perm : List.Perm ((Icc 1 n \ S).sort (· ≤ ·)) ((List.range' 1 n).filter (fun x ↦ x ∉ S)) := by
    rw [List.perm_iff_count]
    intro a
    by_cases ha : a ∈ Icc 1 n <;> by_cases ha' : a ∈ S <;>
      simp_all +decide [List.count_eq_zero_of_not_mem]
    · exact ⟨a - 1, by omega, by omega⟩
    · exact fun x hx ↦ by
        contrapose! ha
        omega
  apply_rules [List.Perm.eq_of_pairwise]
  rotate_right
  use fun x y ↦ x ≤ y
  · exact fun a b ha hb hab hba ↦ le_antisymm hab hba
  · exact pairwise_sort _ _
  · refine' List.Pairwise.filter _ _
    norm_num [List.pairwise_iff_get]
    exact fun i j hij ↦ le_of_lt hij

/-! ### Filtered range splitting -/

/-- Splitting a range filtered by two excluded values.
-/
lemma range'_filter_ne_two (n p q : ℕ) (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ n) :
    (List.range' 1 n).filter (fun x ↦ x ≠ p ∧ x ≠ q) =
      List.range' 1 (p - 1) ++ List.range' (p + 1) (q - p - 1) ++ List.range' (q + 1) (n - q) := by
  induction' n with n ih
  · grind
  · cases hq <;> simp_all +decide [List.range'_concat]
    · rw [show List.range' 1 n = List.range' 1 (p - 1) ++ List.range' p (n - p + 1) from ?_]
      · simp +decide [List.range', Nat.sub_sub]
        rw [List.filter_eq_self.mpr, List.filter_eq_self.mpr] <;> simp +decide [add_comm]
        · lia
        · exact fun a ha₁ ha₂ ↦ ⟨by omega, by omega⟩
      · rw [← List.take_append_drop (p - 1) (List.range' 1 n)]
        grind
    · rw [Nat.succ_sub (by linarith), List.range'_concat]
      grind

/-! ### Helper lemmas for right endpoints computation -/

/-- `openerGapLoads` on a consecutive range `[s, s+1, ..., s+k-1]` with sentinel `s+k`
    produces all zeros. -/
lemma openerGapLoads_range' (s k : ℕ) :
    openerGapLoads (List.range' s k) (s + k) = List.replicate k 0 := by
  induction' k with k ih generalizing s
  · rfl
  · unfold openerGapLoads
    induction' k with k ih generalizing s <;> simp_all +decide [List.range']
    specialize ih (s + 1)
    simp_all +decide [List.replicate]
    convert ih using 2
    ring_nf
    unfold openerGapLoads
    simp +decide [add_comm]

/-- `openerGapLoads` on `range' s₁ k₁ ++ (x :: L)` with `k₁ ≥ 1` decomposes as:
    - `k₁ - 1` zeros for the internal gaps of the first range
    - one junction load `x - (s₁ + k₁ - 1) - 1`
    - the `openerGapLoads` of `x :: L` with the same sentinel -/
lemma openerGapLoads_range'_cons (s₁ k₁ x : ℕ) (L : List ℕ) (sentinel : ℕ) (hk : 1 ≤ k₁) :
    openerGapLoads (List.range' s₁ k₁ ++ (x :: L)) sentinel =
      List.replicate (k₁ - 1) 0 ++ [x - (s₁ + k₁ - 1) - 1] ++ openerGapLoads (x :: L) sentinel := by
  induction' k₁ with k₁ ih generalizing s₁ x L <;> simp_all +decide [List.range']
  rcases k₁ with (_ | k₁) <;> simp_all +decide [List.replicate]
  · unfold openerGapLoads
    aesop
  · unfold openerGapLoads at *
    simp_all +arith +decide [List.range']

/-- `repeatByLoads` distributes over concatenation when the first components match in length. -/
lemma repeatByLoads_append_eq (cs₁ cs₂ ns₁ ns₂ : List ℕ) (h : cs₁.length = ns₁.length) :
    repeatByLoads (cs₁ ++ cs₂) (ns₁ ++ ns₂) = repeatByLoads cs₁ ns₁ ++ repeatByLoads cs₂ ns₂ := by
  induction' cs₁ with c₁ cs₁ ih generalizing ns₁
  · cases ns₁ <;> trivial
  · cases ns₁ <;> simp +arith +decide [*] at h ⊢
    simp +arith +decide [*, repeatByLoads]

/-- `repeatByLoads` with all-zero loads produces the empty list. -/
lemma repeatByLoads_replicate_zero (cs : List ℕ) (k : ℕ) (h : cs.length = k) :
    repeatByLoads cs (List.replicate k 0) = [] := by
  induction cs generalizing k <;> induction k <;> simp_all +decide [List.replicate]
  unfold repeatByLoads
  aesop

/-- Filtering by `∉ {p, q}` is the same as filtering by `≠ p ∧ ≠ q`.
-/
lemma filter_nmem_pair_eq (L : List ℕ) (p q : ℕ) :
    L.filter (· ∉ ({p, q} : Finset ℕ)) = L.filter (fun x ↦ x ≠ p ∧ x ≠ q) := by grind

/-- The length of `range'` filtered by two removals.
-/
lemma range'_filter_ne_two_length (n p q : ℕ) (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ n) :
    ((List.range' 1 n).filter (fun x ↦ x ≠ p ∧ x ≠ q)).length = n - 2 := by
  convert congr_arg List.length (range'_filter_ne_two n p q hp hpq hq) using 1
  grind

/-- Sort of `Icc 1 n \ {p, q}` equals the explicit split range.
-/
lemma sort_Icc_sdiff_pair (n p q : ℕ) (hp : 1 ≤ p) (hpq : p < q) (hqn : q ≤ n) :
    (Icc 1 n \ {p, q}).sort (· ≤ ·) =
      List.range' 1 (p - 1) ++ List.range' (p + 1) (q - p - 1) ++ List.range' (q + 1) (n - q) := by
  convert sort_Icc_sdiff_filter n {p, q} using 1
    -- Apply the lemma `range'_filter_ne_two` to split the range into three parts.
  have := range'_filter_ne_two n p q hp hpq hqn
  aesop

/-- `openerGapLoads` on three consecutive ranges with gap 1 between them, when `k₂ ≥ 1`. -/
lemma openerGapLoads_three_ranges (s₁ k₁ k₂ k₃ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    openerGapLoads
        (List.range' s₁ k₁ ++ List.range' (s₁ + k₁ + 1) k₂ ++ List.range' (s₁ + k₁ + 1 + k₂ + 1) k₃)
        (s₁ + k₁ + 1 + k₂ + 1 + k₃) =
      List.replicate (k₁ - 1) 0 ++ [1] ++ List.replicate (k₂ - 1) 0 ++ [1] ++ List.replicate k₃ 0 := by
  convert openerGapLoads_range'_cons s₁ k₁ (s₁ + k₁ + 1)
      (List.range' (s₁ + k₁ + 2) (k₂ - 1) ++ List.range' (s₁ + k₁ + k₂ + 1 + 1) k₃)
      (s₁ + k₁ + k₂ + 1 + 1 + k₃) hk₁ using 1
  · cases k₂ <;> simp_all +arith +decide [List.range']
  · rcases k₂ with (_ | k₂) <;> simp_all +arith +decide [openerGapLoads]
    refine' ⟨_, _⟩
    · omega
    · refine' List.ext_get _ _ <;> simp +arith +decide
      intro n hn₁ hn₂
      rcases lt_or_ge n k₂ with hn₃ | hn₃ <;> simp_all +arith +decide [List.getElem_append]
      · grind +splitIndPred
      · grind

/-- `openerGapLoads` on two ranges with gap 2 (i.e., the middle range is empty). -/
lemma openerGapLoads_two_ranges_gap2 (s₁ k₁ k₃ : ℕ) (hk₁ : 1 ≤ k₁) :
    openerGapLoads (List.range' s₁ k₁ ++ List.range' (s₁ + k₁ + 2) k₃) (s₁ + k₁ + 2 + k₃) =
      List.replicate (k₁ - 1) 0 ++ [2] ++ List.replicate k₃ 0 := by
  induction' k₁ with k₁ ih generalizing s₁
  · contradiction
  · by_cases hk₁ : k₁ ≥ 1
    · unfold openerGapLoads at *
      simp_all +arith +decide [List.range']
      rcases k₁ with (_ | k₁) <;> simp_all +arith +decide [List.range']
      grind
    · interval_cases k₁
      simp_all +decide [openerGapLoads]
      induction k₃ <;> simp_all +arith +decide [List.range']
      refine' List.ext_get _ _ <;> simp +arith +decide
      grind

/-- `repeatByLoads` with exactly two `1` loads at positions `k₁` and `k₁ + 1 + k₂`
    picks out two elements from the list. -/
lemma repeatByLoads_two_ones (L : List ℕ) (k₁ k₂ k₃ : ℕ) (hL : L.length = k₁ + 1 + k₂ + 1 + k₃) :
    repeatByLoads L
        (List.replicate k₁ 0 ++ [1] ++ List.replicate k₂ 0 ++ [1] ++ List.replicate k₃ 0) =
      [L[k₁]'(by omega), L[k₁ + 1 + k₂]'(by omega)] := by
  induction' k₁ with k₁ ih generalizing L k₂ k₃ <;> simp_all +decide [List.replicate]
  · induction' k₂ with k₂ ih generalizing L k₃ <;> simp_all +arith +decide [List.replicate]
    · rcases L with (_ | ⟨a, _ | ⟨b, L⟩⟩) <;> simp_all +arith +decide
      · grind +splitIndPred
      · grind
      · induction' k₃ with k₃ ih generalizing a b L <;> simp_all +arith +decide [List.replicate]
        · rfl
        · cases L <;> aesop
    · nontriviality
      rcases L with (_ | ⟨x, _ | ⟨y, L⟩⟩) <;> simp_all +arith +decide
      · grind
      · grind
      · simp_all +arith +decide [repeatByLoads]
        grind +suggestions
  · cases L <;> simp_all +arith +decide [repeatByLoads]
    · grind
    · grind

/-- `repeatByLoads` with a single `2` load at position `k₁` picks out the same
    element twice. -/
lemma repeatByLoads_one_two (L : List ℕ) (k₁ k₃ : ℕ) (hL : L.length = k₁ + 1 + k₃) :
    repeatByLoads L (List.replicate k₁ 0 ++ [2] ++ List.replicate k₃ 0) =
      [L[k₁]'(by omega), L[k₁]'(by omega)] := by
  induction' k₁ with k₁ ih generalizing L
  · rcases L with (_ | ⟨x, _ | ⟨y, L⟩⟩) <;> simp_all +arith +decide
    · grind
    · cases k₃ <;> trivial
    · induction' k₃ with k₃ ih generalizing x y L <;> simp_all +arith +decide [List.replicate]
      cases L <;> simp_all +arith +decide [repeatByLoads]
  · rcases L with (_ | ⟨x, L⟩) <;> simp_all +arith +decide
    · grind +splitImp
    · specialize ih (L) (by grind)
      convert ih using 1

/-- Element at position `k₁` in a triple-concatenated range list
    when `k₁ ≤ first-range length - 1` falls in the first range,
    when `k₁ = first-range length` falls at the start of the second range, etc.
-/
lemma range'_three_getElem (s₁ k₁ s₂ k₂ s₃ k₃ : ℕ) (i : ℕ) (hi : i < k₁ + k₂ + k₃) :
    (List.range' s₁ k₁ ++ List.range' s₂ k₂ ++
          List.range' s₃ k₃)[i]'(by
          simp
          omega) =
      if i < k₁ then s₁ + i else if i < k₁ + k₂ then s₂ + (i - k₁) else s₃ + (i - k₁ - k₂) :=
  by grind

/-! ### Right endpoints -/

set_option maxHeartbeats 1600000 in
lemma NC3.toNC_triple_rightEndpoints (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : b < c)
    (hn : c ≤ n) : (triple a b c h h1 h2 hn : NC3 n).toNC.rightEndpoints = [b + 1, c] := by
  revert a b c
  intro a b c h h1 h2 hn
  simp [rightEndpoints, orderedBlockMinima, orderedBlockMaxima]
  rw [NC3.toNC_triple_blockMinimaFinset, NC3.toNC_triple_blockMaximaFinset]
  rw [sort_Icc_sdiff_pair, sort_Icc_sdiff_pair] <;> try omega
  by_cases hc : c ≥ b + 2
  · have h_openerGapLoads :
      openerGapLoads
          (List.range' 1 (b - 1) ++ List.range' (b + 1) (c - b - 1) ++ List.range' (c + 1) (n - c))
          (n + 1) =
        List.replicate (b - 2) 0 ++ [1] ++ List.replicate (c - b - 2) 0 ++ [1] ++
          List.replicate (n - c) 0 := by
      convert openerGapLoads_three_ranges 1 (b - 1) (c - b - 1) (n - c) _ _ using 1
      · grind
      · omega
      · omega
    rw [h_openerGapLoads, repeatByLoads_two_ones]
    all_goals norm_num [List.getElem_append, List.getElem_range']
    · split_ifs <;> omega
    · omega
  · norm_num [show c = b + 1 by linarith] at *
    convert repeatByLoads_one_two _ _ _ _ using 2
    convert
      openerGapLoads_two_ranges_gap2 1 (b - 1) (n - (b + 1)) (Nat.sub_pos_of_lt (by linarith)) using 1
    grind +locals
    all_goals norm_num [List.getElem_append, List.getElem_range']
    · grind
    · grind
    · omega

set_option maxHeartbeats 1600000 in
lemma NC3.toNC_nonnested_rightEndpoints (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    (nonnested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.rightEndpoints = [b, d] := by
  unfold rightEndpoints orderedBlockMinima orderedBlockMaxima
  simp_all +decide [toNC_nonnested_blockMinimaFinset, toNC_nonnested_blockMaximaFinset]
  rw [sort_Icc_sdiff_pair, sort_Icc_sdiff_pair] <;> try linarith
  convert repeatByLoads_two_ones _ _ _ _ _ using 2
  convert openerGapLoads_three_ranges 1 (b - 1) (d - b - 1) (n - d) _ _ using 1
  grind +qlia
  any_goals omega
  all_goals norm_num [List.getElem_append, List.getElem_range']
  · grind
  · grind +revert
  · omega

set_option maxHeartbeats 1600000 in
lemma NC3.toNC_nested_rightEndpoints (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : d < b) (hn : b ≤ n) :
    (nested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.rightEndpoints = [d + 1, b] := by
  have h_block_minima :
    (nested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.orderedBlockMinima =
      (Icc 1 n \ {b, d}).sort (· ≤ ·) := by
    -- By definition of orderedBlockMinima, we have that it is equal to the sorted list of the blockMinimaFinset.
    simp [orderedBlockMinima, NC3.toNC_nested_blockMinimaFinset]
  have h_block_maxima :
    (nested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.orderedBlockMaxima =
      (Icc 1 n \ {a, c}).sort (· ≤ ·) := by
    convert NC3.toNC_nested_blockMaximaFinset a b c d h h1 h2 h3 h4 hn using 1
    constructor <;> intro <;> simp_all +decide [orderedBlockMaxima]
    convert NC3.toNC_nested_blockMaximaFinset a b c d h h1 h2 h3 h4 hn using 1
      -- Let's simplify the expressions for the sorted lists.
  have h_sorted_minima :
    (Icc 1 n \ {b, d}).sort (· ≤ ·) =
      List.range' 1 (d - 1) ++ List.range' (d + 1) (b - d - 1) ++ List.range' (b + 1) (n - b) := by
    convert sort_Icc_sdiff_pair n d b (by linarith) h4 hn using 1
    rw [pair_comm]
  have h_sorted_maxima :
    (Icc 1 n \ {a, c}).sort (· ≤ ·) =
      List.range' 1 (a - 1) ++ List.range' (a + 1) (c - a - 1) ++ List.range' (c + 1) (n - c) :=
    by convert sort_Icc_sdiff_pair n a c h h3 (by linarith) using 1
  by_cases h_case : b ≥ d + 2
  · have h_openerGapLoads :
      openerGapLoads
          (List.range' 1 (d - 1) ++ List.range' (d + 1) (b - d - 1) ++ List.range' (b + 1) (n - b))
          (n + 1) =
        List.replicate (d - 2) 0 ++ [1] ++ List.replicate (b - d - 2) 0 ++ [1] ++
          List.replicate (n - b) 0 := by
      convert openerGapLoads_three_ranges 1 (d - 1) (b - d - 1) (n - b) _ _ using 1 <;>
        norm_num [Nat.sub_sub]
      · rw [show 1 + (d - 1) + 1 = d + 1 by omega]
        rw [show d + 1 + (b - (d + 1)) = b by omega]
        rw [show b + 1 + (n - b) = n + 1 by omega]
      · omega
      · omega
    have h_repeatByLoads :
      repeatByLoads
          (List.range' 1 (a - 1) ++ List.range' (a + 1) (c - a - 1) ++ List.range' (c + 1) (n - c))
          (List.replicate (d - 2) 0 ++ [1] ++ List.replicate (b - d - 2) 0 ++ [1] ++
            List.replicate (n - b) 0) =
        [d + 1, b] := by
      convert repeatByLoads_two_ones _ _ _ _ _ using 2
      all_goals norm_num [List.getElem_append, List.getElem_range']
      · split_ifs <;> omega
      · split_ifs <;> omega
      · omega
    unfold rightEndpoints
    aesop
  · unfold rightEndpoints
    simp_all +decide [show b = d + 1 by linarith]
    rw [show
        openerGapLoads (List.range' 1 (d - 1) ++ List.range' (d + 1 + 1) (n - (d + 1))) (n + 1) =
          List.replicate (d - 2) 0 ++ [2] ++ List.replicate (n - (d + 1)) 0
        from ?_]
    · convert repeatByLoads_one_two _ _ _ _ using 1
      all_goals norm_num [List.getElem_append, List.getElem_range']
      · split_ifs <;> omega
      · omega
    · convert openerGapLoads_two_ranges_gap2 1 (d - 1) (n - (d + 1))
          (Nat.sub_pos_of_lt (by linarith)) using 1
      rw [show 1 + (d - 1) + 2 = d + 1 + 1 by omega]
      rw [show d + 1 + 1 + (n - (d + 1)) = n + 1 by omega]

/-! ### mingarcIntervals -/

lemma NC3.toNC_triple_mingarcIntervals (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : b < c)
    (hn : c ≤ n) : (triple a b c h h1 h2 hn : NC3 n).toNC.mingarcIntervals = [(a, b + 1), (b, c)] := by
  simp [mingarcIntervals_eq, toNC_triple_leftEndpoints a b c h h1 h2 hn,
    toNC_triple_rightEndpoints a b c h h1 h2 hn]

lemma NC3.toNC_nonnested_mingarcIntervals (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    (nonnested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.mingarcIntervals = [(a, b), (c, d)] := by
  simp [mingarcIntervals_eq, toNC_nonnested_leftEndpoints a b c d h h1 h2 h3 h4 hn,
    toNC_nonnested_rightEndpoints a b c d h h1 h2 h3 h4 hn]

lemma NC3.toNC_nested_mingarcIntervals (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : d < b) (hn : b ≤ n) :
    (nested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.mingarcIntervals = [(a, d + 1), (c, b)] := by
  simp [mingarcIntervals_eq, toNC_nested_leftEndpoints a b c d h h1 h2 h3 h4 hn,
    toNC_nested_rightEndpoints a b c d h h1 h2 h3 h4 hn]

/-! ### mingarc final -/

/-- `mingarc` on a triple partition equals `n - b - 1`. -/
theorem NC3.toNC_mingarc_triple (a b c : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : b < c) (hn : c ≤ n) :
    (triple a b c h h1 h2 hn : NC3 n).toNC.mingarc = n - b - 1 := by
  rw [mingarc_eq, toNC_triple_mingarcIntervals a b c h h1 h2 hn,
    greedyChain_pair_overlap (by omega)]
  simp
  omega

/-- `mingarc` on a nonnested pair partition equals `2 * n - b - d`. -/
theorem NC3.toNC_mingarc_nonnested (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : b < c) (hn : d ≤ n) :
    (nonnested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.mingarc = 2 * n - b - d := by
  rw [mingarc_eq, toNC_nonnested_mingarcIntervals a b c d h h1 h2 h3 h4 hn,
    greedyChain_pair_nonoverlap (by omega)]
  simp
  omega

/-- `mingarc` on a nested pair partition equals `n - d - 1`. -/
theorem NC3.toNC_mingarc_nested (a b c d : ℕ) (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : d < b) (hn : b ≤ n) :
    (nested_pair a b c d h h1 h2 h3 h4 hn : NC3 n).toNC.mingarc = n - d - 1 := by
  rw [mingarc_eq, toNC_nested_mingarcIntervals a b c d h h1 h2 h3 h4 hn,
    greedyChain_pair_overlap (by omega)]
  simp
  omega

/-- The `mingarc` statistic on `NC n 3` equals the `skewFlip` statistic on `NC3 n`. -/
theorem NC3.toNC_mingarc (P : NC3 n) : P.toNC.mingarc = P.skewFlip := by
  rcases P with ⟨a, b, c, h, h1, h2, hn⟩ | ⟨a, b, c, d, h, h1, h2, h3, h4, hn⟩ |
    ⟨a, b, c, d, h, h1, h2, h3, h4, hn⟩
  · exact toNC_mingarc_triple a b c h h1 h2 hn
  · exact toNC_mingarc_nonnested a b c d h h1 h2 h3 h4 hn
  · exact toNC_mingarc_nested a b c d h h1 h2 h3 h4 hn

/-- The transported statement: `skewFlip` on `NC3 n` equals `mingarc` on `NC n 3`. -/
theorem NC.toNC3_skewFlip (hn : 3 ≤ n) (P : NC n 3) : (P.toNC3 hn).skewFlip = P.mingarc := by
  rw [← NC3.toNC_mingarc, toNC3_toNC]

end Mingarc
