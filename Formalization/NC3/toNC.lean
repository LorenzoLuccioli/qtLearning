import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.ZMod.Defs
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Tactic.Cases
import Formalization.NC3.basic
import Formalization.Noncrossing.basic

/-!
# Bijection between `NC n 3` and `NC3 n`

This module implements the bijection between noncrossing partitions of type `NC n 3`
and the specialized model `NC3 n`.
-/

set_option maxHeartbeats 0

variable {n : ℕ}

/-- Define the map from `NC3` to `NC`. -/
def NC3.toNC (P : NC3 n) : NC n 3 :=
  match P with
  | triple a b c .. =>
    let s : Finset ℕ := {a, b, c}
    let singletons : Finset (Finset ℕ) := (Finset.Icc 1 n).filter (· ∉ s) |>.image (fun x ↦ {x})
    let parts := insert s singletons
    {
      FP :=
        { parts := parts,
          supIndep := by
            rw [Finset.supIndep_iff_disjoint_erase]
            aesop,
          sup_parts := by
            ext x
            simp [parts, singletons]
            grind,
          bot_notMem := by
            simp [parts, singletons]
            exact Ne.symm (Finset.Nonempty.ne_empty ⟨a, by aesop⟩) },
      isNoncrossing := by
        simp [IsNoncrossing]
        grind,
      blocks_card := by
        simp +zetaDelta at *
        have h_card_image :
          (((Finset.Icc 1 n).filter (fun x ↦ ¬x = a ∧ ¬x = b ∧ ¬x = c)).image
                (fun x ↦ {x} : ℕ → Finset ℕ)).card =
            ((Finset.Icc 1 n).filter (fun x ↦ ¬x = a ∧ ¬x = b ∧ ¬x = c)).card :=
          Finset.card_image_of_injective _ fun x y hxy ↦ by simpa using hxy
        rw [Finset.card_insert_of_notMem] <;> simp_all [Finset.filter_ne', Finset.filter_and]
        · rw [Finset.card_erase_of_mem] <;> simp_all +decide [Finset.inter_erase]
          · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem] <;> norm_num <;> omega
          · exact ⟨by linarith, by linarith, by linarith⟩
        · simp +contextual [Finset.Subset.antisymm_iff, Finset.subset_iff] }
  | nonnested_pair a b c d .. =>
    let s1 : Finset ℕ := {a, b}
    let s2 : Finset ℕ := {c, d}
    let singletons : Finset (Finset ℕ) :=
      (Finset.Icc 1 n).filter (· ∉ s1 ∪ s2) |>.image (fun x ↦ {x})
    let parts := insert s1 (insert s2 singletons)
    {
      FP :=
        { parts := parts,
          supIndep := by
            rw [Finset.supIndep_iff_disjoint_erase]
            simp +zetaDelta at *
            refine' ⟨_, _, _⟩
            · grind
            · grind
            · aesop,
          sup_parts := by
            ext x
            simp [parts, singletons]
            grind,
          bot_notMem := by
            simp [parts, singletons]
            exact ⟨Ne.symm <| Finset.Nonempty.ne_empty ⟨a, Finset.mem_insert_self _ _⟩,
                Ne.symm <| Finset.Nonempty.ne_empty ⟨c, Finset.mem_insert_self _ _⟩⟩ },
      isNoncrossing := by
        simp +zetaDelta at *
        intro B₁ hB₁ B₂ hB₂ hne a ha b hb c hc d hd hab hbc hcd
        simp_all [Finset.mem_insert, Finset.mem_image]
        grind,
      blocks_card := by
        have h_parts_card : parts.card = 2 + (n - 4) := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] <;> norm_num
          · rw [Finset.card_image_of_injective _ fun x y hxy ↦ by simpa using hxy,
                show
                  (Finset.filter (fun x ↦ x ∉ s1 ∪ s2) (Finset.Icc 1 n)) =
                    Finset.Icc 1 n \ ({a, b, c, d} : Finset ℕ)
                  from ?_,
                Finset.card_sdiff] <;> norm_num
            · rw [show ({a, b, c, d} ∩ Finset.Icc 1 n) = {a, b, c, d} from ?_,
                  Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem] <;> norm_num
              · ring
              · grind
              · grind
              · grind
              · refine Finset.insert_subset_iff.mpr
                      ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
                        Finset.insert_subset_iff.mpr
                          ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
                            Finset.insert_subset_iff.mpr
                              ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
                                Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩)⟩⟩⟩ <;>
                  grind
            · ext
              simp_all only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_filter,
                Finset.mem_Icc, Finset.mem_sdiff, and_congr_right_iff, and_imp, s1, s2]
              intro a_2 a_3
              apply Iff.intro
              · intro a_4
                simp_all only [not_false_eq_true, and_self]
              · intro a_4
                simp_all only [not_false_eq_true, and_self]
          · grind
          · grind
        grind }
  | nested_pair a b c d .. =>
    let s1 : Finset ℕ := {a, b}
    let s2 : Finset ℕ := {c, d}
    let singletons : Finset (Finset ℕ) :=
      (Finset.Icc 1 n).filter (· ∉ s1 ∪ s2) |>.image (fun x ↦ {x})
    let parts := insert s1 (insert s2 singletons)
    {
      FP :=
        { parts := parts,
          supIndep := by
            simp +zetaDelta at *
            rw [Finset.supIndep_iff_disjoint_erase]
            intro i hi
            simp_all +decide [Finset.disjoint_left]
            grind +ring,
          sup_parts := by
            apply Finset.ext
            intro x
            simp [parts, s1, s2, singletons]
            grind,
          bot_notMem := by
            simp +zetaDelta at *
            exact ⟨Ne.symm <| Finset.ne_empty_of_mem <| Finset.mem_insert_self _ _,
                Ne.symm <| Finset.ne_empty_of_mem <| Finset.mem_insert_self _ _⟩ },
      isNoncrossing := by
        -- Since the intervals [a, b] and [c, d] are nested, their union is noncrossing.
        simp [IsNoncrossing, parts]
        grind,
      blocks_card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
        · rw [Finset.card_image_of_injective] <;> norm_num [Function.Injective]
          have h_card : (Finset.Icc 1 n \ ({a, b, c, d} : Finset ℕ)).card = n - 4 := by
            rw [Finset.card_sdiff]
            norm_num [Finset.subset_iff]
            rw [show {a, b, c, d} ∩ Finset.Icc 1 n = {a, b, c, d} from ?_]
            · grind
            · ext x
              simp [Finset.mem_inter, Finset.mem_Icc]
              rintro (rfl | rfl | rfl | rfl) <;> constructor <;> grind
          rw [show {x ∈ Finset.Icc 1 n | x ∉ s1 ∧ x ∉ s2} = Finset.Icc 1 n \ {a, b, c, d} by
              ext
              aesop,
            h_card]
          omega
        · grind
        · grind }

/-- Helper lemma: if a block `B` has size `3` and is a subset of `{1, ..., n}`,
then its sorted elements `[a, b, c]` satisfy `1 ≤ a < b < c ≤ n`.
-/
lemma NC.sorted_block_triple_cond {n : ℕ} {B : Finset ℕ} (hB_subset : B ⊆ Finset.Icc 1 n) :
    let l := B.sort (· ≤ ·)
    ∀ a b c, l = [a, b, c] → 1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ n := by
  intros l a b c hl
  have h_card : B.card = 3 := by
    replace hl := congr_arg List.length hl
    aesop
  have h_sorted : a ∈ B ∧ b ∈ B ∧ c ∈ B := by
    replace hl := congr_arg List.toFinset hl
    rw [Finset.ext_iff] at hl
    aesop
  have h_distinct : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    have h_distinct : List.Nodup l := by exact Finset.sort_nodup _ _
    aesop
  have h_order : a ≤ b ∧ b ≤ c := by
    have h_sorted : List.Pairwise (· ≤ ·) l := by exact Finset.pairwise_sort _ _
    grind
  have h_bounds : 1 ≤ a ∧ c ≤ n := by
    exact ⟨Finset.mem_Icc.mp (hB_subset h_sorted.1) |>.1,
        Finset.mem_Icc.mp (hB_subset h_sorted.2.2) |>.2⟩
  exact ⟨h_bounds.1, lt_of_le_of_ne h_order.1 h_distinct.1, lt_of_le_of_ne h_order.2 h_distinct.2.1,
      h_bounds.2⟩

/-- Helper lemma: if a block `B` has size `2` and is a subset of `{1, ..., n}`, then its sorted
elements `[a, b]` satisfy `1 ≤ a < b ≤ n`.
-/
lemma NC.sorted_block_pair_cond {n : ℕ} {B : Finset ℕ} (hB_subset : B ⊆ Finset.Icc 1 n) :
    let l := B.sort (· ≤ ·)
    ∀ a b, l = [a, b] → 1 ≤ a ∧ a < b ∧ b ≤ n := by
  intro l a b h
  have := hB_subset
  simp_all +decide [Finset.subset_iff]
  have h_sorted : a ≤ b := by
    have h_sorted : List.Pairwise (· ≤ ·) l := by exact Finset.pairwise_sort _ _
    aesop
  cases eq_or_lt_of_le h_sorted <;> simp_all +decide
  · replace h := congr_arg List.Nodup h
    simp_all +decide [List.nodup_cons]
    exact h (Finset.sort_nodup _ _)
  · replace h := congr_arg List.toFinset h
    rw [Finset.ext_iff] at h
    have := h a
    have := h b
    aesop

/-- Helper definition for the triple case of the bijection. -/
def NC.toNC3_triple (B : Finset ℕ) (hB_subset : B ⊆ Finset.Icc 1 n) (hB_card : B.card = 3) :
    NC3 n :=
  let sorted_B := B.sort (· ≤ ·)
  match h_sorted : sorted_B with
  | [a, b, c] =>
    .triple a b c (by exact (NC.sorted_block_triple_cond hB_subset a b c h_sorted).1)
      (by exact (NC.sorted_block_triple_cond hB_subset a b c h_sorted).2.1)
      (by exact (NC.sorted_block_triple_cond hB_subset a b c h_sorted).2.2.1)
      (by exact (NC.sorted_block_triple_cond hB_subset a b c h_sorted).2.2.2)
  | _ =>
    have hn3 : 3 ≤ n := by
      have := Finset.card_le_card hB_subset
      simp at this
      omega
    .triple 1 2 3 (by omega) (by omega) (by omega) (by omega)

private lemma NC.sort_eq_pair_imp_eq_pair' {B : Finset ℕ} {u v : ℕ} (h : B.sort (· ≤ ·) = [u, v]) :
    B = {u, v} := by
  replace h := congr_arg List.toFinset h
  rw [Finset.ext_iff] at h
  aesop

/-- Helper definition for the pair case of the bijection. -/
def NC.toNC3_pair (B1 B2 : Finset ℕ) (hB1_subset : B1 ⊆ Finset.Icc 1 n)
    (hB2_subset : B2 ⊆ Finset.Icc 1 n) (hB1_card : B1.card = 2) (hB2_card : B2.card = 2)
    (h_disjoint : Disjoint B1 B2)
    (h_noncrossing : ∀ a ∈ B1, ∀ b ∈ B2, ∀ c ∈ B1, ∀ d ∈ B2, a < b → b < c → c < d → False)
    (h_order :
      B1.max' (by
            rw [← Finset.card_pos, hB1_card]
            norm_num) <
        B2.max' (by
            rw [← Finset.card_pos, hB2_card]
            norm_num)) :
    NC3 n :=
  let s1 := B1.sort (· ≤ ·)
  let s2 := B2.sort (· ≤ ·)
  match h_s1 : s1, h_s2 : s2 with
  | [u, v], [x, y] =>
    have hcond1 := NC.sorted_block_pair_cond hB1_subset u v h_s1
    have hcond2 := NC.sorted_block_pair_cond hB2_subset x y h_s2
    if h_nested : v < x then
      .nonnested_pair u v x y hcond1.1 hcond1.2.1 hcond2.2.1 (by
          have hB1_eq := NC.sort_eq_pair_imp_eq_pair' h_s1
          have hB2_eq := NC.sort_eq_pair_imp_eq_pair' h_s2
          subst hB1_eq
          subst hB2_eq
          simp at h_order
          omega)
        h_nested hcond2.2.2
    else
      have hB1_eq := NC.sort_eq_pair_imp_eq_pair' h_s1
      have hB2_eq := NC.sort_eq_pair_imp_eq_pair' h_s2
      have hvy : v < y := by
        subst hB1_eq
        subst hB2_eq
        simp at h_order
        omega
      have hxu : x < u := by
        subst hB1_eq
        subst hB2_eq
        have hdisj : Disjoint ({u, v} : Finset ℕ) {x, y} := h_disjoint
        simp [Finset.disjoint_left] at hdisj
        have hxv : x ≤ v := by omega
        by_contra h_neg
        push_neg at h_neg
        have hux' : u < x := by omega
        have hxv' : x < v := by omega
        exact h_noncrossing u (by simp) x (by simp) v (by simp) y (by simp) hux' hxv' hvy
      .nested_pair x y u v hcond2.1 hcond2.2.1 hcond1.2.1 hxu hvy (by
          subst hB2_eq
          exact hcond2.2.2)
  | _, _ =>
    have hn3 : 4 ≤ n := by
      have h1 := Finset.card_le_card hB1_subset
      have h2 := Finset.card_le_card hB2_subset
      have h3 := Finset.card_union_le B1 B2
      have h4 : (B1 ∪ B2).card = 4 := by
        rw [Finset.card_union_of_disjoint h_disjoint, hB1_card, hB2_card]
      have h5 : B1 ∪ B2 ⊆ Finset.Icc 1 n := Finset.union_subset hB1_subset hB2_subset
      have := Finset.card_le_card h5
      simp at this
      omega
    .triple 1 2 3 (by omega) (by omega) (by omega) (by omega)

/-- For any partition `P` in `NC n 3` with `n ≥ 3`, the sum of `(size - 1)` over all
non-singleton blocks is `2`. -/
lemma NC.sum_card_sub_one_eq_two {n : ℕ} (h_n : 3 ≤ n) (P : NC n 3) :
    ∑ B ∈ P.parts.filter (fun B ↦ B.card > 1), (B.card - 1) = 2 := by
  have h_sum : ∑ B ∈ P.parts, (B.card - 1) = 2 := by
    have h_card : ∑ B ∈ P.parts, B.card = n := by
      have := P.FP.sup_parts
      rw [← Finset.card_biUnion]
      · convert congr_arg Finset.card this using 1
        · convert rfl
          ext
          simp_all only [Finset.mem_sup, Finset.mem_biUnion]
        · norm_num
      · exact fun x hx y hy hxy ↦ P.FP.disjoint hx hy hxy
    have h_card_sum : ∑ B ∈ P.parts, B.card = ∑ B ∈ P.parts, 1 + ∑ B ∈ P.parts, (B.card - 1) := by
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun x hx ↦
          add_tsub_cancel_of_le <|
            Nat.one_le_iff_ne_zero.mpr <| by
              intro t
              have := P.blocks_card
              aesop]
    have h_card_parts : P.parts.card = n - 2 := by
      have := P.blocks_card
      omega
    norm_num at *
    omega
  rw [← h_sum, Finset.sum_filter_of_ne]
  exact fun x hx hx' ↦ Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨by aesop_cat, by aesop_cat⟩

/-- If there is exactly one non-singleton block, its size is `3`. -/
lemma NC.card_eq_three_of_length_one {n : ℕ} (h_n : 3 ≤ n) (P : NC n 3)
    (non_singletons : List (Finset ℕ))
    (h_ns_def : non_singletons = P.sorted_blocks.filter (fun B ↦ B.card > 1))
    (h_len : non_singletons.length = 1) (B : Finset ℕ) (hB : B ∈ non_singletons) : B.card = 3 := by
  -- Apply the lemma that states the sum of (size - 1) over all non-singleton blocks is 2.
  have h_sum : ∑ B ∈ P.parts.filter (fun B ↦ B.card > 1), (B.card - 1) = 2 :=
    sum_card_sub_one_eq_two h_n P
  have h_unique : (P.parts.filter (fun B ↦ B.card > 1)).card = 1 := by
    convert h_len using 1
    rw [h_ns_def, ← Multiset.coe_card]
    rw [← Multiset.toFinset_card_of_nodup] <;> norm_num [Finset.nodup_toList]
    · unfold NC.sorted_blocks
      subst h_ns_def
      simp_all only [gt_iff_lt, List.mem_filter, decide_eq_true_eq, Finset.sort_toFinset]
    · grind
  rw [Finset.card_eq_one] at h_unique
  have h_unique : B ∈ P.parts.filter (fun B ↦ B.card > 1) := by
    unfold NC.sorted_blocks at *
    subst h_ns_def
    simp_all only [gt_iff_lt, List.mem_filter, Finset.mem_sort, decide_eq_true_eq,
      Finset.mem_filter, and_self]
  obtain ⟨a, ha⟩ := ‹∃ a, {B ∈ P.parts | 1 < B.card} = {a}›
  rw [Finset.eq_singleton_iff_unique_mem] at ha
  rename_i h_unique_1
  subst h_ns_def
  simp_all only [gt_iff_lt, Finset.sum_const, smul_eq_mul, Finset.mem_filter, and_imp,
    List.mem_filter, decide_true, and_true]
  obtain ⟨w, h⟩ := h_unique_1
  obtain ⟨left, right⟩ := h_unique
  obtain ⟨left_1, right_1⟩ := ha
  obtain ⟨left_1, right_2⟩ := left_1
  simp_all only [Finset.card_singleton, one_mul, Nat.pred_eq_succ_iff, Nat.reduceAdd,
    Nat.one_lt_ofNat]

/-- If there are exactly two non-singleton blocks, their size is `2`. -/
lemma NC.card_eq_two_of_length_two {n : ℕ} (h_n : 3 ≤ n) (P : NC n 3)
    (non_singletons : List (Finset ℕ))
    (h_ns_def : non_singletons = P.sorted_blocks.filter (fun B ↦ B.card > 1))
    (h_len : non_singletons.length = 2) (B : Finset ℕ) (hB : B ∈ non_singletons) : B.card = 2 := by
  -- Since there are exactly two non-singleton blocks, each must have size 2.
  have h_two_blocks : ∀ B ∈ non_singletons, B.card = 2 := by
    intros B hB
    have h_sum : ∑ B ∈ non_singletons.toFinset, (B.card - 1) = 2 := by
      have h_sum :
        ∑ B ∈ non_singletons.toFinset, (B.card - 1) =
          ∑ B ∈ P.parts.filter (fun B ↦ B.card > 1), (B.card - 1) := by
        unfold NC.sorted_blocks at *
        subst h_ns_def
        simp_all only [gt_iff_lt, List.mem_filter, Finset.mem_sort, decide_eq_true_eq,
          List.toFinset_filter, Finset.sort_toFinset]
      exact h_sum.trans (NC.sum_card_sub_one_eq_two h_n P)
    have h_two_blocks : ∀ B ∈ non_singletons.toFinset, B.card > 1 := by
      intro B_2 a
      subst h_ns_def
      simp_all only [gt_iff_lt, List.mem_filter, decide_eq_true_eq, List.toFinset_filter,
        Finset.mem_filter, List.mem_toFinset]
    have h_two_blocks : non_singletons.toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup]
      · exact h_len
      · have h_nodup : List.Nodup P.sorted_blocks := by exact Finset.sort_nodup _ _
        exact h_ns_def ▸ List.Nodup.filter _ h_nodup
    have h_two_blocks : ∀ B ∈ non_singletons.toFinset, B.card - 1 = 1 := by
      intros B hB
      have h_card_B : ∑ B ∈ non_singletons.toFinset.erase B, (B.card - 1) ≥ 1 := by
        have h_card_B : ∃ C ∈ non_singletons.toFinset.erase B, C.card > 1 :=
          Exists.elim (Finset.exists_mem_ne (by linarith) B) fun C hC ↦ ⟨C, by aesop⟩
        exact le_trans (Nat.sub_pos_of_lt h_card_B.choose_spec.2)
            (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (x.card - 1)) h_card_B.choose_spec.1)
      rw [← Finset.sum_erase_add _ _ hB] at h_sum
      linarith [Nat.sub_pos_of_lt (‹∀ B ∈ non_singletons.toFinset, B.card > 1› B hB)]
    have : 1 ≤ B.card := by
      linarith [‹∀ B ∈ non_singletons.toFinset, B.card > 1› B (List.mem_toFinset.mpr hB)]
    exact Nat.sub_eq_iff_eq_add this |>.1 (h_two_blocks B (List.mem_toFinset.mpr hB))
  exact h_two_blocks B hB

/-- Helper lemmas: blocks are subsets of `Icc 1 n`, and membership in `sorted_blocks`
implies membership in `parts`. -/
lemma NC.block_subset_Icc {n k : ℕ} (P : NC n k) (B : Finset ℕ) (hB : B ∈ P.parts) :
    B ⊆ Finset.Icc 1 n :=
  P.FP.subset hB

lemma NC.mem_parts_of_mem_sorted_blocks {n k : ℕ} (P : NC n k) (B : Finset ℕ)
    (hB : B ∈ P.sorted_blocks) : B ∈ P.parts := by
  unfold NC.sorted_blocks at hB
  simp_all only [Finset.mem_sort]

/-- If two disjoint non-empty blocks are ordered by `blockRel`, then their maximums
are strictly ordered. -/
lemma NC.blockRel_imp_max_lt {B1 B2 : Finset ℕ} (h_disjoint : Disjoint B1 B2) (h1 : B1.Nonempty)
    (h2 : B2.Nonempty) (h_rel : blockRel B1 B2) : B1.max' h1 < B2.max' h2 := by
  contrapose! h_rel
  unfold blockRel
  simp_all +decide [block_key]
  simp_all +decide [block_max]
  exact Prod.Lex.left _ _
      (lt_of_le_of_ne (h_rel _ (Finset.max'_mem _ h2)) fun h ↦
        Finset.disjoint_left.mp h_disjoint (Finset.max'_mem _ h1) (h ▸ Finset.max'_mem _ h2))

/-- The map from NC to NC3, assuming n ≥ 3.
-/
def NC.toNC3 (h_n : 3 ≤ n) (P : NC n 3) : NC3 n :=
  let non_singletons := P.sorted_blocks.filter (fun B ↦ B.card > 1)
  if h1 : non_singletons.length = 1 then
    let B :=
      non_singletons.head (by
          rw [← List.length_pos_iff_ne_nil, h1]
          norm_num)
    NC.toNC3_triple B (by
        apply P.block_subset_Icc
        apply NC.mem_parts_of_mem_sorted_blocks
        grind) (by
        apply NC.card_eq_three_of_length_one h_n P non_singletons rfl h1 B
        exact List.head_mem _)
  else
    if h2 : non_singletons.length = 2 then
      let B1 :=
        non_singletons.get
          ⟨0, by
            rw [h2]
            norm_num⟩
      let B2 :=
        non_singletons.get
          ⟨1, by
            rw [h2]
            norm_num⟩
      NC.toNC3_pair B1 B2 (by
          have hB1_subset : B1 ∈ P.parts := by
            apply NC.mem_parts_of_mem_sorted_blocks
            exact List.mem_of_mem_filter (List.get_mem _ _)
          exact block_subset_Icc P B1 hB1_subset) (by
          have hB2_mem : B2 ∈ P.sorted_blocks := by exact List.mem_of_mem_filter (List.get_mem _ _)
          exact P.block_subset_Icc _ (P.mem_parts_of_mem_sorted_blocks _ hB2_mem)) (by
          apply_rules [NC.card_eq_two_of_length_two]
          generalize_proofs at *
          expose_names
          exact List.get_mem (List.filter (fun B ↦ decide (B.card > 1)) P.sorted_blocks) ⟨0, pf⟩) (by
          apply NC.card_eq_two_of_length_two h_n P non_singletons rfl h2 B2 (by
                -- Since the list has length 2, the second element is indeed in the list.
                apply List.get_mem)) (by
          have h_disjoint :
            ∀ B1 B2 : Finset ℕ, B1 ∈ P.parts → B2 ∈ P.parts → B1 ≠ B2 → Disjoint B1 B2 :=
            fun B1 B2 hB1 hB2 hne ↦ Finpartition.disjoint P.FP hB1 hB2 hne
          apply h_disjoint B1 B2
          · exact NC.mem_parts_of_mem_sorted_blocks P _ (List.mem_of_mem_filter (List.get_mem _ _))
          · apply P.mem_parts_of_mem_sorted_blocks
            exact List.mem_of_mem_filter (List.get_mem _ _)
          · have h_distinct : P.sorted_blocks.Nodup := Finset.sort_nodup _ _
            have h_distinct : List.Nodup non_singletons := h_distinct.filter _
            intro h
            have := List.nodup_iff_injective_get.mp h_distinct
            have := @this ⟨0, by linarith⟩ ⟨1, by linarith⟩
            aesop) (by
          intro a ha b hb c hc d hd hab hbc hcd
          have h_noncrossing :
            ∀ {B1 B2 : Finset ℕ},
              B1 ∈ P.parts →
                B2 ∈ P.parts →
                  B1 ≠ B2 →
                    Disjoint B1 B2 →
                      (∀ a ∈ B1, ∀ b ∈ B2, ∀ c ∈ B1, ∀ d ∈ B2, a < b → b < c → c < d → False) := by
            have := P.isNoncrossing
            contrapose! this
            rw [IsNoncrossing]
            grind +ring
          have h_B1 : B1 ∈ P.parts := by
            have h_B1 : B1 ∈ P.sorted_blocks := List.mem_of_mem_filter (List.get_mem _ _)
            exact mem_parts_of_mem_sorted_blocks P B1 h_B1
          have h_B2 : B2 ∈ P.parts :=
            P.mem_parts_of_mem_sorted_blocks _ (List.mem_of_mem_filter <| List.get_mem _ _)
          have h_B1_ne_B2 : B1 ≠ B2 := by
            rintro h
            simp_all +decide [Finset.ext_iff]
            have h_card : List.Nodup (List.filter (fun B ↦ B.card > 1) P.sorted_blocks) :=
              (Finset.sort_nodup _ _).filter _
            exact absurd
                (List.nodup_iff_injective_get.mp h_card
                  (show B1 = B2 from Finset.ext fun x ↦ by aesop))
                (by aesop)
          have h_B1_B2_disjoint : Disjoint B1 B2 := by
            exact Finpartition.disjoint P.FP h_B1 h_B2 h_B1_ne_B2
          have h_a : a ∈ B1 := by assumption
          have h_b : b ∈ B2 := by assumption
          have h_c : c ∈ B1 := hc
          have h_d : d ∈ B2 := hd
          have h_contradiction : False :=
            h_noncrossing h_B1 h_B2 h_B1_ne_B2 h_B1_B2_disjoint a h_a b h_b c h_c d h_d hab hbc hcd
          exact h_contradiction) (by
          have h_blockRel : blockRel B1 B2 := by
            have h_sorted : List.Pairwise blockRel non_singletons := by
              have h_sorted : List.Pairwise blockRel P.sorted_blocks := by
                exact Finset.pairwise_sort _ _
              exact h_sorted.filter _
            rw [List.pairwise_iff_get] at h_sorted
            grind
          apply_rules [NC.blockRel_imp_max_lt]
          have h_distinct : B1 ≠ B2 := by
            have h_distinct : List.Nodup non_singletons := by
              have h_distinct : List.Nodup P.sorted_blocks := by exact Finset.sort_nodup _ _
              exact h_distinct.filter _
            exact fun h ↦ by
              have := List.nodup_iff_injective_get.mp h_distinct
              have := @this ⟨0, by linarith⟩ ⟨1, by linarith⟩
              aesop
          have h_parts : B1 ∈ P.parts ∧ B2 ∈ P.parts := by
            exact ⟨NC.mem_parts_of_mem_sorted_blocks _ _ <|
                  List.mem_of_mem_filter <| List.getElem_mem _,
                NC.mem_parts_of_mem_sorted_blocks _ _ <|
                  List.mem_of_mem_filter <| List.getElem_mem _⟩
          exact P.FP.disjoint h_parts.1 h_parts.2 h_distinct)
    else .triple 1 2 3

/-- For a triple partition, a block has size `> 1` iff it is the triple block. -/
lemma NC3.toNC_triple_parts_card {a b c : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : b < c) (hn : c ≤ n)
    (B : Finset ℕ) : B ∈ (triple a b c).toNC.parts → (1 < B.card ↔ B = {a, b, c}) := by
  unfold toNC
  grind

/-- For a triple partition, the list of non-singleton blocks is exactly the triple block. -/
lemma NC3.toNC_triple_sorted_blocks {a b c : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : b < c) (hn : c ≤ n) :
    let P := triple a b c
    P.toNC.sorted_blocks.filter (fun B ↦ B.card > 1) = [{a, b, c}] := by
  let P := triple a b c
  have h_parts_card := NC3.toNC_triple_parts_card h h1 h2 hn
  have h_filter :
    List.filter (fun B ↦ 1 < B.card) (toNC P).sorted_blocks =
      List.filter (fun B ↦ B = {a, b, c}) (toNC P).sorted_blocks := by
    apply List.filter_congr
    intro x hx
    specialize h_parts_card x (by apply_rules [NC.mem_parts_of_mem_sorted_blocks])
    aesop
  have h_filter_eq : List.filter (fun B ↦ B = {a, b, c}) (toNC P).sorted_blocks = [{a, b, c}] := by
    have h_mem : {a, b, c} ∈ (toNC P).sorted_blocks := by
      simp [NC.sorted_blocks, toNC]
      exact Finset.mem_insert_self _ _
    have h_unique : ∀ B ∈ (toNC P).sorted_blocks, B = {a, b, c} → B = {a, b, c} := by
      exact fun B a_1 a ↦ a
    have h_filter_eq :
      (toNC P).sorted_blocks.filter (fun B ↦ B = {a, b, c}) =
        List.replicate (List.count {a, b, c} (toNC P).sorted_blocks) {a, b, c} :=
      List.filter_beq _
    rw [h_filter_eq, List.count_eq_one_of_mem]
    aesop
    · exact Finset.sort_nodup _ _
    · assumption
  exact h_filter.trans h_filter_eq

/-- For a nonnested pair partition, a block has size `> 1` iff it is one of the two pair blocks. -/
lemma NC3.toNC_nonnested_parts_card {a b c d : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : b < c) (hn : d ≤ n) (B : Finset ℕ) :
    B ∈ (NC3.toNC (nonnested_pair a b c d)).parts → (1 < B.card ↔ B = {a, b} ∨ B = {c, d}) := by
  unfold NC3.toNC at *
  simp_all +decide
  grind

/-- For a nonnested pair partition, the list of non-singleton blocks is exactly the two pair
blocks, sorted by their maximums.
-/
lemma NC3.toNC_nonnested_sorted_blocks {a b c d : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : c < d)
    (h3 : a < c) (h4 : b < c) (hn : d ≤ n) :
    let P := nonnested_pair a b c d
    P.toNC.sorted_blocks.filter (fun B ↦ B.card > 1) = [{a, b}, {c, d}] := by
  have h_sorted :
    ({a, b} : Finset ℕ) ∈ (nonnested_pair a b c d h h1 h2 h3 h4 hn).toNC.sorted_blocks ∧
      ({c, d} : Finset ℕ) ∈ (nonnested_pair a b c d h h1 h2 h3 h4 hn).toNC.sorted_blocks := by
    constructor <;> simp +decide [NC.sorted_blocks]
    · unfold NC3.toNC
      aesop
    · grind +locals
  have h_sorted :
    ∀ B ∈ (nonnested_pair a b c d h h1 h2 h3 h4 hn).toNC.sorted_blocks,
      B.card > 1 → B = {a, b} ∨ B = {c, d} := by
    intros B hB hB_card
    have hB_parts : B ∈ (nonnested_pair a b c d h h1 h2 h3 h4 hn).toNC.parts := by
      exact NC.mem_parts_of_mem_sorted_blocks (nonnested_pair a b c d h h1 h2 h3 h4 hn).toNC B hB
    have := NC3.toNC_nonnested_parts_card h h1 h2 h3 h4 hn B hB_parts
    aesop
  have h_sorted :
    List.Perm
      (List.filter (fun B ↦ B.card > 1)
        (nonnested_pair a b c d h h1 h2 h3 h4 hn).toNC.sorted_blocks)
      [{a, b}, {c, d}] := by
    rw [List.perm_iff_count]
    intro B
    by_cases hB : B = {a, b} <;> by_cases hB' : B = {c, d} <;>
      simp_all +decide [List.count_cons]
    · simp_all +decide [Finset.Subset.antisymm_iff, Finset.subset_iff]
      omega
    · rw [List.count_eq_one_of_mem]
      · exact List.Nodup.filter _ (Finset.sort_nodup _ _)
      · grind
    · rw [List.count_eq_one_of_mem]
      · grind
      · exact List.Nodup.filter _ (Finset.sort_nodup _ _)
      · grind
    · rw [List.count_eq_zero_of_not_mem] <;> simp_all +decide [eq_comm]
      exact fun h ↦ not_lt.1 fun contra ↦ by cases h_sorted B h contra <;> tauto
  have h_sorted :
    List.Pairwise (fun B1 B2 ↦ blockRel B1 B2)
      (List.filter (fun B ↦ B.card > 1)
        (nonnested_pair a b c d h h1 h2 h3 h4 hn).toNC.sorted_blocks) := by
    have h_sorted :
      List.Pairwise (fun B1 B2 ↦ blockRel B1 B2)
        (nonnested_pair a b c d h h1 h2 h3 h4 hn).toNC.sorted_blocks :=
      by exact Finset.pairwise_sort _ _
    exact h_sorted.filter _
  have h_sorted : List.Pairwise (fun B1 B2 ↦ blockRel B1 B2) [{a, b}, {c, d}] := by
    simp +decide [blockRel]
    simp +decide [block_key]
    simp +decide [block_max, h1.le, h2.le]
    exact Prod.Lex.left _ _ (by linarith)
  have h_sorted :
    ∀ {l1 l2 : List (Finset ℕ)},
      List.Perm l1 l2 →
        List.Pairwise (fun B1 B2 ↦ blockRel B1 B2) l1 →
          List.Pairwise (fun B1 B2 ↦ blockRel B1 B2) l2 → l1 = l2 := by
    intros l1 l2 h_perm h_pairwise1 h_pairwise2
    apply_rules [List.Perm.eq_of_pairwise]
    intros a b ha hb hab hba
    exact antisymm hab hba
  exact h_sorted ‹_› ‹_› ‹_›

/-- For a nested pair partition, a block has size `> 1` iff it is one of the two pair blocks. -/
lemma NC3.toNC_nested_parts_card {a b c d : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : d < b) (hn : b ≤ n) (B : Finset ℕ) :
    B ∈ (nested_pair a b c d).toNC.parts → (1 < B.card ↔ B = {a, b} ∨ B = {c, d}) := by
  unfold toNC
  grind

/-- For a nested pair partition, the list of non-singleton blocks is exactly the two pair blocks,
sorted by their maximums.
-/
lemma NC3.toNC_nested_sorted_blocks {a b c d : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : d < b) (hn : b ≤ n) :
    let P := nested_pair a b c d h h1 h2 h3 h4 hn
    P.toNC.sorted_blocks.filter (fun B ↦ B.card > 1) = [{c, d}, {a, b}] := by
  apply_rules [List.Perm.eq_of_pairwise]
  rotate_right
  use fun B1 B2 ↦ blockRel B1 B2
  · intro B1 B2 hB1 hB2 hB1B2 hB2B1
    exact antisymm hB1B2 hB2B1
  · refine' List.Pairwise.filter _ _
    exact Finset.pairwise_sort _ _
  · simp +decide [blockRel]
    unfold block_key block_max
    simp +decide [Finset.max', h1.le, h2.le]
    exact Prod.Lex.left _ _ (by linarith)
  · rw [List.perm_iff_count]
    intro x
    by_cases hx : x = {c, d} <;> by_cases hx' : x = {a, b} <;> simp +decide [hx, hx']
    · simp_all +decide [Finset.Subset.antisymm_iff, Finset.subset_iff]
      omega
    · rw [List.count_eq_one_of_mem] <;> norm_num [hx]
      · grind
      · exact List.Nodup.filter _ (Finset.sort_nodup _ _)
      · rw [Finset.card_insert_of_notMem, Finset.card_singleton] <;> norm_num
        · simp +decide [NC.sorted_blocks]
          simp +decide [NC3.toNC]
        · exact Nat.ne_of_lt h2
    · rw [List.count_eq_one_of_mem, List.count_eq_one_of_mem] <;> norm_num
      · grind
      · exact List.Nodup.filter _ (Finset.sort_nodup _ _)
      · unfold NC.sorted_blocks
        simp +decide [*]
        grind +locals
    · rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem] <;> simp +decide [hx, hx']
      intro hx''
      have := NC.mem_parts_of_mem_sorted_blocks _ _ hx''
      simp_all +decide
      have := NC3.toNC_nested_parts_card h h1 h2 h3 h4 hn x this
      aesop

/-- `NC.toNC3_triple` correctly reconstructs the triple partition from the block `{a, b, c}`.
-/
lemma NC.toNC3_triple_eq {a b c : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : b < c) (hn : c ≤ n)
    (hB_subset : ({a, b, c} : Finset ℕ) ⊆ Finset.Icc 1 n)
    (hB_card : ({a, b, c} : Finset ℕ).card = 3) :
    NC.toNC3_triple ({a, b, c} : Finset ℕ) hB_subset hB_card = NC3.triple a b c := by
  -- Since the block is {a, b, c}, the sorted form is [a, b, c].
  have h_sorted : ({a, b, c} : Finset ℕ).sort (· ≤ ·) = [a, b, c] := by
    rw [Finset.sort_insert, Finset.sort_insert]
    simp +decide [*]
    · grind
    · grind
    · grind
    · grind
  unfold toNC3_triple
  aesop

/-- `NC.toNC3_pair` correctly reconstructs the nonnested pair partition.
-/
lemma NC.toNC3_pair_nonnested_eq {a b c d : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : b < c) (hn : d ≤ n) (hB1_subset : ({a, b} : Finset ℕ) ⊆ Finset.Icc 1 n)
    (hB2_subset : ({c, d} : Finset ℕ) ⊆ Finset.Icc 1 n)
    (hB1_card : ({a, b} : Finset ℕ).card = 2) (hB2_card : ({c, d} : Finset ℕ).card = 2)
    (h_disjoint : Disjoint ({a, b} : Finset ℕ) ({c, d} : Finset ℕ))
    (h_noncrossing :
      ∀ x ∈ ({a, b} : Finset ℕ),
        ∀ y ∈ ({c, d} : Finset ℕ),
          ∀ z ∈ ({a, b} : Finset ℕ), ∀ w ∈ ({c, d} : Finset ℕ), x < y → y < z → z < w → False)
    (h_order : ({a, b} : Finset ℕ).max' (by simp) < ({c, d} : Finset ℕ).max' (by simp)) :
    NC.toNC3_pair ({a, b} : Finset ℕ) ({c, d} : Finset ℕ) hB1_subset hB2_subset hB1_card
        hB2_card h_disjoint h_noncrossing h_order =
      NC3.nonnested_pair a b c d := by
  unfold toNC3_pair
  have h_sorted1 : ({a, b} : Finset ℕ).sort (· ≤ ·) = [a, b] := by
    rw [Finset.sort_insert]
    · simp +decide [Finset.sort]
    · grind
    · grind +qlia
  have h_sorted2 : ({c, d} : Finset ℕ).sort (· ≤ ·) = [c, d] := by
    rw [Finset.sort_insert]
    · simp +decide [Finset.sort]
    · grind +revert
    · grind
  grind

/-- `NC.toNC3_pair` correctly reconstructs the nested pair partition.
-/
lemma NC.toNC3_pair_nested_eq {a b c d : ℕ} (h : 1 ≤ a) (h1 : a < b) (h2 : c < d) (h3 : a < c)
    (h4 : d < b) (hn : b ≤ n) (hB1_subset : ({c, d} : Finset ℕ) ⊆ Finset.Icc 1 n)
    (hB2_subset : ({a, b} : Finset ℕ) ⊆ Finset.Icc 1 n)
    (hB1_card : ({c, d} : Finset ℕ).card = 2) (hB2_card : ({a, b} : Finset ℕ).card = 2)
    (h_disjoint : Disjoint ({c, d} : Finset ℕ) ({a, b} : Finset ℕ))
    (h_noncrossing :
      ∀ x ∈ ({c, d} : Finset ℕ),
        ∀ y ∈ ({a, b} : Finset ℕ),
          ∀ z ∈ ({c, d} : Finset ℕ), ∀ w ∈ ({a, b} : Finset ℕ), x < y → y < z → z < w → False)
    (h_order : ({c, d} : Finset ℕ).max' (by simp) < ({a, b} : Finset ℕ).max' (by simp)) :
    NC.toNC3_pair ({c, d} : Finset ℕ) ({a, b} : Finset ℕ) hB1_subset hB2_subset hB1_card
        hB2_card h_disjoint h_noncrossing h_order =
      NC3.nested_pair a b c d := by
  unfold toNC3_pair
  have h_sorted_c_d : ({c, d} : Finset ℕ).sort (· ≤ ·) = [c, d] := by
    rw [Finset.sort_insert]
    · simp +decide [Finset.sort]
    · grind
    · grind
  have h_sorted_a_b : ({a, b} : Finset ℕ).sort (· ≤ ·) = [a, b] := by
    rw [Finset.sort_insert]
    · simp +decide [Finset.sort]
    · grind
    · aesop
  grind +ring

/-- `NC.toNC3` is the **right inverse** of `NC3.toNC`. -/
theorem NC3.toNC_toNC3 (h_n : 3 ≤ n) (P : NC3 n) : P.toNC.toNC3 h_n = P := by
  cases P
  case triple a b c h h1 h2
    hn =>
    have h_sorted := NC3.toNC_triple_sorted_blocks h h1 h2 hn
    unfold NC.toNC3
    simp [h_sorted]
    apply NC.toNC3_triple_eq
  case nonnested_pair a b c d h h1 h2 h3 h4
    hn =>
    have h_sorted := NC3.toNC_nonnested_sorted_blocks h h1 h2 h3 h4 hn
    unfold NC.toNC3
    simp [h_sorted]
    apply NC.toNC3_pair_nonnested_eq
  case nested_pair a b c d h h1 h2 h3 h4
    hn =>
    have h_sorted := NC3.toNC_nested_sorted_blocks h h1 h2 h3 h4 hn
    unfold NC.toNC3
    simp [h_sorted]
    apply NC.toNC3_pair_nested_eq

/-- The number of non-singleton blocks in an `NC(n, 3)` partition is either `1` or `2`. -/
lemma NC.length_non_singletons_eq_one_or_two (h_n : 3 ≤ n) (P : NC n 3) :
    let non_singletons := P.sorted_blocks.filter (fun B ↦ B.card > 1)
    non_singletons.length = 1 ∨ non_singletons.length = 2 := by
  have h_non_singletons_card :
    let non_singletons := P.sorted_blocks.filter (fun B ↦ B.card > 1)
    ∑ B ∈ non_singletons.toFinset, (B.card - 1) = 2 := by
    convert NC.sum_card_sub_one_eq_two h_n P
    unfold NC.sorted_blocks
    aesop
  have h_non_singletons_card :
    let non_singletons := P.sorted_blocks.filter (fun B ↦ B.card > 1)
    ∑ B ∈ non_singletons.toFinset, 1 ≤ 2 :=
    h_non_singletons_card ▸ Finset.sum_le_sum fun x hx ↦ Nat.sub_pos_of_lt <| by aesop
  have h_non_singletons_card :
    let non_singletons := P.sorted_blocks.filter (fun B ↦ B.card > 1)
    non_singletons.length ≤ 2 := by
    refine' le_trans _ h_non_singletons_card
    have h_non_singletons_card :
      ∀ {l : List (Finset ℕ)}, List.Nodup l → l.length ≤ ∑ B ∈ l.toFinset, 1 := by
      intros l hl
      induction l <;> aesop
    exact h_non_singletons_card <| List.Nodup.filter _ <| Finset.sort_nodup _ _
  have h_non_singletons_card :
    let non_singletons := P.sorted_blocks.filter (fun B ↦ B.card > 1)
    0 < non_singletons.length :=
    List.length_pos_iff.mpr (by aesop_cat)
  grind

/-- Two `NC` partitions are equal iff their sets of non-singleton blocks are equal. -/
lemma NC.parts_eq_iff_non_singletons_eq {n k : ℕ} (P Q : NC n k) :
    P.parts.filter (fun B ↦ B.card > 1) = Q.parts.filter (fun B ↦ B.card > 1) ↔ P = Q := by
  have h_parts :
    ∀ (P : NC n k), P.parts = {B ∈ P.parts | B.card > 1} ∪ {B ∈ P.parts | B.card = 1} := by
    intro P
    ext B
    cases lt_trichotomy B.card 1 <;>
      aesop
        -- The set of singleton blocks is determined by the set of non-singleton blocks.
  have h_singleton_blocks :
    ∀ (P : NC n k),
      {B ∈ P.parts | B.card = 1} =
        Finset.image (fun (x : ℕ) ↦ {x} : ℕ → Finset ℕ)
          (Finset.Icc 1 n \ Finset.biUnion (Finset.filter (fun B ↦ B.card > 1) P.parts) id) := by
    intro P
    ext
    simp +contextual [Finset.mem_image, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor <;> intro h
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h.2
      use x
      simp +decide [hx] at h ⊢
      have := P.FP.sup_parts
      simp at this
      replace this := Finset.ext_iff.mp this x
      simp at this
      refine ⟨this.mp ⟨_, h, by simp⟩, fun B hB hB' hx' ↦ ?_⟩
      have :=
        P.FP.disjoint h hB (by
            rintro rfl
            exact absurd hB' (by simp))
      simp_all +singlePass [Finset.disjoint_left]
    · obtain ⟨a, ⟨⟨ha₁, ha₂⟩, ha₃⟩, rfl⟩ := h
      obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, a ∈ B := by
        have := P.FP.sup_parts
        replace this := Finset.ext_iff.mp this a
        simp +decide at this
        tauto
      specialize h_parts P
      replace h_parts := Finset.ext_iff.mp h_parts B
      simp +decide [hB] at h_parts
      cases h_parts <;> simp_all +decide [Finset.card_eq_one]
      · exact False.elim <| ha₃ B hB.1 ‹_› hB.2
      · aesop
  refine' ⟨fun h ↦ _, fun h ↦ _⟩
  · -- Since P and Q are partitions of the same set, their parts must be the same.
    have h_parts_eq : P.parts = Q.parts := by
      rw [h_parts P, h_parts Q, h_singleton_blocks P, h_singleton_blocks Q, h]
    cases P
    cases Q
    simp at *
    induction' ‹Finpartition (Finset.Icc 1 n)› using Finpartition.rec with A B ih
    induction' ‹Finpartition (Finset.Icc 1 n)› using Finpartition.rec with C D ih'
    simp at *
    aesop  (simp_config := { singlePass := true })
  · rw [h]

/-- The set of non-singleton blocks in `parts` is the same as the set of non-singleton blocks
in `sorted_blocks`. -/
lemma NC.parts_filter_eq_sorted_blocks_filter_toFinset {n k : ℕ} (P : NC n k) :
    P.parts.filter (fun B ↦ B.card > 1) = (P.sorted_blocks.filter (fun B ↦ B.card > 1)).toFinset := by
  unfold NC.sorted_blocks
  aesop

/-- Two `NC` partitions are equal iff their sorted lists of non-singleton blocks are equal. -/
lemma NC.eq_iff_sorted_non_singletons_eq {n k : ℕ} (P Q : NC n k) :
    P.sorted_blocks.filter (fun B ↦ B.card > 1) = Q.sorted_blocks.filter (fun B ↦ B.card > 1) ↔
      P = Q := by
  constructor
  · intro h
    refine' (NC.parts_eq_iff_non_singletons_eq P Q) |>.1 _
    have := P.parts_filter_eq_sorted_blocks_filter_toFinset
    have := Q.parts_filter_eq_sorted_blocks_filter_toFinset
    aesop
  · aesop

lemma NC.toNC3_case1_helper (B : Finset ℕ) (hB_subset : B ⊆ Finset.Icc 1 n) (hB_card : B.card = 3) :
    (NC.toNC3_triple B hB_subset hB_card).toNC.sorted_blocks.filter (fun B ↦ B.card > 1) = [B] := by
  have := hB_subset (Finset.orderEmbOfFin_mem B hB_card ⟨0, by omega⟩)
  have := hB_subset (Finset.orderEmbOfFin_mem B hB_card ⟨1, by omega⟩)
  have := hB_subset (Finset.orderEmbOfFin_mem B hB_card ⟨2, by omega⟩)
  have := @NC3.toNC_triple_sorted_blocks n
  convert this _ _ _ _ using 3
  rotate_left
  rotate_left
  exact Finset.orderEmbOfFin B hB_card ⟨0, by omega⟩
  exact Finset.orderEmbOfFin B hB_card ⟨1, by omega⟩
  exact Finset.orderEmbOfFin B hB_card ⟨2, by omega⟩
  any_goals
    norm_num at *
    omega
  all_goals norm_num [Finset.card_eq_three] at *
  exact Nat.lt_succ_self _
  · congr! 1
    generalize_proofs at *
    convert NC.toNC3_triple_eq _ _ _ _ _ _ using 1
    congr! 1
    · rw [Finset.eq_of_subset_of_card_le
          (show
            {(B.orderEmbOfFin hB_card) 0, (B.orderEmbOfFin hB_card) 1,
                (B.orderEmbOfFin hB_card) ⟨2, by omega⟩} ⊆
              B
            from by aesop_cat)]
      aesop
    · exact Finset.insert_subset_iff.mpr
          ⟨hB_subset <| Finset.orderEmbOfFin_mem _ _ _,
            Finset.insert_subset_iff.mpr
              ⟨hB_subset <| Finset.orderEmbOfFin_mem _ _ _,
                Finset.singleton_subset_iff.mpr <| hB_subset <| Finset.orderEmbOfFin_mem _ _ _⟩⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        aesop
  · refine' Finset.eq_of_subset_of_card_le _ _ <;> norm_num [hB_card]
    intro x hx
    have :=
      Finset.eq_of_subset_of_card_le
        (show
          {(B.orderEmbOfFin hB_card) 0, (B.orderEmbOfFin hB_card) 1,
              (B.orderEmbOfFin hB_card) ⟨2, by omega⟩} ⊆
            B
          from by aesop_cat)
    aesop

lemma NC_toNC3_toNC_case1 (h_n : 3 ≤ n) (P : NC n 3)
    (h_len : (P.sorted_blocks.filter (fun B ↦ B.card > 1)).length = 1) :
    NC3.toNC (NC.toNC3 h_n P) = P := by
  obtain ⟨B, hB⟩ : ∃ B, P.sorted_blocks.filter (fun B ↦ B.card > 1) = [B] := by
    exact List.length_eq_one_iff.mp h_len
  have h_simp : (NC3.toNC (NC.toNC3 h_n P)).sorted_blocks.filter (fun B ↦ B.card > 1) = [B] := by
    convert NC.toNC3_case1_helper B _ _
    rw [NC.toNC3]
    all_goals simp_all
    · exact P.block_subset_Icc _
          (P.mem_parts_of_mem_sorted_blocks _
            (List.mem_of_mem_filter (hB.symm ▸ List.mem_singleton_self _)))
    · have := P.sum_card_sub_one_eq_two h_n
      simp_all
      have h_card :
        P.parts.filter (fun B ↦ 1 < B.card) =
          (P.sorted_blocks.filter (fun B ↦ 1 < B.card)).toFinset :=
        NC.parts_filter_eq_sorted_blocks_filter_toFinset P
      aesop
  convert NC.eq_iff_sorted_non_singletons_eq _ _ |>.1 _ using 1
  convert h_simp using 1

lemma NC.sort_eq_pair_imp_eq_pair {B : Finset ℕ} {u v : ℕ} (h : B.sort (· ≤ ·) = [u, v]) :
    B = {u, v} := by
  replace h := congr_arg List.toFinset h
  rw [Finset.ext_iff] at h
  aesop

lemma NC.toNC3_pair_rewrite {B1 B2 : Finset ℕ} (hB1_subset : B1 ⊆ Finset.Icc 1 n)
    (hB2_subset : B2 ⊆ Finset.Icc 1 n) (hB1_card : B1.card = 2) (hB2_card : B2.card = 2)
    (h_disjoint : Disjoint B1 B2)
    (h_noncrossing : ∀ a ∈ B1, ∀ b ∈ B2, ∀ c ∈ B1, ∀ d ∈ B2, a < b → b < c → c < d → False)
    (h_order :
      B1.max' (by
            rw [← Finset.card_pos, hB1_card]
            norm_num) <
        B2.max' (by
            rw [← Finset.card_pos, hB2_card]
            norm_num)) :
    NC.toNC3_pair B1 B2 hB1_subset hB2_subset hB1_card hB2_card h_disjoint h_noncrossing h_order =
      NC.toNC3_pair B1 B2 hB1_subset hB2_subset hB1_card hB2_card h_disjoint h_noncrossing
        h_order :=
  rfl

lemma NC.toNC3_pair_parts {B1 B2 : Finset ℕ} (hB1_subset : B1 ⊆ Finset.Icc 1 n)
    (hB2_subset : B2 ⊆ Finset.Icc 1 n) (hB1_card : B1.card = 2) (hB2_card : B2.card = 2)
    (h_disjoint : Disjoint B1 B2)
    (h_noncrossing : ∀ a ∈ B1, ∀ b ∈ B2, ∀ c ∈ B1, ∀ d ∈ B2, a < b → b < c → c < d → False)
    (h_order :
      B1.max' (by
            rw [← Finset.card_pos, hB1_card]
            norm_num) <
        B2.max' (by
            rw [← Finset.card_pos, hB2_card]
            norm_num)) :
    let P :=
      toNC3_pair B1 B2 hB1_subset hB2_subset hB1_card hB2_card h_disjoint h_noncrossing h_order
    P.toNC.parts.filter (fun B ↦ B.card > 1) = {B1, B2} := by
  obtain ⟨u, v, huv⟩ : ∃ u v, B1.sort (· ≤ ·) = [u, v] := by
    exact List.length_eq_two.mp (by simp +decide [hB1_card])
  obtain ⟨x, y, hxy⟩ : ∃ x y, B2.sort (· ≤ ·) = [x, y] := by
    have hB2_sorted : (B2.sort (· ≤ ·)).length = 2 := by aesop
    exact List.length_eq_two.mp hB2_sorted
  have hB1 : B1 = {u, v} := by exact sort_eq_pair_imp_eq_pair' huv
  have hB2 : B2 = {x, y} := by exact sort_eq_pair_imp_eq_pair' hxy
  have hu : 1 ≤ u := by
    exact Finset.mem_Icc.mp (hB1_subset (hB1.symm ▸ Finset.mem_insert_self _ _)) |>.1
  have hv : u < v := by
    have := NC.sorted_block_pair_cond hB1_subset u v huv
    aesop
  have hv_le_n : v ≤ n := by
    exact Finset.mem_Icc.mp
          (hB1_subset (hB1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) |>.2
  have hx : 1 ≤ x := by
    exact Finset.mem_Icc.mp (hB2_subset (hB2.symm ▸ Finset.mem_insert_self _ _)) |>.1
  have hy : x < y := by
    have := NC.sorted_block_pair_cond hB2_subset x y hxy
    aesop
  have hy_le_n : y ≤ n := by
    exact Finset.mem_Icc.mp
          (hB2_subset (hB2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) |>.2
  simp [hB1, hB2] at *
  by_cases h : v < x <;> simp_all +decide
  · rw [toNC3_pair_nonnested_eq] <;> norm_num [*]
    any_goals linarith
    ext B
    simp
    convert NC3.toNC_nonnested_parts_card hu hv hy (by linarith) (by linarith) hy_le_n B using 1
    grind +locals
  · convert congr_arg (fun P : NC3 n ↦ P.toNC.parts.filter (fun B ↦ 1 < B.card))
        (toNC3_pair_nested_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) using 1
    any_goals assumption
    rotate_left
    all_goals norm_num [hB1, hB2] at *
    grind
    bv_omega
    ext
    simp
    constructor <;> intro h <;> simp_all +decide [NC3.toNC]
    · grind +ring
    · rcases h.1 with (rfl | rfl | ⟨a, ⟨⟨ha₁, ha₂⟩, ha₃, ha₄, ha₅, ha₆⟩, rfl⟩) <;> simp_all +decide

/-- `NC.toNC3` is the **right inverse** of `NC3.toNC`. -/
theorem NC.toNC3_toNC (hn : 3 ≤ n) (P : NC n 3) : (P.toNC3 hn).toNC = P := by
  apply Eq.symm
  have := @NC.length_non_singletons_eq_one_or_two n hn P
  cases' this with h h <;> simp_all +decide [NC.toNC3]
  · convert Eq.symm (NC3.toNC_toNC3 hn _) using 11
    swap
    exact NC3.triple 1 2 3
    apply Iff.intro
    · exact fun a ↦
        Eq.symm
          (NC3.toNC_toNC3 hn
            (NC3.triple 1 2 3
              (Mathlib.Meta.NormNum.isNat_le_true (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 1))
                (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 1)) (Eq.refl true))
              (Mathlib.Meta.NormNum.isNat_lt_true (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 1))
                (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 2)) (Eq.refl false))
              (Mathlib.Meta.NormNum.isNat_lt_true (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 2))
                (Mathlib.Meta.NormNum.isNat_ofNat ℕ (Eq.refl 3)) (Eq.refl false))
              hn))
    · intro h_eq
      convert NC_toNC3_toNC_case1 hn P h using 1
      · expose_names
        exact Eq.symm (NC_toNC3_toNC_case1 hn P h_1)
      · convert NC_toNC3_toNC_case1 hn P h using 1
        unfold NC.toNC3
        aesop
  · convert Eq.symm (NC.parts_eq_iff_non_singletons_eq _ _ |>.1 _) using 1
    convert NC.toNC3_pair_parts _ _ _ _ _ _ _ using 1
    convert NC.parts_filter_eq_sorted_blocks_filter_toFinset P using 1
    rcases x : List.filter (fun B ↦ decide (1 < B.card)) P.sorted_blocks with
        (_ | ⟨a, _ | ⟨b, _ | h⟩⟩) <;>
      aesop

/-- **Equivalence between NC(n, 3) and NC3(n)** -/
def NC.equivNC3 (hn : 3 ≤ n) : NC n 3 ≃ NC3 n where
  toFun := NC.toNC3 hn
  invFun := NC3.toNC
  left_inv := fun P ↦ P.toNC3_toNC hn
  right_inv := fun P ↦ P.toNC_toNC3 hn
