import Formalization.Noncrossing.MaximaPacketsMinimumGaps
import Formalization.Poly.AreaBounce
import Formalization.Poly.toNC_Area

/-!
# The `skip` / `mingarc` Narayana pair

This file proves that the `skip` and `mingarc` statistics on noncrossing
partitions form a Narayana pair, by transporting through the inverse of the
maxima-packets/minimum-gaps bijection.
-/

noncomputable section

open Narayana NC

variable {m n k : ℕ}

/-! ## Basic helpers -/

/-- The sum of block cardinalities is n for any NC partition. -/
lemma NC.sum_card_parts_eq_n (P : NC n k) : P.parts.sum Finset.card = n := by
  have h := P.FP.sum_card_parts
  simp at h
  exact h

/-- max(B) - min(B) + 1 ≥ card(B) for any nonempty finset B ⊆ ℕ. -/
lemma Finset.card_le_range_span {B : Finset ℕ} (hne : B.Nonempty) :
    B.card ≤ B.max' hne - B.min' hne + 1 := by
  have h_subset : B ⊆ Finset.Icc (B.min' hne) (B.max' hne) := by
    exact fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  have := Finset.card_mono h_subset
  simp_all +decide [Nat.card_Icc]
  omega

/-- skip(P) = (Σ_B (max(B) - min(B) + 1)) - n. -/
lemma NC.skip_eq_sum_span_sub_n (P : NC n k) :
    P.skip =
      (P.parts.attach.sum
          (fun ⟨B, hB⟩ ↦
            B.max' (P.nonempty_of_mem_parts hB) - B.min' (P.nonempty_of_mem_parts hB) + 1)) -
        n := by
  refine' eq_tsub_of_add_eq _
  unfold skip
  zify [NC.sum_card_parts_eq_n]
  rw [Finset.sum_congr rfl fun x hx ↦ Nat.cast_sub <| ?_]
  · simp +decide [Finset.sum_add_distrib]
    rw [show (n : ℤ) = ∑ x ∈ P.parts.attach, (x.val.card : ℤ) by
        exact mod_cast by simpa [Finset.sum_attach] using Eq.symm (NC.sum_card_parts_eq_n P)]
    ring
  · convert Finset.card_le_range_span (P.nonempty_of_mem_parts x.2) using 1

/-! ## BlockMaxima and blockMinima identities for inverse map -/

/-- blockMaxima of the inverse map equals blockMaxima of the original. -/
lemma NC.inverseMap_blockMaxima (Q : NC n k) :
    (maximaPacketsMinimumGapsInverseMap Q).blockMaxima = Q.blockMaxima := by
  rw [← forwardMap_blockMaxima, maximaPacketsMinimumGaps_forward_inverse]

/-- blockMinima of the inverse map equals derivedMinima of Q.blockSizes. -/
lemma NC.inverseMap_blockMinima (Q : NC n k) :
    (maximaPacketsMinimumGapsInverseMap Q).blockMinima = derivedMinima Q.blockSizes := by
  convert derivedMinima_minimumGaps (maximaPacketsMinimumGapsInverseMap Q) using 1
  · exact Eq.symm (derivedMinima_minimumGaps Q.maximaPacketsMinimumGapsInverseMap)
  · convert derivedMinima_minimumGaps (maximaPacketsMinimumGapsInverseMap Q) using 1
    congr! 1
    convert forwardMap_blockSizes (maximaPacketsMinimumGapsInverseMap Q) using 1
    rw [maximaPacketsMinimumGaps_forward_inverse]

/-! ## Splitting the span sum into sum_max - sum_min + card -/

/-
Sum of max over parts = sum of blockMaxima list (= sorted_blocks.map block_max).
-/
lemma NC.sum_max_eq_blockMaxima_sum (P : NC n k) :
    P.parts.attach.sum (fun ⟨B, hB⟩ ↦ B.max' (P.nonempty_of_mem_parts hB)) = P.blockMaxima.sum := by
  -- By definition of `blockMaxima`, we know that it is equal to the map of `block_max` over the sorted blocks.
  simp [blockMaxima]
  unfold block_max
  rw [← List.sum_toFinset]
  · refine' Finset.sum_bij (fun x hx ↦ x) _ _ _ _ <;> simp +decide
    · exact fun x hx ↦ by simpa using P.sorted_blocks_toList_Perm.symm.subset <| by simpa using hx
    · exact fun x hx ↦ Finset.mem_sort (α := Finset ℕ) blockRel |>.1 hx
    · grind
  · exact Finset.sort_nodup _ _

/-
Sum of min over parts = sum of blockMinima list (= blocksByMin.map blockMin).
-/
lemma NC.sum_min_eq_blockMinima_sum (P : NC n k) :
    P.parts.attach.sum (fun ⟨B, hB⟩ ↦ B.min' (P.nonempty_of_mem_parts hB)) = P.blockMinima.sum := by
  have h_perm : List.Perm (P.parts.toList) (P.blocksByMin) := by
    unfold blocksByMin
    exact
      List.Perm.symm (List.mergeSort_perm P.parts.toList fun A B ↦ decide (blockMin A ≤ blockMin B))
  have h_sum_eq : ∑ x ∈ P.parts, blockMin x = ∑ x ∈ P.parts.attach, blockMin x.val := by
    conv_lhs => rw [← Finset.sum_attach]
  convert h_sum_eq.symm using 1
  · simp +decide [blockMin]
    grind +revert
  · convert h_perm.map (fun x ↦ blockMin x) |> List.Perm.sum_eq |> Eq.symm using 1
    simp +decide [Finset.sum_map_toList]

/-
The span sum splits into sum_max - sum_min + card.
-/
lemma NC.sum_span_eq_sum_max_sub_min_add_card (P : NC n k) :
    P.parts.attach.sum
        (fun ⟨B, hB⟩ ↦
          B.max' (P.nonempty_of_mem_parts hB) - B.min' (P.nonempty_of_mem_parts hB) + 1) =
      P.blockMaxima.sum - P.blockMinima.sum + P.parts.card := by
  have h_sum_split :
    (P.parts.attach.sum
        (fun ⟨B, hB⟩ ↦
          B.max' (P.nonempty_of_mem_parts hB) - B.min' (P.nonempty_of_mem_parts hB) + 1)) =
      (P.parts.attach.sum (fun ⟨B, hB⟩ ↦ B.max' (P.nonempty_of_mem_parts hB))) -
          (P.parts.attach.sum (fun ⟨B, hB⟩ ↦ B.min' (P.nonempty_of_mem_parts hB))) +
        (P.parts.card) := by
    zify [Finset.sum_add_distrib]
    rw [Nat.cast_sub]
    · rw [Finset.sum_congr rfl fun x hx ↦ Nat.cast_sub <| Finset.min'_le _ _ <| Finset.max'_mem _ _]
      norm_num
    · exact Finset.sum_le_sum fun x hx ↦ Finset.min'_le _ _ <| Finset.max'_mem _ _
  rw [h_sum_split, NC.sum_max_eq_blockMaxima_sum, NC.sum_min_eq_blockMinima_sum]

/-! ## Area in terms of blockMaxima and derivedMinima -/

/-
For each block B_i in sorted order, block_max(B_i) ≥ cumsum_i + card(B_i).
-/
lemma NC.block_max_ge_cumsum_plus_card (Q : NC n k) (i : ℕ) (hi : i < Q.sorted_blocks.length) :
    block_max (Q.sorted_blocks[i]) ≥
      (Q.sorted_blocks.take i |>.map Finset.card |>.sum) + (Q.sorted_blocks[i]).card := by
  have h_card :
    Finset.card (Finset.biUnion (List.toFinset (List.take (i + 1) Q.sorted_blocks)) id) ≤
      block_max (Q.sorted_blocks[i]!) := by
    have h_card :
      ∀ B ∈ List.take (i + 1) Q.sorted_blocks, ∀ x ∈ B, x ≤ block_max (Q.sorted_blocks[i]!) := by
      intros B hB x hx
      have h_max : block_max B ≤ block_max (Q.sorted_blocks[i]!) := by
        have hB_le :
          ∀ {l : List (Finset ℕ)},
            List.Pairwise blockRel l →
              ∀ i j, i ≤ j → j < l.length → block_max (l[i]!) ≤ block_max (l[j]!) := by
          intros l hl i j hij hj
          induction hij <;> simp_all +decide [List.pairwise_iff_get]
          have := hl ⟨‹_›, by linarith⟩ ⟨‹_› + 1, by linarith⟩ (Nat.lt_succ_self _)
          simp_all +decide [blockRel]
          exact le_trans (by solve_by_elim [Nat.lt_of_succ_lt]) (by
                exact le_of_not_gt fun h ↦ by
                    exact absurd this (by exact not_le_of_gt (by exact Prod.Lex.left _ _ h)))
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp hB
        convert hB_le _ j.val i _ _ using 1
        · grind
        · exact Finset.pairwise_sort _ _
        · grind
        · exact hi
      unfold block_max at *
      split_ifs at * <;> simp_all +decide
      exact le_antisymm (h_max ▸ Finset.le_max' _ _ hx) (Nat.zero_le _)
    have h_card :
      Finset.biUnion (List.toFinset (List.take (i + 1) Q.sorted_blocks)) id ⊆
        Finset.Icc 1 (block_max (Q.sorted_blocks[i]!)) := by
      intro x hx
      have h_card : ∀ B ∈ Q.sorted_blocks, ∀ x ∈ B, 1 ≤ x := by
        intros B hB x hx
        have h_card : x ∈ Finset.Icc 1 n := by
          have h_card : B ∈ Q.parts := by exact Finset.mem_sort (α := Finset ℕ) blockRel |>.1 hB
          exact Q.FP.le h_card hx
        exact Finset.mem_Icc.mp h_card |>.1
      have h_card : ∀ B ∈ List.take (i + 1) Q.sorted_blocks, ∀ x ∈ B, 1 ≤ x := by
        exact fun B hB x hx ↦ h_card B (List.mem_of_mem_take hB) x hx
      aesop
    exact le_trans (Finset.card_le_card h_card) (by simp)
  have h_card :
    Finset.card (Finset.biUnion (List.toFinset (List.take (i + 1) Q.sorted_blocks)) id) =
      (List.map Finset.card (List.take (i + 1) Q.sorted_blocks)).sum := by
    rw [Finset.card_biUnion]
    · have h_card : List.Nodup (List.take (i + 1) Q.sorted_blocks) := by
        have h_card : List.Nodup Q.sorted_blocks := by exact Finset.sort_nodup _ _
        exact h_card.sublist (List.take_sublist _ _)
      rw [List.sum_toFinset]
      aesop
      assumption
    · intro x hx y hy hxy
      simp_all +decide [Finset.disjoint_left]
      have h_disjoint : ∀ x y : Finset ℕ, x ∈ Q.parts → y ∈ Q.parts → x ≠ y → Disjoint x y := by
        exact fun x y hx hy hxy ↦ Q.FP.disjoint hx hy hxy
      have h_mem_parts : ∀ x : Finset ℕ, x ∈ Q.sorted_blocks → x ∈ Q.parts := by
        unfold sorted_blocks
        aesop
      exact fun a ha hb ↦
        Finset.disjoint_left.mp
          (h_disjoint x y (h_mem_parts x (List.mem_of_mem_take hx))
            (h_mem_parts y (List.mem_of_mem_take hy)) hxy)
          ha hb
  rw [List.take_add_one] at h_card
  aesop

/-
The mapIdx sum in the area' formula is ≥ n.
-/
lemma NC.mapIdx_sum_ge_n (Q : NC n k) :
    (Q.sorted_blocks.mapIdx
          (fun i B ↦ block_max B - (Q.sorted_blocks.take i |>.map Finset.card |>.sum))).sum ≥
      n := by
  -- The sum of the areas is at least the sum of the cardinalities of the blocks.
  have h_sum_ge_card :
    (Q.sorted_blocks.mapIdx (fun i B ↦ B.card)).sum ≤
      (Q.sorted_blocks.mapIdx
          (fun i B ↦ block_max B - (List.map Finset.card (List.take i Q.sorted_blocks)).sum)).sum := by
    have h_sum_ge_card :
      ∀ i < Q.sorted_blocks.length,
        (Q.sorted_blocks[i]!).card ≤
          block_max (Q.sorted_blocks[i]!) -
            (List.map Finset.card (List.take i Q.sorted_blocks)).sum := by
      intro i hi
      have h_block_max_ge_cumsum_plus_card :
        block_max (Q.sorted_blocks[i]!) ≥
          (List.map Finset.card (List.take i Q.sorted_blocks)).sum + (Q.sorted_blocks[i]!).card := by
        have := NC.block_max_ge_cumsum_plus_card Q i hi
        aesop
      exact le_tsub_of_add_le_left h_block_max_ge_cumsum_plus_card
    convert List.sum_le_sum fun i hi ↦ h_sum_ge_card i (List.mem_range.mp hi) using 1
    · congr! 1
      refine' List.ext_get _ _ <;> aesop
    · refine' congr_arg _ (List.ext_get _ _) <;> aesop
  have h_sum_card : (Q.sorted_blocks.mapIdx (fun i B ↦ B.card)).sum = Q.parts.sum Finset.card := by
    -- The sum of the cardinalities of the blocks in the sorted list is equal to the sum of the cardinalities of the blocks in the original list because `sorted_blocks` is a permutation of `parts`.
    have h_perm :
      List.Perm (Q.sorted_blocks.map (fun B ↦ B.card)) (Q.parts.toList.map (fun B ↦ B.card)) := by
      apply List.Perm.map
      grind +suggestions
    convert h_perm.sum_eq using 1
    · induction Q.sorted_blocks using List.reverseRecOn <;> aesop
    · simp +decide [Finset.sum_map_toList]
  linarith [Q.sum_card_parts_eq_n]

/-
area'(Q) + n equals the sum of (blockMaxima[i] - cumsumSizes[i]) over i.
-/
lemma NC.area'_plus_n_eq_mapIdx_sum (Q : NC n k) :
    Q.area' + n =
      (Q.sorted_blocks.mapIdx
          (fun i B ↦ block_max B - (Q.sorted_blocks.take i |>.map Finset.card |>.sum))).sum := by
  convert Nat.sub_add_cancel ?_ using 1
  convert Q.mapIdx_sum_ge_n.le

/-
The sum of blockMaxima equals the sum of (block_max B_i) over sorted_blocks.
-/
lemma NC.blockMaxima_sum_eq (Q : NC n k) :
    Q.blockMaxima.sum = (Q.sorted_blocks.mapIdx (fun _ B ↦ block_max B)).sum := by
  unfold blockMaxima
  induction Q.sorted_blocks <;> simp +decide [*]

/-
The sum of derivedMinima equals the sum of (cumsumSizes[i] + 1) over i.
-/
lemma NC.derivedMinima_sum_eq (Q : NC n k) :
    (derivedMinima Q.blockSizes).sum =
      (Q.sorted_blocks.mapIdx
          (fun i _ ↦ (Q.sorted_blocks.take i |>.map Finset.card |>.sum) + 1)).sum := by
  unfold derivedMinima
  have h_scanl :
    List.scanl (fun x1 x2 ↦ x1 + x2) 0 Q.blockSizes =
      List.map (fun i ↦ (Q.sorted_blocks.take i |>.map Finset.card |>.sum))
        (List.range (Q.sorted_blocks.length + 1)) := by
    refine' List.ext_get _ _ <;> simp +decide
    · unfold blockSizes
      aesop
    · intro i hi₁ hi₂
      rw [List.sum_eq_foldl]
      unfold blockSizes
      aesop
  exact congr_arg _ (List.ext_get (by aesop) (by aesop))

/-
area(Q) + n = Q.blockMaxima.sum - (derivedMinima Q.blockSizes).sum + Q.parts.card
-/
lemma NC.area_plus_n_eq (Q : NC n k) :
    Q.area + n = Q.blockMaxima.sum - (derivedMinima Q.blockSizes).sum + Q.parts.card := by
  rw [Nat.add_comm, tsub_add_eq_add_tsub]
  · rw [Nat.add_comm, Nat.sub_eq_of_eq_add]
    rw [show Q.area = Q.area' from ?_,
      show
        Q.area' + n =
          (Q.sorted_blocks.mapIdx
              (fun i B ↦ block_max B - (Q.sorted_blocks.take i |>.map Finset.card |>.sum))).sum
        from ?_,
      show Q.blockMaxima.sum = (Q.sorted_blocks.mapIdx (fun _ B ↦ block_max B)).sum from ?_,
      show
        (derivedMinima Q.blockSizes).sum =
          (Q.sorted_blocks.mapIdx
              (fun i _ ↦ (Q.sorted_blocks.take i |>.map Finset.card |>.sum) + 1)).sum
        from ?_]
    · have h_sum_eq :
        ∀ i < Q.sorted_blocks.length,
          block_max (Q.sorted_blocks[i]!) =
            (block_max (Q.sorted_blocks[i]!) - (Q.sorted_blocks.take i |>.map Finset.card |>.sum)) +
              (Q.sorted_blocks.take i |>.map Finset.card |>.sum) := by
        intro i hi
        rw [Nat.sub_add_cancel]
        have := NC.block_max_ge_cumsum_plus_card Q i hi
        grind
      have h_sum_eq :
        (Q.sorted_blocks.mapIdx (fun i B ↦ block_max B)).sum =
          (Q.sorted_blocks.mapIdx
                (fun i B ↦ block_max B - (Q.sorted_blocks.take i |>.map Finset.card |>.sum))).sum +
            (Q.sorted_blocks.mapIdx
                (fun i _ ↦ (Q.sorted_blocks.take i |>.map Finset.card |>.sum))).sum := by
        have h_sum_eq :
          ∀ (l : List ℕ) (f g : ℕ → ℕ),
            (∀ i < l.length, f i = g i + (Q.sorted_blocks.take i |>.map Finset.card |>.sum)) →
              (List.mapIdx (fun i _ ↦ f i) l).sum =
                (List.mapIdx (fun i _ ↦ g i) l).sum +
                  (List.mapIdx (fun i _ ↦ (Q.sorted_blocks.take i |>.map Finset.card |>.sum))
                      l).sum := by
          intros l f g hfg
          induction' l using List.reverseRecOn with l ih <;> simp_all +decide [List.mapIdx_append]
          grind
        convert h_sum_eq (List.range Q.sorted_blocks.length) (fun i ↦ block_max Q.sorted_blocks[i]!)
            (fun i ↦
              block_max Q.sorted_blocks[i]! -
                (List.map Finset.card (List.take i Q.sorted_blocks)).sum)
            _ using 1
        · congr! 1
          refine' List.ext_get _ _ <;> simp +decide
          exact fun i hi ↦ by
            rw [List.getElem?_eq_getElem hi]
            rfl
        · congr! 2
          · grind +extAll
          · refine' List.ext_get _ _ <;> simp +decide
        · grind
      rw [h_sum_eq, add_assoc]
      simp +decide [List.mapIdx_eq_zipIdx_map, List.sum_map_add]
      unfold sorted_blocks
      aesop
    · convert NC.derivedMinima_sum_eq Q using 1
    · convert NC.blockMaxima_sum_eq Q using 1
    · convert NC.area'_plus_n_eq_mapIdx_sum Q using 1
    · -- Apply the lemma that states area(Q) = area'(Q).
      apply area_eq_area'
  · have h_sum_le :
      (Q.sorted_blocks.mapIdx
            (fun i _ ↦ (Q.sorted_blocks.take i |>.map Finset.card |>.sum) + 1)).sum ≤
        (Q.sorted_blocks.mapIdx (fun i B ↦ block_max B)).sum := by
      have h_sum_le :
        ∀ i < Q.sorted_blocks.length,
          (Q.sorted_blocks.take i |>.map Finset.card |>.sum) + 1 ≤
            block_max (Q.sorted_blocks[i]!) := by
        intro i hi
        have h_card_ge : (Q.sorted_blocks[i]!).card ≥ 1 := by
          have h_card : ∀ B ∈ Q.sorted_blocks, B.Nonempty := by
            simp +decide [sorted_blocks]
            exact fun B hB ↦
              Finset.nonempty_of_ne_empty fun h ↦ by simpa [h] using Q.nonempty_of_mem_parts hB
          exact Finset.card_pos.mpr (h_card _ <| by simp [hi])
        have := NC.block_max_ge_cumsum_plus_card Q i hi
        grind
      convert List.sum_le_sum fun i hi ↦ h_sum_le i (List.mem_range.mp hi) using 1
      · refine' congr_arg List.sum (List.ext_get _ _) <;> aesop
      · refine' congr_arg _ (List.ext_get _ _) <;> aesop
    rwa [NC.derivedMinima_sum_eq, NC.blockMaxima_sum_eq] at *

/-! ## Key transport lemma 1: skip of inverse = area -/

/-- The skip statistic of the inverse-mapped partition equals the area statistic
of the original partition. -/
theorem NC.inverse_skip_eq_area (Q : NC n k) :
    (maximaPacketsMinimumGapsInverseMap Q).skip = Q.area := by
  rw [NC.skip_eq_sum_span_sub_n]
    -- Sum span of G(Q) = blockMaxima(G Q).sum - blockMinima(G Q).sum + parts(G Q).card
  rw [NC.sum_span_eq_sum_max_sub_min_add_card]
    -- blockMaxima(G Q) = Q.blockMaxima
  rw [NC.inverseMap_blockMaxima]
    -- blockMinima(G Q) = derivedMinima Q.blockSizes
  rw [NC.inverseMap_blockMinima]
    -- parts.card is preserved (n - k + 1)
  have hcard : (maximaPacketsMinimumGapsInverseMap Q).parts.card = Q.parts.card := by
    have h1 := (maximaPacketsMinimumGapsInverseMap Q).blocks_card
    have h2 := Q.blocks_card
    omega
  rw [hcard]
    -- Now: Q.blockMaxima.sum - derivedMinima(Q.blockSizes).sum + Q.parts.card - n = Q.area
      -- Equivalently: Q.area + n = Q.blockMaxima.sum - derivedMinima(Q.blockSizes).sum + Q.parts.card
  have h := NC.area_plus_n_eq Q
  omega

/-! ## Key transport lemma 2: mingarc of inverse ∘ Phi = bounce -/

/-
The proof proceeds in four steps:
1. Define polyomino endpoint code (lowerTopColumnLabels, bounceRightLabels, etc.)
2. Show `(G (Phi P)).mingarcIntervals = P.bounceEndpointPairs`
3. Show `P.bounce = (greedyChain P.bounceEndpointPairs).map (fun (_, q) => N m n - q) |>.sum`
4. Combine: `mingarc(G(Phi P)) = bounce(P)`
-/

/-- Lower pre-north labels: label at the lower path's north step into height r+1.
    The r-th entry is `Lvert[r] + r`, where `Lvert[r]` is the x-coordinate
    of the lower north step from height r to r+1. -/
def Polyomino.lowerPreNorthLabels (P : Polyomino m n) : List ℕ :=
  P.lower.get_verticals.zipIdx.map (fun ⟨x, r⟩ ↦ x + r)

/-- For column x = 1, ..., m-1, this is the label after reaching column x
    and completing all lower vertical steps at that column. -/
def Polyomino.lowerTopColumnLabels (P : Polyomino m n) : List ℕ :=
  (List.range (m - 1)).map fun j ↦
    let x := j + 1
    x + (P.lower.get_verticals.filter (· ≤ x)).length

/-- Upper heights, excluding the final east step. -/
def Polyomino.upperHeightsExceptLast (P : Polyomino m n) : List ℕ :=
  P.upper.get_heights.take (m - 1)

/-- Lower label at height h (using getD for executability). -/
def Polyomino.lowerLabelAtHeightD (P : Polyomino m n) (h : ℕ) : ℕ :=
  P.lower.get_verticals.getD (h - 1) 0 + (h - 1)

/-- Right labels attached to upper columns x = 1, ..., m-1. -/
def Polyomino.bounceRightLabels (P : Polyomino m n) : List ℕ :=
  P.upperHeightsExceptLast.map fun h ↦ P.lowerLabelAtHeightD h

/-- The endpoint interval code for bounce. -/
def Polyomino.bounceEndpointPairs (P : Polyomino m n) : List (ℕ × ℕ) :=
  P.lowerTopColumnLabels.zip P.bounceRightLabels

/-! ### Key sub-lemmas for Phi_inverse_mingarc -/

/-- blockMaxima.toFinset = blockMaximaFinset -/
lemma NC.blockMaxima_toFinset_eq_blockMaximaFinset (P : NC n k) :
    P.blockMaxima.toFinset = P.blockMaximaFinset := by
  ext x
  simp only [List.mem_toFinset, blockMaxima, blockMaximaFinset, List.mem_map, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hBp : B ∈ P.parts := Finset.mem_sort _ |>.1 hB
    exact ⟨B, hBp, by
        unfold block_max
        simp [P.nonempty_of_mem_parts hBp]⟩
  · rintro ⟨B, hBp, rfl⟩
    have hBs : B ∈ P.sorted_blocks := Finset.mem_sort _ |>.2 hBp
    exact ⟨B, hBs, by
        unfold block_max
        simp [P.nonempty_of_mem_parts hBp]⟩

/-
The blockMaxima of Phi P are exactly the green counts of the lower path.
-/
lemma Phi_blockMaxima_eq_map_green_count (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (Phi P).blockMaxima = (List.range n).map (green_count P.lower) := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  apply Phi_maxima_eq_green_counts P hn

/-
The blockMaximaFinset of Phi P is the image of green_count over range n.
-/
lemma Phi_blockMaximaFinset_eq (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (Phi P).blockMaximaFinset = Finset.image (fun r ↦ green_count P.lower r) (Finset.range n) := by
  rw [← NC.blockMaxima_toFinset_eq_blockMaximaFinset]
  convert congr_arg _ (Phi_blockMaxima_eq_map_green_count P hn) using 1

/-
The block maxima finset of G(Phi P) equals the list-to-finset of Phi P's blockMaxima.
    Follows from `inverseMap_blockMaxima` and the definition of `blockMaximaFinset`.
-/
lemma Polyomino.inverseMap_blockMaximaFinset_eq (P : Polyomino m n) [NeZero m] :
    (maximaPacketsMinimumGapsInverseMap (Phi P)).blockMaximaFinset = (Phi P).blockMaximaFinset := by
  have hm : m > 0 :=
    Nat.pos_of_ne_zero
      (NeZero.ne m)
        -- Since the block maxima lists are equal, their finsets must also be equal.
  have h_block_maxima_finset :
    ∀ (P : NC (N m n) m),
      (P.maximaPacketsMinimumGapsInverseMap).blockMaximaFinset = P.blockMaximaFinset := by
    intro P
    have h_block_maxima_eq : (P.maximaPacketsMinimumGapsInverseMap).blockMaxima = P.blockMaxima :=
      by apply NC.inverseMap_blockMaxima
    convert congr_arg List.toFinset h_block_maxima_eq using 1
    · unfold blockMaximaFinset
      ext
      simp [blockMaxima]
      simp +decide [block_max, sorted_blocks]
      grind
    · ext
      simp [blockMaximaFinset, blockMaxima]
      constructor <;> rintro ⟨a, ha, rfl⟩ <;> use a <;> simp_all +decide [sorted_blocks]
      · exact dif_pos (by simpa using P.nonempty_of_mem_parts ha)
      · unfold block_max
        aesop
  exact h_block_maxima_finset _

/-
Pure list version: for a bool list l, the number of indices i < l.length
    where take(i+1).count_true ≤ r equals r + get_verticals_list(l)[r] for r < l.count_true.
-/
lemma countP_take_count_true_le_eq (l : List Bool) (r : ℕ) (hr : r < l.count true) :
    (List.range l.length).countP (fun i ↦ (l.take (i + 1)).count true ≤ r) =
      r + (get_verticals_list l)[r]! := by
  induction l generalizing r <;> simp_all +decide
  cases ‹Bool› <;> simp_all +decide [List.count]
  · simp_all +decide [List.range_succ_eq_map, get_verticals_list]
    rename_i k hk
    convert congr_arg (· + 1) (hk r hr) using 1
    cases h : (get_verticals_list k)[r]? <;> simp_all +decide [add_assoc]
    contrapose! h
    convert hr using 1
    have h_ind : ∀ (l : List Bool), (get_verticals_list l).length = List.countP (fun x ↦ x) l := by
      intro l
      induction l <;> simp_all +decide
      cases ‹Bool› <;> simp_all +decide [get_verticals_list]
    exact h_ind k
  · rcases r with (_ | r) <;> simp_all +decide [List.range_succ_eq_map]
    · unfold get_verticals_list
      aesop
    · rename_i k hk
      specialize hk r hr
      simp_all +decide [add_comm, add_assoc]
      convert congr_arg (· + 1) hk using 1 <;> ring!

/-
green_count(L, r) = r + get_verticals[r] for r < n.
-/
lemma green_count_eq_r_plus_vertical (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ)
    (hr : r < n) : green_count P.lower r = r + P.lower.get_verticals[r]! := by
  rw [green_count_eq_count_le]
  rw [PolyominoPath_get_verticals_eq_list]
  have h_count_true : (P.lower.steps).count true = n := by exact P.lower.count_north
  convert countP_take_count_true_le_eq P.lower.steps r (by linarith) using 1
  rw [show N m n = P.lower.steps.length - 1 from ?_]
  · cases h : P.lower.steps <;> simp_all +decide [List.range_succ]
  · have h_count_false : (P.lower.steps).count false = m := by exact P.lower.count_east
    have h_length :
      P.lower.steps.length = (P.lower.steps.count true) + (P.lower.steps.count false) := by grind
    unfold N
    omega

/-
lowerTopColumnLabels is strictly sorted.
-/
lemma Polyomino.lowerTopColumnLabels_sorted_strict (P : Polyomino m n) :
    P.lowerTopColumnLabels.Pairwise (· < ·) := by
  refine' List.pairwise_iff_get.mpr _
  intros i j hij
  simp [Polyomino.lowerTopColumnLabels]
  refine' add_lt_add_of_lt_of_le _ _
  · exact Nat.succ_lt_succ hij
  · have h_filter_subset :
      ∀ {l : List ℕ} {p q : ℕ → Bool},
        (∀ x, p x → q x) → (List.filter p l).length ≤ (List.filter q l).length := by
      intros l p q hpq
      induction' l with x l ih <;> simp_all +decide [List.filter_cons]
      grind
    grind

/-- lowerTopColumnLabels has length m - 1. -/
lemma Polyomino.lowerTopColumnLabels_length (P : Polyomino m n) :
    P.lowerTopColumnLabels.length = m - 1 := by simp [Polyomino.lowerTopColumnLabels]

/-
Each lowerTopColumnLabel is in [1, N m n].
-/
lemma Polyomino.lowerTopColumnLabels_mem_Icc (P : Polyomino m n) [NeZero m] (x : ℕ)
    (hx : x ∈ P.lowerTopColumnLabels) : x ∈ Finset.Icc 1 (N m n) := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold Polyomino.lowerTopColumnLabels at hx
  unfold N
  rcases m with (_ | m) <;> simp_all +arith +decide
  have h_get_verticals_length : P.lower.get_verticals.length = n := by
    have := P.lower.count_north
    simp_all +decide [PolyominoPath.get_verticals]
    convert this using 1
    have h_length_eq_count :
      ∀ (steps : List Bool) (y : ℕ) (acc : List ℕ),
        (PolyominoPath.get_verticals.aux y acc steps).length =
          acc.length + (steps.filter (· == true)).length := by
      intros steps y acc
      induction' steps with step steps ih generalizing y acc <;>
        simp +arith +decide [*, PolyominoPath.get_verticals.aux]
      cases step <;> simp +arith +decide [*, PolyominoPath.get_verticals.aux]
    convert h_length_eq_count P.lower.steps 0 [] using 1
    simp +decide [List.count]
    rw [List.countP_eq_length_filter]
  grind

/-
get_verticals_list is non-decreasing.
-/
lemma get_verticals_list_sorted (l : List Bool) : (get_verticals_list l).Pairwise (· ≤ ·) := by
  induction' l with b l ih
  · trivial
  · cases b <;> simp_all +decide [get_verticals_list]
    rw [List.pairwise_map]
    aesop

/-- get_verticals is non-decreasing. -/
lemma get_verticals_sorted (P : Polyomino m n) : P.lower.get_verticals.Pairwise (· ≤ ·) := by
  rw [PolyominoPath_get_verticals_eq_list]
  exact get_verticals_list_sorted _

/-
No lowerTopColumnLabel is a green_count value.
-/
lemma Polyomino.lowerTopColumnLabels_not_green_count (P : Polyomino m n) [NeZero m] (hn : n > 0)
    (x : ℕ) (hx : x ∈ P.lowerTopColumnLabels) :
    x ∉ Finset.image (fun r ↦ green_count P.lower r) (Finset.range n) := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  simp +zetaDelta at *
  intro r hr
  rw [green_count_eq_r_plus_vertical P hn r hr]
  by_cases h_case : P.lower.get_verticals[r]! ≤ j + 1
  · have h_filter_length : (List.filter (fun x ↦ x ≤ j + 1) P.lower.get_verticals).length ≥ r + 1 := by
      have h_filter_length :
        ∀ {l : List ℕ},
          List.Pairwise (· ≤ ·) l →
            ∀ r,
              r < l.length → l[r]! ≤ j + 1 → (List.filter (fun x ↦ x ≤ j + 1) l).length ≥ r + 1 := by
        intros l hl r hr h_case
        induction' r with r ih generalizing l <;> simp_all +decide
        · cases l <;> aesop
        · rcases l with (_ | ⟨x, l⟩) <;> simp_all +decide
          by_cases hx : x ≤ j + 1 <;> simp_all +decide
          exact absurd (hl.1 _ (show l[r] ∈ l from by simp)) (by linarith)
      exact h_filter_length (get_verticals_sorted P) r
          (by simpa [PolyominoPath.get_verticals_length] using hr) h_case
    linarith
  · have h_filter_length : (List.filter (fun x ↦ x ≤ j + 1) P.lower.get_verticals).length ≤ r := by
      have h_filter_length :
        ∀ {l : List ℕ},
          List.Pairwise (· ≤ ·) l →
            ∀ {x : ℕ},
              ∀ {r : ℕ}, r < l.length → x < l[r]! → (List.filter (fun y ↦ y ≤ x) l).length ≤ r := by
        intros l hl x r hr hx
        induction' r with r ih generalizing l x <;> simp_all +decide
        · rcases l with (_ | ⟨a, _ | ⟨b, l⟩⟩) <;> simp_all +decide [List.pairwise_cons]
          exact ⟨by linarith, fun y hy ↦ by linarith [hl.1.2 y hy]⟩
        · rcases l with (_ | ⟨y, l⟩) <;> simp_all +arith +decide
          grind
      exact h_filter_length (get_verticals_sorted P)
          (by linarith [PolyominoPath.get_verticals_length P.lower]) (not_le.mp h_case)
    linarith

/-
The complement finset has cardinality m - 1 when m > 0 and n > 0.
-/
lemma Phi_complement_card (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (Finset.Icc 1 (N m n) \ Finset.image (fun r ↦ green_count P.lower r) (Finset.range n)).card =
      m - 1 := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  have h_card_image : (Finset.image (fun r ↦ green_count P.lower r) (Finset.range n)).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun x hx y hy hxy ↦
      le_antisymm
        (not_lt.mp fun h ↦ by
          have := green_count_mono_lt P hn y x h (Finset.mem_range.mp hx)
          aesop)
        (not_lt.mp fun h ↦ by
          have := green_count_mono_lt P hn x y h (Finset.mem_range.mp hy)
          aesop)
  rw [Finset.card_sdiff]
  simp_all +decide
  rw [Finset.inter_eq_left.mpr]
  · unfold N
    omega
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have h_green_count_bounds : 1 ≤ green_count P.lower r ∧ green_count P.lower r ≤ N m n := by
      have := Phi_blockMaximaFinset_eq P hn
      have := blockMaximaFinset_subset_Icc (Phi P)
      simp_all +decide [Finset.subset_iff]
    exact Finset.mem_Icc.mpr h_green_count_bounds

/-
The left endpoints of G(Phi P) equal the lowerTopColumnLabels of P.
    The left endpoints are [1..N] \ blockMaxima, which are exactly the
    east-step completion labels of the lower path.
-/
lemma Polyomino.leftEndpoints_eq_lowerTopColumnLabels (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (maximaPacketsMinimumGapsInverseMap (Phi P)).leftEndpoints = P.lowerTopColumnLabels := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  apply Eq.symm
  exact (by
      have := @Polyomino.lowerTopColumnLabels_sorted_strict m n P
      have := @Polyomino.lowerTopColumnLabels_length m n P
      have := @Polyomino.lowerTopColumnLabels_mem_Icc m n P _
      have := @Polyomino.lowerTopColumnLabels_not_green_count m n P _ hn
      have := @Phi_complement_card m n P _ hn
      have h_eq :
        P.lowerTopColumnLabels.toFinset =
          (Finset.Icc 1 (N m n) \ Finset.image (fun r ↦ green_count P.lower r) (Finset.range n)) := by
        exact Finset.eq_of_subset_of_card_le (fun x hx ↦ by aesop) (by
              rw [this, List.toFinset_card_of_nodup (List.Pairwise.nodup ‹_›)]
              aesop)
      have h_eq :
        P.lowerTopColumnLabels =
          (Finset.Icc 1 (N m n) \
                Finset.image (fun r ↦ green_count P.lower r) (Finset.range n)).sort
            (· ≤ ·) := by
        rw [← h_eq, Finset.sort]
        simp +decide at *
        rw [List.dedup_eq_self.mpr]
        · rw [List.mergeSort_eq_self]
          exact List.Pairwise.imp_of_mem (fun x y h ↦ le_of_lt h) ‹_›
        · exact List.Pairwise.nodup ‹_›
      convert h_eq using 1
      unfold leftEndpoints
      rw [Polyomino.inverseMap_blockMaximaFinset_eq P, Phi_blockMaximaFinset_eq P hn])

/-! ### Helper lemmas for rightEndpoints = bounceRightLabels -/

/-
blockMaxima is strictly increasing, hence sorted and nodup.
    Since blockMaxima.toFinset = blockMaximaFinset, and orderedBlockMaxima
    is blockMaximaFinset.sort (· ≤ ·), they must be equal.
-/
lemma NC.orderedBlockMaxima_eq_blockMaxima (P : NC n k) : P.orderedBlockMaxima = P.blockMaxima := by
  -- Since `blockMaxima` is strictly increasing, it is already sorted and nodup.
  have h_blockMaxima_sorted_nodup : P.blockMaxima.Pairwise (· < ·) ∧ P.blockMaxima.Nodup := by
    have h_blockMaxima_sorted_nodup : P.blockMaxima.Pairwise (· < ·) := by
      exact List.isChain_iff_pairwise.mp (blockMaxima_strict_chain P)
    exact ⟨h_blockMaxima_sorted_nodup, List.Pairwise.nodup h_blockMaxima_sorted_nodup⟩
  have h_blockMaxima_eq_toFinset_sort : P.blockMaxima = P.blockMaxima.toFinset.sort (· ≤ ·) := by
    rw [Finset.sort]
    erw [Multiset.coe_sort]
    rw [List.dedup_eq_self.mpr h_blockMaxima_sorted_nodup.2]
    rw [List.mergeSort_eq_self]
    exact List.Pairwise.imp_of_mem (fun x y h ↦ le_of_lt h) h_blockMaxima_sorted_nodup.1
  exact h_blockMaxima_eq_toFinset_sort ▸ by
      rw [NC.blockMaxima_toFinset_eq_blockMaximaFinset]
      rfl

/-
blockMinima is strictly increasing (sortedness of blocksByMin).
-/
lemma NC.blockMinima_pairwise_lt (P : NC n k) : P.blockMinima.Pairwise (· < ·) := by
  have h_sorted : List.Pairwise (fun A B ↦ blockMin A ≤ blockMin B) P.blocksByMin := by
    have h_sorted :
      ∀ {l : List (Finset ℕ)},
        List.Pairwise (fun A B ↦ blockMin A ≤ blockMin B)
          (List.mergeSort l (fun A B ↦ blockMin A ≤ blockMin B)) := by
      intro l
      convert List.pairwise_mergeSort _ _ _ using 1
      · grind
      · grind
      · grind
    exact h_sorted
  have h_distinct : List.Nodup (P.blocksByMin.map blockMin) := by
    rw [List.nodup_map_iff_inj_on]
    · intros x hx y hy hxy
      apply Classical.byContradiction
      intro hxy_ne
      exact absurd
          (blockMin_injective P x y (by
              unfold blocksByMin at hx
              aesop)
            (by exact Finset.mem_toList.mp (List.mem_mergeSort.mp hy)) hxy_ne)
          (by aesop)
    · have h_distinct : List.Nodup (P.parts.toList) := by exact Finset.nodup_toList _
      convert List.Perm.nodup_iff (List.mergeSort_perm _ _) |>.2 h_distinct using 1
  have h_strict_mono :
    ∀ {l : List ℕ}, List.Pairwise (· ≤ ·) l → List.Nodup l → List.Pairwise (· < ·) l := by
    intros l hl_sorted hl_distinct
    induction' l with x l ih <;> simp_all +decide [List.pairwise_cons]
    exact fun y hy ↦ lt_of_le_of_ne (hl_sorted.1 y hy) fun h ↦ hl_distinct.1 <| h ▸ hy
  convert h_strict_mono _ h_distinct using 1
  rw [List.pairwise_map]
  aesop

/-
orderedBlockMinima = blockMinima (same argument as for maxima).
-/
lemma NC.orderedBlockMinima_eq_blockMinima (P : NC n k) : P.orderedBlockMinima = P.blockMinima := by
  have h_sorted : P.blockMinima.Pairwise (· < ·) := by apply NC.blockMinima_pairwise_lt
  unfold orderedBlockMinima
  have := List.Pairwise.nodup h_sorted
  rw [show P.blockMinimaFinset = P.blockMinima.toFinset from ?_]
  · convert sort_eq_of_sorted_nodup _ _ _ _
    · exact List.Pairwise.imp_of_mem (fun x y h ↦ le_of_lt h) h_sorted
    · assumption
  · -- By definition of `blockMinimaFinset`, it is equal to the Finset of `blockMinima`.
    simp [blockMinimaFinset]
    ext
    simp [blockMinima]
    simp +decide [blocksByMin, blockMin]
    grind

/-
All block sizes are positive.
-/
lemma NC.blockSizes_pos (P : NC n k) (c : ℕ) (hc : c ∈ P.blockSizes) : 0 < c := by
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hc
  unfold sorted_blocks at hB
  have := P.nonempty_of_mem_parts (by simpa using hB)
  aesop

/-
blockSizes sum to n.
-/
lemma NC.blockSizes_sum_eq (P : NC n k) : P.blockSizes.sum = n := by
  convert P.sum_card_parts_eq_n using 1
  have h_perm :
    List.Perm (List.map Finset.card P.sorted_blocks) (List.map Finset.card P.parts.toList) := by
    apply List.Perm.map
    rw [← Multiset.coe_eq_coe]
    unfold sorted_blocks
    aesop
  convert h_perm.sum_eq using 1
  simp +decide [Finset.sum_map_toList]

/-
blockMinima has the same toFinset as blockMinimaFinset.
-/
lemma NC.blockMinima_toFinset_eq_blockMinimaFinset (P : NC n k) :
    P.blockMinima.toFinset = P.blockMinimaFinset := by
  -- By definition of `blockMinima`, we know that its elements are the minima of the blocks in `P`.
  ext x
  simp [blockMinima, blockMinimaFinset]
  unfold blocksByMin blockMin
  aesop

/-
openerGapLoads of derivedMinima gives sizes.map (· - 1).
-/
lemma NC.openerGapLoads_derivedMinima_eq (sizes : List ℕ) (_hpos : ∀ c ∈ sizes, 0 < c) :
    openerGapLoads (derivedMinima sizes) (sizes.sum + 1) = sizes.map (· - 1) := by
  refine' List.ext_get _ _
  · unfold openerGapLoads derivedMinima
    simp +arith +decide
    omega
  · intro n hn hn'
    simp +decide [openerGapLoads, derivedMinima]
    rw [List.getElem_append]
    norm_num
    split_ifs <;> simp_all +decide [List.take_add_one]
    · grind
    · rw [show List.foldl (fun x1 x2 ↦ x1 + x2) 0 (List.take n sizes) = List.sum (List.take n sizes)
          from ?_, ← List.sum_take_add_sum_drop sizes n]
      · rw [List.drop_eq_getElem_cons]
        grind
        grind
      · rw [List.sum_eq_foldl]

/-
repeatByLoads distributes over map on the values list.
-/
lemma repeatByLoads_map_eq (cs : List ℕ) (nus : List ℕ) (f : ℕ → ℕ) :
    (repeatByLoads cs nus).map f = repeatByLoads (cs.map f) nus := by
  induction cs generalizing nus <;> cases nus <;> simp_all +decide [List.map]
  unfold repeatByLoads
  aesop

/-
lowerLabelAtHeightD (r+1) = green_count P.lower r for r < n.
-/
lemma Polyomino.lowerLabelAtHeightD_succ_eq_green_count (P : Polyomino m n) [NeZero m] (hn : n > 0)
    (r : ℕ) (hr : r < n) : P.lowerLabelAtHeightD (r + 1) = green_count P.lower r := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold Polyomino.lowerLabelAtHeightD
  convert green_count_eq_r_plus_vertical P hn r hr |> Eq.symm using 1
  simp +arith +decide [add_comm]

/-
upperHeightsExceptLast.map lowerLabelAtHeightD equals
    repeatByLoads greenCounts (Phi blockSizes - 1).
-/
lemma Polyomino.bounceRightLabels_eq_repeatByLoads (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.bounceRightLabels =
      repeatByLoads ((List.range n).map (green_count P.lower)) ((Phi P).blockSizes.map (· - 1)) := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  have h_upperHeightsEq :
    (List.range n).map (fun r ↦ green_count P.lower r) = (Phi P).blockMaxima := by
    exact Phi_blockMaxima_eq_map_green_count P hn ▸ rfl
  unfold Polyomino.bounceRightLabels Polyomino.upperHeightsExceptLast
  have h_polyomino_upper_heights :
    P.upper.get_heights =
      (List.range n).flatMap (fun r ↦ List.replicate ((Phi P).blockSizes[r]! - 1) (r + 1)) ++ [n] := by
    have h_polyomino_upper_steps :
      P.upper.steps =
        ((Phi_blocks_list P).map (fun l ↦ true :: List.replicate (l.length - 1) false)).flatten ++
          [false] :=
      by convert blocks_steps_flatten_eq_upper P hn |> Eq.symm using 1
    have h_polyomino_upper_heights :
      ∀ (blocks : List (List ℕ)),
        P.upper.steps =
            (blocks.map (fun l ↦ true :: List.replicate (l.length - 1) false)).flatten ++ [false] →
          P.upper.get_heights =
            (List.range blocks.length).flatMap
                (fun r ↦ List.replicate (blocks[r]!.length - 1) (r + 1)) ++
              [blocks.length] := by
      intros blocks h_blocks
      have h_polyomino_upper_heights :
        ∀ (y : ℕ) (acc : List ℕ) (blocks : List (List ℕ)),
          PolyominoPath.get_heights.aux y acc
              ((blocks.map (fun l ↦ true :: List.replicate (l.length - 1) false)).flatten ++
                [false]) =
            acc.reverse ++
                (List.range blocks.length).flatMap
                  (fun r ↦ List.replicate (blocks[r]!.length - 1) (y + r + 1)) ++
              [y + blocks.length] := by
        intros y acc blocks
        induction' blocks with blocks ih generalizing y acc <;>
          simp_all +decide [List.range_succ_eq_map]
        · simp +decide [PolyominoPath.get_heights.aux]
        · have h_polyomino_upper_heights :
            ∀ (y : ℕ) (acc : List ℕ) (k : ℕ),
              PolyominoPath.get_heights.aux y acc
                  (List.replicate k false ++
                    ((List.map (fun l ↦ true :: List.replicate (l.length - 1) false) ih).flatten ++
                      [false])) =
                acc.reverse ++ List.replicate k (y) ++
                  PolyominoPath.get_heights.aux y []
                    ((List.map (fun l ↦ true :: List.replicate (l.length - 1) false) ih).flatten ++
                      [false]) := by
            intros y acc k
            induction' k with k ih generalizing y acc <;> simp_all +decide [List.replicate]
            convert ih y (y :: acc) using 1
            simp +decide [List.reverse_cons]
          convert h_polyomino_upper_heights (y + 1) acc (blocks.length - 1) using 1
          simp_all +decide [List.flatMap]
          exact ⟨by
              congr
              ext
              simp +decide [add_comm, add_left_comm, add_assoc], by ring⟩
      convert h_polyomino_upper_heights 0 [] blocks using 1
      · exact h_blocks ▸ rfl
      · norm_num
    convert h_polyomino_upper_heights (Phi_blocks_list P) h_polyomino_upper_steps using 1
    rw [Phi_blocks_list_length]
    rw [show (Phi P).blockSizes = (Phi_blocks_list P).map List.length from ?_]
    · simp +decide
      congr! 2
      cases h : (Phi_blocks_list P)[‹_›]? <;> aesop
    · unfold blockSizes
      rw [Phi_blocks_list_is_sorted_blocks P hn]
      simp +zetaDelta at *
      intro a ha
      rw [List.mem_iff_get] at ha
      obtain ⟨i, hi⟩ := ha
      simp_all +decide
      rw [← hi, List.toFinset_card_of_nodup]
      convert Phi_blocks_list_each_nodup P i (by simpa [Phi_blocks_list_length] using i.2) using 1
      grind
  have h_bounceRightLabels_eq :
    List.take (m - 1) P.upper.get_heights =
      List.flatMap (fun r ↦ List.replicate ((Phi P).blockSizes[r]! - 1) (r + 1)) (List.range n) := by
    rw [h_polyomino_upper_heights]
    have h_length :
      (List.range n).flatMap (fun r ↦ List.replicate ((Phi P).blockSizes[r]! - 1) (r + 1)) =
        P.upper.get_heights.take (P.upper.get_heights.length - 1) :=
      by aesop
    rw [h_length]
    have h_length : P.upper.get_heights.length = m := by
      have h_length :
        ∀ (steps : List Bool) (y : ℕ) (acc : List ℕ),
          (PolyominoPath.get_heights.aux y acc steps).length = steps.count false + acc.length := by
        intros steps y acc
        induction' steps with step steps ih generalizing y acc <;> simp +arith +decide [*]
        · simp [PolyominoPath.get_heights.aux]
        · cases step <;> simp +arith +decide [*, PolyominoPath.get_heights.aux]
      exact h_length _ _ _ ▸ by simp +decide [P.upper.count_east]
    grind
  have h_bounceRightLabels_eq :
    List.map (fun h ↦ P.lowerLabelAtHeightD h)
        (List.flatMap (fun r ↦ List.replicate ((Phi P).blockSizes[r]! - 1) (r + 1))
          (List.range n)) =
      List.flatMap
        (fun r ↦ List.replicate ((Phi P).blockSizes[r]! - 1) (P.lowerLabelAtHeightD (r + 1)))
        (List.range n) :=
    by induction (List.range n) <;> aesop
  convert h_bounceRightLabels_eq using 1
  · congr
  · have h_bounceRightLabels_eq :
      List.map (fun r ↦ P.lowerLabelAtHeightD (r + 1)) (List.range n) =
        List.map (fun r ↦ green_count P.lower r) (List.range n) := by
      exact List.map_congr_left fun x hx ↦ by
          rw [Polyomino.lowerLabelAtHeightD_succ_eq_green_count P hn x (List.mem_range.mp hx)]
    rw [← h_bounceRightLabels_eq]
    have h_bounceRightLabels_eq :
      ∀ (cs : List ℕ) (nus : List ℕ),
        List.length cs = List.length nus →
          repeatByLoads cs nus =
            List.flatMap (fun (i : ℕ) ↦ List.replicate (nus[i]!) (cs[i]!))
              (List.range (List.length cs)) := by
      intros cs nus h_len
      induction' cs with c cs ih generalizing nus
      · cases nus <;> trivial
      · rcases nus with (_ | ⟨nu, nus⟩) <;> simp +arith +decide [List.range_succ_eq_map] at h_len ⊢
        convert congr_arg (fun x ↦ List.replicate nu c ++ x) (ih nus h_len) using 1
        simp +decide [List.flatMap]
        congr! 2
    rw [h_bounceRightLabels_eq] <;> norm_num
    · refine' List.flatMap_congr fun i hi ↦ _
      cases h : (Phi P).blockSizes[i]? <;> aesop
    · simp +decide [blockSizes]
      rw [NC.sorted_blocks_length]
      unfold N
      omega

/-- The right endpoints of G(Phi P) equal the bounceRightLabels of P.
    The right endpoints are block maxima repeated by gap loads, which
    match the bounce transition labels. -/
lemma Polyomino.rightEndpoints_eq_bounceRightLabels (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (maximaPacketsMinimumGapsInverseMap (Phi P)).rightEndpoints = P.bounceRightLabels := by
  have hm : m > 0 :=
    Nat.pos_of_ne_zero
      (NeZero.ne m)
        -- Rewrite rightEndpoints using orderedBlock = block lemmas
  simp only [rightEndpoints]
  rw [NC.orderedBlockMaxima_eq_blockMaxima, NC.orderedBlockMinima_eq_blockMinima]
    -- Use inverse map preserves block maxima/minima
  rw [NC.inverseMap_blockMaxima, NC.inverseMap_blockMinima]
    -- Rewrite N m n + 1 as blockSizes.sum + 1
  have h_sum : (Phi P).blockSizes.sum = N m n := NC.blockSizes_sum_eq (Phi P)
  rw [show N m n + 1 = (Phi P).blockSizes.sum + 1 from by omega]
    -- Rewrite openerGapLoads of derivedMinima
  rw [NC.openerGapLoads_derivedMinima_eq _ (NC.blockSizes_pos (Phi P))]
    -- Now: repeatByLoads (Phi P).blockMaxima (blockSizes.map (· - 1)) = bounceRightLabels
  rw [Phi_blockMaxima_eq_map_green_count P hn]
  exact (Polyomino.bounceRightLabels_eq_repeatByLoads P hn).symm

/-- The mingarcIntervals of G(Phi P) equal the bounceEndpointPairs of P.
    Follows from the left and right endpoint lemmas. -/
lemma Polyomino.bounceEndpointPairs_eq_mingarcIntervals (P : Polyomino m n) [NeZero m]
    (hn : n > 0) :
    P.bounceEndpointPairs = (maximaPacketsMinimumGapsInverseMap (Phi P)).mingarcIntervals := by
  simp only [Polyomino.bounceEndpointPairs, mingarcIntervals_eq]
  rw [P.leftEndpoints_eq_lowerTopColumnLabels hn, P.rightEndpoints_eq_bounceRightLabels hn]

/-
For a valid polyomino with m > 0, n > 0, the upper path starts with N
    (first height ≥ 1).
-/
lemma Polyomino.upper_first_height_pos (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.upper.get_heights.getD 0 0 ≥ 1 := by
  have := P.upper_above_lower
  have := P.touch_only_at_ends
  rcases m with (_ | m) <;> rcases n with (_ | n) <;> simp_all +decide [PolyominoPath.areaUnder]
  have h_upper_start : P.upper.steps.head? = some true := by grind +suggestions
  have h_upper_height_first :
    P.upper.get_heights = PolyominoPath.get_heights.aux 1 [] (P.upper.steps.tail) := by
    unfold PolyominoPath.get_heights
    cases h : P.upper.steps <;> aesop
  have h_upper_height_first :
    ∀ (y : ℕ) (acc : List ℕ) (bs : List Bool),
      y > 0 →
        acc = [] →
          PolyominoPath.get_heights.aux y acc bs ≠ [] →
            (PolyominoPath.get_heights.aux y acc bs)[0]! ≥ y := by
    intros y acc bs hy hacc hnonempty
    induction' bs with b bs ih generalizing y acc
    · cases acc <;> trivial
    · cases b <;> simp_all +decide [PolyominoPath.get_heights.aux]
      · have h_upper_height_first :
          ∀ (y : ℕ) (acc : List ℕ) (bs : List Bool),
            y > 0 →
              acc ≠ [] →
                PolyominoPath.get_heights.aux y acc bs =
                  acc.reverse ++ PolyominoPath.get_heights.aux y [] bs := by
          intros y acc bs hy hacc
          induction' bs with b bs ih generalizing y acc <;>
            simp_all +decide [PolyominoPath.get_heights.aux]
          cases b <;> simp_all +decide [PolyominoPath.get_heights.aux]
        grind
      · exact le_trans (by linarith) (ih _ (Nat.succ_pos _) hnonempty)
  grind +suggestions

/-
For a valid polyomino with m > 0, n > 0, the lower path starts with E
    (first vertical ≥ 1).
-/
lemma Polyomino.lower_first_vertical_pos (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.lower.get_verticals.getD 0 0 ≥ 1 := by
  have h_lower_starts_with_E : P.lower.steps[0]? = some false := by
    have h_lower_first_step : P.lower.steps.head? = some false := by
      -- Apply the lemma that states the lower path starts with an East step.
      apply lower_starts_with_east P hn
    cases h : P.lower.steps <;> aesop
  cases h : P.lower.steps <;> simp_all +decide [PolyominoPath.get_verticals]
  rename_i k hk
  induction hk using List.reverseRecOn <;> simp_all +decide [PolyominoPath.get_verticals.aux]
  · have := P.lower.count_north
    have := P.lower.count_east
    simp_all +decide
  · have h_aux :
      ∀ (x : ℕ) (acc : List ℕ) (l : List Bool),
        PolyominoPath.get_verticals.aux x acc l =
          acc.reverse ++ PolyominoPath.get_verticals.aux x [] l := by
      intros x acc l
      induction' l with l ih generalizing x acc
      · simp [PolyominoPath.get_verticals.aux]
      · cases l <;> simp +decide [PolyominoPath.get_verticals.aux]
        · solve_by_elim
        · grind
    have h_aux :
      ∀ (x : ℕ) (l : List Bool),
        PolyominoPath.get_verticals.aux x [] l =
          List.map (fun i ↦ x + (l.take i).count false)
            (List.filter (fun i ↦ l.getD i false) (List.range l.length)) := by
      intros x l
      induction' l with l ih generalizing x <;> simp +decide [PolyominoPath.get_verticals.aux]
      cases l <;> simp +decide [List.range_succ_eq_map]
      · convert ‹∀ x : ℕ,
                PolyominoPath.get_verticals.aux x [] ih =
                  List.map (fun i ↦ x + List.count false (List.take i ih))
                    (List.filter (fun i ↦ ih.getD i false) (List.range ih.length))›
            (x + 1) using 1
        rw [List.filter_map]
        simp +decide
        ring_nf
        exact List.map_congr_left fun i hi ↦ by simp +decide [add_comm, add_left_comm, List.take]
      · simp +decide [List.filter_map, PolyominoPath.get_verticals.aux]
        convert congr_arg (fun l ↦ x :: l)
            (‹∀ x : ℕ,
                  PolyominoPath.get_verticals.aux x [] ih =
                    List.map (fun i ↦ x + List.count false (List.take i ih))
                      (List.filter (fun i ↦ ih.getD i false) (List.range ih.length))›
              x) using 1
        grind
    rw [h_aux]
    cases h :
        List.filter (fun i ↦ (‹_› ++ [‹_›]).getD i false) (List.range (‹_› ++ [‹_›]).length) <;>
      simp +decide
    have := P.lower.count_north
    simp_all +decide [List.count]
    split_ifs at this <;> simp_all +decide [List.countP_eq_length_filter]
    · specialize h (List.length ‹_›)
      simp_all +decide [List.getElem_append_right]
    · grind

/-- Unweighted sum of remaining-distances along the bounce trajectory.
    Same recursive structure as `bounce'.loop` but unweighted. -/
def Polyomino.bounceSumRD (P : Polyomino m n) (x y fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if x ≥ m ∧ y ≥ n then 0
    else
      let next_y := if x > 0 ∧ x - 1 < m then P.upper.get_heights.getD (x - 1) 0 else y
      let next_x :=
        if next_y > 0 ∧ next_y - 1 < n then P.lower.get_verticals.getD (next_y - 1) 0 else x
      if next_x = x ∧ next_y = y then 0
      else (m + n - next_x - next_y) + P.bounceSumRD next_x next_y fuel

/-
The accumulator in `bounce'.loop` is additive: the result with accumulator `acc`
    equals `acc` plus the result with accumulator `0`.
-/
lemma Polyomino.bounce'_loop_acc_add (uh lv : List ℕ) (x y k acc fuel : ℕ) :
    @Polyomino.bounce'.loop m n uh lv x y k acc fuel =
      acc + @Polyomino.bounce'.loop m n uh lv x y k 0 fuel := by
  induction' fuel with fuel ih generalizing x y k acc <;> simp +decide [bounce'.loop]
  grind

/-
If the height at column i is h, then (i+1, h) is a vertex of the path.
-/
lemma PolyominoPath.height_implies_vertex (p : PolyominoPath m n) (i : ℕ) (hi : i < m) :
    (i + 1, p.get_heights.getD i 0) ∈ p.vertices := by
  convert PolyominoPath.get_heights_length p
  constructor
  · intro
    exact PolyominoPath.get_heights_length p
  · have h_vertices :
      ∀ (steps : List Bool) (x y : ℕ),
        PolyominoPath.vertices.aux x y steps =
          List.map
            (fun i ↦
              if i = 0 then (x, y)
              else (x + (List.take i steps).count false, y + (List.take i steps).count true))
            (List.range (steps.length + 1)) := by
      intros steps x y
      induction' steps with b steps ih generalizing x y <;>
        simp_all +decide [List.range_succ_eq_map]
      · rfl
      · cases b <;> simp_all +decide [vertices.aux]
        · exact fun a ha ↦ by ring
        · exact fun a ha ↦ by ring
    have h_heights :
      ∀ (steps : List Bool) (y : ℕ) (acc : List ℕ),
        PolyominoPath.get_heights.aux y acc steps =
          acc.reverse ++
            List.map (fun i ↦ y + (List.take (i + 1) steps).count true)
              (List.filter (fun i ↦ steps[i]! = false) (List.range steps.length)) := by
      intros steps y acc
      induction' steps with b steps ih generalizing y acc <;>
        simp_all +decide [List.range_succ_eq_map]
      · rfl
      · cases b <;> simp_all +decide
        · convert ih y (y :: acc) using 1
          rw [List.filter_map]
          aesop
        · convert ih (y + 1) acc using 1
          simp +decide [List.filter_map]
          exact List.map_congr_left fun x hx ↦ by simp +decide [add_comm, add_assoc]
    unfold PolyominoPath.get_heights PolyominoPath.vertices
    simp_all +decide [List.range_succ_eq_map]
    intro h
    refine'
      ⟨(List.filter (fun i ↦ !p.steps[i]?.getD false) (List.range p.steps.length))[i]!, _, _, _⟩
    · grind
    · have h_count_false :
        ∀ (l : List Bool) (i : ℕ),
          i < List.length (List.filter (fun j ↦ !l[j]?.getD false) (List.range l.length)) →
            List.count false
                (List.take ((List.filter (fun j ↦ !l[j]?.getD false) (List.range l.length))[i]! + 1)
                  l) =
              i + 1 := by
        intros l i hi
        induction' l with hd tl ih generalizing i <;> simp_all +decide [List.range_succ_eq_map]
        rcases i with (_ | i) <;> simp_all +decide [List.filter_cons]
        · cases hd <;> simp_all +decide
          convert ih 0 _ using 1
          all_goals norm_num [List.range_succ_eq_map] at *
          all_goals norm_num [List.filter_map, List.range_succ_eq_map] at *
          congr! 2
          exact hi
        · split_ifs at hi ⊢ <;> simp_all +decide [List.filter_map]
          · convert ih i hi using 1
          · convert ih (i + 1) _ using 1
      exact h_count_false _ _ (by linarith)
    · grind

/-
If the vertical at height j is v, then (v, j+1) is a vertex of the path.
-/
lemma PolyominoPath.vertical_implies_vertex (p : PolyominoPath m n) (j : ℕ) (hj : j < n) :
    (p.get_verticals.getD j 0, j + 1) ∈ p.vertices := by
  have h_vertical_vertex :
    ∀ (steps : List Bool) (x y j : ℕ),
      j < steps.count true →
        (let ver := (PolyominoPath.get_verticals.aux x [] steps).getD j 0;
          (ver, y + j + 1)) ∈
          PolyominoPath.vertices.aux x y steps := by
    intros steps x y j hj
    induction' steps with step steps ih generalizing x y j <;> simp_all +decide [List.count_cons]
    cases step <;> simp_all +decide [List.count]
    · exact List.mem_of_mem_tail
          (ih (if false = true then x else x + 1) (if false = true then y + 1 else y) j hj)
    · rcases j with (_ | j) <;> simp_all +decide [vertices.aux]
      · cases steps <;> simp_all +decide [get_verticals.aux, vertices.aux]
        have h_first :
          ∀ (steps : List Bool) (x : ℕ) (acc : List ℕ),
            acc ≠ [] → (get_verticals.aux x acc steps)[0]?.getD 0 = acc.getLast! := by
          intros steps x acc hacc
          induction' steps with b steps ih generalizing x acc <;>
            simp_all +decide [get_verticals.aux]
          · induction acc using List.reverseRecOn <;> aesop
          · cases b <;> simp_all +decide [get_verticals.aux]
            cases acc <;> trivial
        aesop
      · specialize ih x (y + 1) j hj
        simp_all +decide [get_verticals.aux]
        have h_eq :
          ∀ (steps : List Bool) (x : ℕ) (acc : List ℕ),
            acc ≠ [] →
              get_verticals.aux x acc steps = acc.reverse ++ get_verticals.aux x [] steps := by
          intros steps x acc hacc
          induction' steps with b steps ih generalizing x acc <;>
            simp_all +decide [get_verticals.aux]
          cases b <;> simp_all +decide [get_verticals.aux]
        grind
  convert h_vertical_vertex p.steps 0 0 j _ using 1
  aesop
  exact hj.trans_le (by simp +decide [p.count_north])

/-
At any non-terminal reachable position, the bounce is not stuck.
    Uses touch_only_at_ends to rule out both paths sharing an interior vertex.
-/
lemma Polyomino.bounce_not_stuck (P : Polyomino m n) [NeZero m] (hn : n > 0) (x y : ℕ) (hx1 : 1 ≤ x)
    (hxm : x ≤ m) (hyn : y ≤ n) (hterm : ¬(x ≥ m ∧ y ≥ n))
    (_hy_reach : y ≤ P.upper.get_heights.getD (x - 1) 0)
    (hx_reach : (y = 0 ∧ x = 1) ∨ x ≤ P.lower.get_verticals.getD (y - 1) 0) :
    let next_y := P.upper.get_heights.getD (x - 1) 0
    let next_x :=
      if next_y > 0 ∧ next_y - 1 < n then P.lower.get_verticals.getD (next_y - 1) 0 else x
    ¬(next_x = x ∧ next_y = y) := by
  contrapose! hterm
  have := P.upper_first_height_pos hn
  simp_all +decide
  by_cases hy : y = 0 <;> simp_all +decide
  · rcases x with (_ | _ | x) <;> simp_all +decide
    have h_contradiction :
      ∀ i j, i ≤ j → j < m → P.upper.get_heights.getD i 0 ≤ P.upper.get_heights.getD j 0 := by
      intros i j hij hjm
      exact PolyominoPath.get_heights_mono P.upper i j hij hjm
    specialize h_contradiction 0 (x + 1)
    aesop
  · have h_upper_vertex : (x, y) ∈ P.upper.vertices := by
      convert PolyominoPath.height_implies_vertex P.upper (x - 1) _ using 1
      · cases x <;> aesop
      · omega
    have h_lower_vertex : (x, y) ∈ P.lower.vertices := by
      convert PolyominoPath.vertical_implies_vertex P.lower (y - 1) _ using 1
      · grind
      · exact lt_of_lt_of_le (Nat.pred_lt hy) hyn
    have h_inter : (x, y) ∈ P.upper.vertices ∩ P.lower.vertices := by grind
    have h_inter_eq : (x, y) = (0, 0) ∨ (x, y) = (m, n) := by
      have := P.touch_only_at_ends
      simp_all +decide
    aesop

/-
Along the bounce trajectory, coordinates are monotone and bounded.
    next_y ≥ y, next_x ≥ x, next_y ≤ n, next_x ≤ m, next_x ≥ 1.
-/
lemma Polyomino.bounce_mono_bounds (P : Polyomino m n) [NeZero m] (hn : n > 0) (x y : ℕ)
    (hx1 : 1 ≤ x) (hxm : x ≤ m) (hyn : y ≤ n) (hterm : ¬(x ≥ m ∧ y ≥ n))
    (hy_reach : y ≤ P.upper.get_heights.getD (x - 1) 0)
    (hx_reach : (y = 0 ∧ x = 1) ∨ x ≤ P.lower.get_verticals.getD (y - 1) 0) :
    let next_y := P.upper.get_heights.getD (x - 1) 0
    let next_x :=
      if next_y > 0 ∧ next_y - 1 < n then P.lower.get_verticals.getD (next_y - 1) 0 else x
    next_y ≥ y ∧ next_x ≥ x ∧ next_y ≤ n ∧ next_x ≤ m ∧ 1 ≤ next_x := by
  refine' ⟨hy_reach, _, _, _, _⟩
  · split_ifs <;> simp_all +decide
    rcases hx_reach with (⟨rfl, rfl⟩ | hx_reach)
    · have h_lower_first_vertical_pos :
        ∀ (i : ℕ) (hi : i < n), 1 ≤ P.lower.get_verticals.getD i 0 := by
        intros i hi
        have h_lower_first_vertical_pos :
          ∀ (j : ℕ) (hj : j < n), P.lower.get_verticals.getD j 0 ≥ P.lower.get_verticals.getD 0 0 := by
          intros j hj
          apply_rules [PolyominoPath.get_verticals_mono]
          bv_omega
        exact le_trans (by linarith [Polyomino.lower_first_vertical_pos P hn])
            (h_lower_first_vertical_pos i hi)
      grind
    · refine' le_trans hx_reach _
      apply PolyominoPath.get_verticals_mono
      · omega
      · linarith
  · exact
      PolyominoPath.get_heights_le P.upper _ (Nat.lt_of_lt_of_le (Nat.sub_lt hx1 zero_lt_one) hxm)
  · split_ifs
    · apply PolyominoPath.get_verticals_le
      tauto
    · linarith
  · split_ifs <;> simp_all +decide
    convert P.lower_first_vertical_pos hn |> le_trans <|
        PolyominoPath.get_verticals_mono P.lower _ _ _ _ using 1
    · exact Nat.zero_le _
    · tauto

/-
The trajectory invariants are preserved across a bounce step.
-/
lemma Polyomino.bounce_invariants_preserved (P : Polyomino m n) [NeZero m] (hn : n > 0) (x y : ℕ)
    (hx1 : 1 ≤ x) (hxm : x ≤ m) (hyn : y ≤ n) (hterm : ¬(x ≥ m ∧ y ≥ n))
    (hy_reach : y ≤ P.upper.get_heights.getD (x - 1) 0)
    (hx_reach : (y = 0 ∧ x = 1) ∨ x ≤ P.lower.get_verticals.getD (y - 1) 0) :
    let next_y := P.upper.get_heights.getD (x - 1) 0
    let next_x :=
      if next_y > 0 ∧ next_y - 1 < n then P.lower.get_verticals.getD (next_y - 1) 0 else x
    (next_y ≤ P.upper.get_heights.getD (next_x - 1) 0) ∧
      ((next_y = 0 ∧ next_x = 1) ∨ next_x ≤ P.lower.get_verticals.getD (next_y - 1) 0) := by
  by_cases hnext_y : P.upper.get_heights.getD (x - 1) 0 > 0 <;>
      by_cases hnext_y_lt_n : P.upper.get_heights.getD (x - 1) 0 - 1 < n <;>
    simp +decide
  · have := Polyomino.bounce_mono_bounds P hn x y hx1 hxm hyn hterm hy_reach hx_reach
    simp_all +decide
    convert PolyominoPath.get_heights_mono _ _ _ _ _ using 1
    · omega
    · omega
  · exact absurd hnext_y_lt_n (by
          have := Polyomino.upper_first_height_pos P hn
          have := PolyominoPath.get_heights_le P.upper (x - 1) (by omega)
          omega)
  · grind
  · omega

set_option maxHeartbeats 800000 in
/-
Generalized Abel identity for the bounce loop along the trajectory.
    Requires trajectory invariants:
    - `hy_reach`: current y is ≤ next upper height (ensures next_y ≥ y)
    - `hx_reach`: current x is ≤ current lower vertical (ensures next_x ≥ x)
    These hold at (1, 0) and are preserved by each bounce step.
-/
lemma Polyomino.bounceLoop_abel_gen (P : Polyomino m n) [NeZero m] (hn : n > 0) (x y k fuel : ℕ)
    (hx1 : 1 ≤ x) (hxm : x ≤ m) (hyn : y ≤ n) (hy_reach : y ≤ P.upper.get_heights.getD (x - 1) 0)
    (hx_reach : (y = 0 ∧ x = 1) ∨ x ≤ P.lower.get_verticals.getD (y - 1) 0)
    (hfuel : fuel ≥ m + n - x - y) :
    @Polyomino.bounce'.loop m n P.upper.get_heights P.lower.get_verticals x y k 0 fuel =
      k * (m + n - x - y) + P.bounceSumRD x y fuel := by
  induction' fuel with fuel ih generalizing x y k
  · unfold bounce'.loop Polyomino.bounceSumRD
    norm_num
    omega
  · by_cases hterm : x ≥ m ∧ y ≥ n
    · unfold bounce'.loop
      simp +decide [hterm]
      unfold Polyomino.bounceSumRD
      simp +decide [show x = m by linarith, show y = n by linarith]
    · -- Since x ≥ 1 and x ≤ m, we have x > 0 ∧ x - 1 < m, so:
      obtain ⟨next_y, next_x, h_next_y, h_next_x⟩ :
        ∃ next_y next_x,
          next_y = P.upper.get_heights.getD (x - 1) 0 ∧
            next_x =
              if next_y > 0 ∧ next_y - 1 < n then P.lower.get_verticals.getD (next_y - 1) 0
              else x :=
        by exact ⟨_, _, rfl, rfl⟩
      have h_next_y_ge_y : next_y ≥ y := by grind
      have h_next_x_ge_x : next_x ≥ x := by
        have := Polyomino.bounce_mono_bounds P hn x y hx1 hxm hyn hterm hy_reach hx_reach
        aesop
      have h_next_y_le_n : next_y ≤ n := by
        exact h_next_y.symm ▸ PolyominoPath.get_heights_le P.upper _ (by omega)
      have h_next_x_le_m : next_x ≤ m := by
        have := Polyomino.bounce_mono_bounds P hn x y hx1 hxm hyn hterm hy_reach hx_reach
        aesop
      have h_next_x_ge_1 : 1 ≤ next_x := by grind +qlia
      have h_next_not_stuck : ¬(next_x = x ∧ next_y = y) := by
        apply Polyomino.bounce_not_stuck P hn x y hx1 hxm hyn hterm hy_reach hx_reach |> fun h ↦ by
            aesop
      have h_next_invariants :
        next_y ≤ P.upper.get_heights.getD (next_x - 1) 0 ∧
          (next_y = 0 ∧ next_x = 1 ∨ next_x ≤ P.lower.get_verticals.getD (next_y - 1) 0) := by
        apply Polyomino.bounce_invariants_preserved P hn x y hx1 hxm hyn hterm hy_reach hx_reach |>
            fun h ↦ by grind
      have h_next_fuel : fuel ≥ m + n - next_x - next_y := by omega
      convert congr_arg (fun z ↦ (next_y - y) * k + (next_x - x) * k + z)
          (ih next_x next_y (k + 1) h_next_x_ge_1 h_next_x_le_m h_next_y_le_n h_next_invariants.1
            h_next_invariants.2 h_next_fuel) using 1
      · rw [bounce'.loop]
        rw [if_neg hterm]
        rw [if_neg]
        · rw [bounce'_loop_acc_add]
          grind
        · grind
      · rw [show
            P.bounceSumRD x y (fuel + 1) =
              (m + n - next_x - next_y) + P.bounceSumRD next_x next_y fuel
            from ?_]
        · zify
          grind +revert
        · rw [Polyomino.bounceSumRD]
          grind +splitImp

/-- bounce' = N + bounceSumRD, i.e. the weighted bounce loop equals
    the total displacement plus the unweighted remaining-distance sum.
    This is an Abel-summation identity. -/
lemma Polyomino.bounce'_eq_N_plus_bsrd (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.bounce' = N m n + P.bounceSumRD 1 0 (m + n + 2) := by
  unfold Polyomino.bounce'
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [show ¬(m = 0 ∨ n = 0) from by omega, ↓reduceIte]
  rw [Polyomino.bounce'_loop_acc_add]
  rw [P.bounceLoop_abel_gen hn 1 0 1 (m + n + 2) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨rfl, rfl⟩) (by omega)]
  unfold N
  omega

/-! ### Helper lemmas for greedySum_eq_bsrd -/

/-
greedyChainAux skips entries whose left endpoint is below threshold.
-/
lemma NC.greedyChainAux_skip (threshold : ℕ) (l r : ℕ) (rest : List (ℕ × ℕ)) (h : l < threshold) :
    greedyChainAux threshold ((l, r) :: rest) = greedyChainAux threshold rest := by
  exact if_neg h.not_ge

/-
greedyChainAux selects an entry whose left endpoint meets the threshold.
-/
lemma NC.greedyChainAux_select (threshold : ℕ) (l r : ℕ) (rest : List (ℕ × ℕ)) (h : l ≥ threshold) :
    greedyChainAux threshold ((l, r) :: rest) = (l, r) :: greedyChainAux r rest := by exact if_pos h

/-
Length of bounceEndpointPairs is min(lowerTopColumnLabels.length, bounceRightLabels.length).
-/
lemma Polyomino.bounceEndpointPairs_length (P : Polyomino m n) :
    P.bounceEndpointPairs.length = min (m - 1) (m - 1) := by
  unfold Polyomino.bounceEndpointPairs Polyomino.bounceRightLabels Polyomino.upperHeightsExceptLast
    Polyomino.lowerTopColumnLabels
  simp +arith +decide [PolyominoPath.get_heights_length]

/-
The i-th entry of bounceEndpointPairs (for i < m-1) has:
    fst = (i+1) + (P.lower.get_verticals.filter (· ≤ i+1)).length
    snd = P.lower.get_verticals.getD (P.upper.get_heights.getD i 0 - 1) 0 +
          (P.upper.get_heights.getD i 0 - 1)
-/
lemma Polyomino.bounceEndpointPairs_getD (P : Polyomino m n) (i : ℕ) (hi : i < m - 1) :
    (P.bounceEndpointPairs.getD i (0, 0)).1 =
        (i + 1) + (P.lower.get_verticals.filter (· ≤ i + 1)).length ∧
      (P.bounceEndpointPairs.getD i (0, 0)).2 =
        P.lower.get_verticals.getD (P.upper.get_heights.getD i 0 - 1) 0 +
          (P.upper.get_heights.getD i 0 - 1) := by
  unfold Polyomino.bounceEndpointPairs Polyomino.lowerTopColumnLabels Polyomino.bounceRightLabels
    Polyomino.upperHeightsExceptLast Polyomino.lowerLabelAtHeightD PolyominoPath.get_heights
  ring_nf
  have h_upper_heights : (PolyominoPath.get_heights.aux 0 [] P.upper.steps).length = m := by
    convert PolyominoPath.get_heights_length P.upper
  grind

/-
For a monotone list, the number of entries ≤ list[k] is at least k+1.
-/
lemma List.filter_le_count_mono {l : List ℕ} {k : ℕ} (hk : k < l.length)
    (hmono : ∀ i j, i ≤ j → j < l.length → l.getD i 0 ≤ l.getD j 0) :
    (l.filter (· ≤ l.getD k 0)).length ≥ k + 1 := by
  have h_prefix : List.take (k + 1) l = List.map (fun i ↦ l.getD i 0) (List.range (k + 1)) := by
    refine' List.ext_get _ _ <;> simp +decide
    · grind
    · aesop
  have h_filter_length :
    (List.filter (fun x ↦ x ≤ l.getD k 0) (List.take (k + 1) l)).length ≥ k + 1 := by
    rw [h_prefix, List.filter_eq_self.mpr] <;> aesop
  grind

/-
For a monotone list, if v < list[k], then entries ≤ v number at most k.
-/
lemma List.filter_le_count_lt_mono {l : List ℕ} {k v : ℕ} (hk : k < l.length) (hv : v < l.getD k 0)
    (hmono : ∀ i j, i ≤ j → j < l.length → l.getD i 0 ≤ l.getD j 0) :
    (l.filter (· ≤ v)).length ≤ k := by
  -- By definition of `filter`, we can split the list into two parts: elements at positions k, k+1, ..., l.length-1 and elements at positions 0, ..., k-1.
  have h_split_filter : (filter (fun x ↦ x ≤ v) l) = (filter (fun x ↦ x ≤ v) (l.take k)) := by
    have h_split_filter : ∀ x ∈ l.drop k, x > v := by
      intro x hx
      have hx_pos : ∃ i, i ≥ k ∧ i < l.length ∧ x = l.getD i 0 := by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
        use k + i.val
        grind
      grind
    rw [← List.take_append_drop k l, List.filter_append]
    simp +zetaDelta at *
    exact h_split_filter
  grind

/-
The number of lower verticals ≤ x is at least y when x ≥ lower.get_verticals.getD (y-1) 0.
-/
lemma Polyomino.lower_verticals_filter_count_ge (P : Polyomino m n) (x y : ℕ) (hyn : y ≤ n)
    (hx_reach : (y = 0 ∧ x = 1) ∨ x ≥ P.lower.get_verticals.getD (y - 1) 0) :
    (P.lower.get_verticals.filter (· ≤ x)).length ≥ y := by
  by_cases hy : y = 0
  · aesop
  · have h_filter_le_count_mono :
      (List.filter (· ≤ P.lower.get_verticals.getD (y - 1) 0) P.lower.get_verticals).length ≥ y := by
      convert List.filter_le_count_mono _ _
      · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hy)]
      · rw [PolyominoPath.get_verticals_length]
        omega
      · exact fun i j hij hj ↦
          PolyominoPath.get_verticals_mono _ _ _ hij
            (by linarith [PolyominoPath.get_verticals_length P.lower])
    refine le_trans h_filter_le_count_mono ?_
    have h_filter_le_count_mono :
      ∀ {l : List ℕ} {x y : ℕ},
        x ≤ y → (List.filter (· ≤ x) l).length ≤ (List.filter (· ≤ y) l).length := by
      intros l x y hxy
      induction' l with hd tl ih <;> simp_all +decide [List.filter_cons]
      grind
    exact h_filter_le_count_mono (hx_reach.resolve_left (by aesop))

/-- For columns strictly before the next bounce column, the left endpoint is below the threshold.
    Here x'+1 is the column and x'+1 < next_x is required (not just x' < next_x). -/
lemma Polyomino.left_endpoint_lt_threshold (P : Polyomino m n) (c next_x next_y : ℕ)
    (hny_pos : next_y > 0) (hny : next_y ≤ n) (hc : c < next_x)
    (h_next_x_eq : next_x = P.lower.get_verticals.getD (next_y - 1) 0) :
    c + (P.lower.get_verticals.filter (· ≤ c)).length < next_x + next_y - 1 := by
  have hk : next_y - 1 < P.lower.get_verticals.length := by
    rw [PolyominoPath.get_verticals_length]
    omega
  have hv : c < P.lower.get_verticals.getD (next_y - 1) 0 := by omega
  have hmono :
    ∀ i j,
      i ≤ j →
        j < P.lower.get_verticals.length →
          P.lower.get_verticals.getD i 0 ≤ P.lower.get_verticals.getD j 0 := by
    intro i j hij hj
    exact
      PolyominoPath.get_verticals_mono _ _ _ hij (by rwa [PolyominoPath.get_verticals_length] at hj)
  have h_filter := List.filter_le_count_lt_mono hk hv hmono
  omega

/-
greedyChainAux skips k consecutive entries whose left endpoints are below threshold.
-/
lemma NC.greedyChainAux_drop_skip (threshold : ℕ) (l : List (ℕ × ℕ)) (k : ℕ) (hk : k ≤ l.length)
    (hall : ∀ i, i < k → (l.getD i (0, 0)).1 < threshold) :
    greedyChainAux threshold l = greedyChainAux threshold (l.drop k) := by
  induction' k with k ih generalizing l
  · rfl
  · rcases l with (_ | ⟨⟨a, b⟩, l⟩) <;> simp_all +arith +decide
    rw [NC.greedyChainAux_skip]
    · exact ih l hk fun i hi ↦ hall (i + 1) (by linarith)
    · simpa using hall 0 bot_le

/-
One step of the greedy-bounce correspondence: if x < m and the bounce goes
    from (x,y) to (next_x, next_y), then the greedy chain selects the entry at column x,
    skips columns x+1 to next_x-1, and continues from drop (next_x-1).
-/
lemma Polyomino.greedyChain_one_step (P : Polyomino m n) [NeZero m] (hn : n > 0) (x y : ℕ)
    (hx1 : 1 ≤ x) (hxm : x < m) (hyn : y ≤ n)
    (hx_reach : (y = 0 ∧ x = 1) ∨ x = P.lower.get_verticals.getD (y - 1) 0) (next_y : ℕ)
    (h_ny : next_y = P.upper.get_heights.getD (x - 1) 0) (h_ny_pos : next_y > 0)
    (h_ny_le : next_y ≤ n) (next_x : ℕ) (h_nx : next_x = P.lower.get_verticals.getD (next_y - 1) 0)
    (h_nx_ge : next_x ≥ x) (h_nx_le : next_x ≤ m) :
    greedyChainAux (x + y - 1) (P.bounceEndpointPairs.drop (x - 1)) =
      (P.bounceEndpointPairs.getD (x - 1) (0, 0)) ::
        greedyChainAux (next_x + next_y - 1) (P.bounceEndpointPairs.drop (next_x - 1)) := by
  have h_filter_count : (P.lower.get_verticals.filter (· ≤ x)).length ≥ y := by
    apply Polyomino.lower_verticals_filter_count_ge P x y hyn
    grind
  have h_greedyChainAux_drop :
    greedyChainAux (x + y - 1) (List.drop (x - 1) P.bounceEndpointPairs) =
      (P.bounceEndpointPairs.getD (x - 1) (0, 0)) ::
        greedyChainAux (next_x + next_y - 1) (List.drop (x - 1 + 1) P.bounceEndpointPairs) := by
    convert greedyChainAux_select _ _ _ _ _ using 2
    any_goals exact List.drop (x - 1 + 1) P.bounceEndpointPairs
    · rw [List.drop_eq_getElem_cons]
      grind
      rw [Polyomino.bounceEndpointPairs_length]
      omega
    · have := Polyomino.bounceEndpointPairs_getD P (x - 1) (by omega)
      simp_all +decide [Nat.sub_add_cancel hx1]
      rw [Nat.add_sub_assoc h_ny_pos]
    · have := Polyomino.bounceEndpointPairs_getD P (x - 1) ?_ <;> norm_num at *
      · grind
      · omega
  have h_greedyChainAux_drop :
    ∀ i, i < next_x - 1 - x → (P.bounceEndpointPairs.getD (x + i) (0, 0)).1 < next_x + next_y - 1 := by
    intros i hi
    have h_left_endpoint :
      (P.bounceEndpointPairs.getD (x + i) (0, 0)).1 =
        (x + i + 1) + (P.lower.get_verticals.filter (· ≤ x + i + 1)).length := by
      convert Polyomino.bounceEndpointPairs_getD P (x + i) _ |>.1 using 1
      omega
    convert
      Polyomino.left_endpoint_lt_threshold P (x + i + 1) next_x next_y h_ny_pos h_ny_le _ _ using 1
    · omega
    · exact h_nx
  have h_greedyChainAux_drop :
    ∀ k,
      k ≤ next_x - 1 - x →
        greedyChainAux (next_x + next_y - 1) (List.drop (x) P.bounceEndpointPairs) =
          greedyChainAux (next_x + next_y - 1) (List.drop (x + k) P.bounceEndpointPairs) := by
    intro k hk
    induction' k with k ih
    · rfl
    · rw [ih (Nat.le_of_succ_le hk), greedyChainAux_drop_skip]
      rw [List.drop_drop]
      rw [Nat.add_assoc]
      · simp +arith +decide [Polyomino.bounceEndpointPairs_length]
        omega
      · intro i hi
        specialize h_greedyChainAux_drop k (by omega)
        simp_all +decide [List.getElem?_drop]
  convert ‹greedyChainAux (x + y - 1) (List.drop (x - 1) P.bounceEndpointPairs) =
        P.bounceEndpointPairs.getD (x - 1) (0, 0) ::
          greedyChainAux (next_x + next_y - 1) (List.drop (x - 1 + 1) P.bounceEndpointPairs)› using 2
  convert h_greedyChainAux_drop (next_x - 1 - x) le_rfl |> Eq.symm using 1
  · rw [Nat.add_sub_of_le (Nat.le_sub_one_of_lt (lt_of_le_of_ne h_nx_ge (Ne.symm _)))]
    have :=
      Polyomino.bounce_not_stuck P hn x next_y hx1 (by linarith) (by linarith) (by aesop) (by aesop)
        (by aesop)
    aesop
  · rw [Nat.sub_add_cancel hx1]

/-
When x = m and the bounce invariants hold, bounceSumRD = 0.
    Proof: by monotonicity of getVerticals and hx_reach (m = getVerticals.getD (y-1) 0
    or m = 1 with y = 0), the lower vertical at next_y - 1 is m (since next_y ≥ y
    and getVerticals is monotone and bounded by m). Then (m, next_y) is in both paths'
    vertices, so next_y = n, making the step terminal with contribution 0.
-/
set_option maxHeartbeats 400000 in
lemma Polyomino.bounceSumRD_at_m (P : Polyomino m n) [NeZero m] (hn : n > 0) (y fuel : ℕ)
    (hyn : y ≤ n) (hfuel : fuel ≥ n - y) (hy_reach : y ≤ P.upper.get_heights.getD (m - 1) 0)
    (hx_reach : (y = 0 ∧ m = 1) ∨ m = P.lower.get_verticals.getD (y - 1) 0) :
    P.bounceSumRD m y fuel = 0 := by
  have hm : m > 0 :=
    Nat.pos_of_ne_zero
      (NeZero.ne m)
        -- By proving that at the critical step, the "next" bounce destination is (m, n), we make the terminal clause of BounceSumRD fire, proving the contribution is 0 and the overall sum is 0.
  have htoc :
    (P.lower.get_verticals.getD (P.upper.get_heights.getD (m - 1) 0 - 1) 0,
        P.upper.get_heights.getD (m - 1) 0) =
      (m, n) := by
    have htoc : P.lower.get_verticals.getD (P.upper.get_heights.getD (m - 1) 0 - 1) 0 = m := by
      have hnext_x : P.lower.get_verticals.getD (P.upper.get_heights.getD (m - 1) 0 - 1) 0 ≥ m := by
        by_cases hy : y = 0 ∧ m = 1
        · have h_lower_vertical_pos :
            ∀ j, j < P.lower.get_verticals.length → P.lower.get_verticals.getD j 0 ≥ 1 := by
            intros j hj
            have h_lower_vertical_pos :
              P.lower.get_verticals.getD j 0 ≥ P.lower.get_verticals.getD 0 0 := by
              apply PolyominoPath.get_verticals_mono
              · exact Nat.zero_le _
              · exact hj.trans_le (by simp +decide [PolyominoPath.get_verticals_length])
            exact
              le_trans (by simpa using Polyomino.lower_first_vertical_pos P hn) h_lower_vertical_pos
          by_cases h : P.upper.get_heights.getD (m - 1) 0 - 1 < P.lower.get_verticals.length <;>
            simp_all +decide [PolyominoPath.get_verticals_length]
          have h_upper_height_le_n : P.upper.get_heights.getD 0 0 ≤ n := by
            apply PolyominoPath.get_heights_le
            linarith
          grind
        · have hnext_x :
            P.lower.get_verticals.getD (P.upper.get_heights.getD (m - 1) 0 - 1) 0 ≥
              P.lower.get_verticals.getD (y - 1) 0 := by
            apply PolyominoPath.get_verticals_mono
            · exact Nat.sub_le_sub_right hy_reach 1
            · have := PolyominoPath.get_heights_le P.upper (m - 1) (Nat.sub_lt hm zero_lt_one)
              omega
          grind
      refine le_antisymm ?_ hnext_x
      apply PolyominoPath.get_verticals_le
      have := PolyominoPath.get_heights_le P.upper (m - 1) (Nat.sub_lt hm zero_lt_one)
      omega
    have h_touch :
      (m, P.upper.get_heights.getD (m - 1) 0) ∈ P.upper.vertices ∧
        (m, P.upper.get_heights.getD (m - 1) 0) ∈ P.lower.vertices := by
      constructor
      · convert
          PolyominoPath.height_implies_vertex P.upper (m - 1) (Nat.sub_lt hm zero_lt_one) using 1
        cases m <;> aesop
      · convert PolyominoPath.vertical_implies_vertex P.lower _ _ using 1
        rotate_left
        exact P.upper.get_heights.getD (m - 1) 0 - 1
        · grind +suggestions
        · rw [Nat.sub_add_cancel]
          · rw [htoc]
          · linarith [Polyomino.upper_first_height_pos P hn,
              PolyominoPath.get_heights_mono P.upper 0 (m - 1) (Nat.zero_le _)
                (Nat.sub_lt hm zero_lt_one)]
    have := P.touch_only_at_ends
    replace this := congr_arg List.toFinset this
    rw [Finset.ext_iff] at this
    specialize this (m, P.upper.get_heights.getD (m - 1) 0)
    simp_all +decide
    exact this.resolve_left (by
          rintro ⟨rfl, h⟩
          linarith)
  induction' fuel with fuel ih generalizing y <;> simp_all +decide [Polyomino.bounceSumRD]
  grind +splitImp

set_option maxHeartbeats 3200000 in
/-- Generalized version: greedyChainAux with threshold (x+y-1) applied to
    bounceEndpointPairs.drop (x-1) equals bounceSumRD from (x,y). -/
lemma Polyomino.greedySum_eq_bsrd_gen (P : Polyomino m n) [NeZero m] (hn : n > 0) (x y fuel : ℕ)
    (hx1 : 1 ≤ x) (hxm : x ≤ m) (hyn : y ≤ n) (hy_reach : y ≤ P.upper.get_heights.getD (x - 1) 0)
    (hx_reach : (y = 0 ∧ x = 1) ∨ x = P.lower.get_verticals.getD (y - 1) 0)
    (hfuel : fuel ≥ m + n - x - y) :
    ((greedyChainAux (x + y - 1) (P.bounceEndpointPairs.drop (x - 1))).map
          (fun p : ℕ × ℕ ↦ N m n - p.2)).sum =
      P.bounceSumRD x y fuel := by
  by_contra h_contra
  obtain ⟨x, y, fuel, hx1, hxm, hyn, hy_reach, hx_reach, hfuel, h_contra⟩ :
    ∃ x y fuel,
      1 ≤ x ∧
        x ≤ m ∧
          y ≤ n ∧
            y ≤ P.upper.get_heights.getD (x - 1) 0 ∧
              (y = 0 ∧ x = 1 ∨ x = P.lower.get_verticals.getD (y - 1) 0) ∧
                fuel ≥ m + n - x - y ∧
                  ¬(List.map (fun p ↦ N m n - p.2)
                            (greedyChainAux (x + y - 1)
                              (List.drop (x - 1) P.bounceEndpointPairs))).sum =
                        P.bounceSumRD x y fuel ∧
                    ∀ x' y' fuel',
                      1 ≤ x' →
                        x' ≤ m →
                          y' ≤ n →
                            y' ≤ P.upper.get_heights.getD (x' - 1) 0 →
                              (y' = 0 ∧ x' = 1 ∨ x' = P.lower.get_verticals.getD (y' - 1) 0) →
                                fuel' ≥ m + n - x' - y' →
                                  fuel' < fuel →
                                    (List.map (fun p ↦ N m n - p.2)
                                          (greedyChainAux (x' + y' - 1)
                                            (List.drop (x' - 1) P.bounceEndpointPairs))).sum =
                                      P.bounceSumRD x' y' fuel' := by
    have h_well_founded : WellFounded (fun p q : ℕ ↦ p < q) := by exact wellFounded_lt
    have :=
      h_well_founded.has_min
        {fuel |
          ∃ x y,
            1 ≤ x ∧
              x ≤ m ∧
                y ≤ n ∧
                  y ≤ P.upper.get_heights.getD (x - 1) 0 ∧
                    (y = 0 ∧ x = 1 ∨ x = P.lower.get_verticals.getD (y - 1) 0) ∧
                      fuel ≥ m + n - x - y ∧
                        ¬(List.map (fun p ↦ N m n - p.2)
                                (greedyChainAux (x + y - 1)
                                  (List.drop (x - 1) P.bounceEndpointPairs))).sum =
                            P.bounceSumRD x y fuel}
        ⟨fuel, ⟨x, y, hx1, hxm, hyn, hy_reach, hx_reach, hfuel, h_contra⟩⟩
    rcases this with ⟨a, ⟨x, y, hx1, hxm, hyn, hy_reach, hx_reach, hfuel, h_contra⟩, ha⟩
    exact ⟨x, y, a, hx1, hxm, hyn, hy_reach, hx_reach, hfuel, h_contra,
        fun x' y' fuel' hx1' hxm' hyn' hy_reach' hx_reach' hfuel' hlt ↦
        not_not.1 fun h ↦ ha _ ⟨x', y', hx1', hxm', hyn', hy_reach', hx_reach', hfuel', h⟩ hlt⟩
  by_cases hx : x = m
  · have h_bounceSumRD_zero : P.bounceSumRD m y fuel = 0 := by
      apply Polyomino.bounceSumRD_at_m P hn y fuel hyn (by omega) (by grind) (by grind)
    simp_all +decide [Polyomino.bounceEndpointPairs]
    rw [List.drop_eq_nil_of_le] at h_contra <;> norm_num at h_contra
    unfold Polyomino.lowerTopColumnLabels Polyomino.bounceRightLabels
    simp +arith +decide
  · obtain
      ⟨next_y, next_x, h_next_y, h_next_x, h_next_y_pos, h_next_y_le, h_next_x_ge, h_next_x_le⟩ :
      ∃ next_y next_x,
        next_y = P.upper.get_heights.getD (x - 1) 0 ∧
          next_x = P.lower.get_verticals.getD (next_y - 1) 0 ∧
            next_y > 0 ∧ next_y ≤ n ∧ next_x ≥ x ∧ next_x ≤ m := by
      have :=
        Polyomino.bounce_mono_bounds P hn x y hx1 hxm hyn
          (by exact fun h ↦ hx <| le_antisymm hxm h.1) hy_reach
          (by exact hx_reach.imp id fun h ↦ h.le)
      grind +suggestions
    have h_greedyChain_one_step :
      greedyChainAux (x + y - 1) (List.drop (x - 1) P.bounceEndpointPairs) =
        (P.bounceEndpointPairs.getD (x - 1) (0, 0)) ::
          greedyChainAux (next_x + next_y - 1) (List.drop (next_x - 1) P.bounceEndpointPairs) := by
      apply Polyomino.greedyChain_one_step P hn x y hx1 (lt_of_le_of_ne hxm hx) hyn hx_reach next_y
          h_next_y h_next_y_pos h_next_y_le next_x h_next_x h_next_x_ge h_next_x_le
    have h_bounceEndpointPairs_getD :
      (P.bounceEndpointPairs.getD (x - 1) (0, 0)).2 = next_x + (next_y - 1) := by
      have := Polyomino.bounceEndpointPairs_getD P (x - 1) (by omega)
      aesop
    have h_bounceSumRD_step :
      P.bounceSumRD x y fuel = (m + n - next_x - next_y) + P.bounceSumRD next_x next_y (fuel - 1) := by
      rcases fuel with (_ | fuel) <;> simp +decide [Polyomino.bounceSumRD] at hfuel ⊢
      · omega
      · grind +suggestions
    have h_ind :
      (List.map (fun p ↦ N m n - p.2)
            (greedyChainAux (next_x + next_y - 1)
              (List.drop (next_x - 1) P.bounceEndpointPairs))).sum =
        P.bounceSumRD next_x next_y (fuel - 1) := by
      apply h_contra.right
      any_goals omega
      · grind +suggestions
      · have h_next_x_ge_x : next_x > x := by grind +suggestions
        omega
    simp_all +decide [Nat.sub_sub]
    exact h_contra.1 (by
          rw [show N m n = m + n - 1 from rfl]
          omega)

/-- The greedy chain sum over bounceEndpointPairs equals bounceSumRD.
    The greedy chain selects exactly at bounce-visit columns,
    and each selected contribution N - q equals the remaining distance
    m + n - next_x - next_y at that bounce step. -/
lemma Polyomino.greedySum_eq_bsrd (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    ((greedyChain P.bounceEndpointPairs).map (fun p : ℕ × ℕ ↦ N m n - p.2)).sum =
      P.bounceSumRD 1 0 (m + n + 2) := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  have h :=
    P.greedySum_eq_bsrd_gen hn 1 0 (m + n + 2) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨rfl, rfl⟩) (by omega)
  simp only [show (1 : ℕ) + 0 - 1 = 0 from by omega, List.drop_zero] at h
  unfold greedyChain
  exact h

/-- The bounce statistic equals the greedy endpoint code sum.
    Follows from bounce'_eq_N_plus_bsrd and greedySum_eq_bsrd. -/
lemma Polyomino.bounce_eq_greedy_endpoint_sum (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.bounce = ((greedyChain P.bounceEndpointPairs).map (fun p : ℕ × ℕ ↦ N m n - p.2)).sum := by
  rw [Polyomino.greedySum_eq_bsrd P hn]
  unfold Polyomino.bounce
  rw [Polyomino.bounce'_eq_N_plus_bsrd P hn]
  unfold N
  omega

/-- For any NC partition Q, `mingarc(G Q) = bounce(Psi Q)`.
    This is the core identity, from which `Phi_inverse_mingarc` follows
    by `Psi ∘ Phi = id`.

    Both sides depend only on Q.blockMaxima and Q.blockSizes.
    - mingarc side: uses `inverseMap_blockMaxima Q`, `inverseMap_blockMinima Q`
    - bounce side: uses Psi construction from Q's sorted blocks -/
theorem NC.mingarc_inverse_eq_Psi_bounce (Q : NC (N m n) m) [NeZero m] :
    (maximaPacketsMinimumGapsInverseMap Q).mingarc = (Psi Q).bounce := by
  by_cases hn : 0 < n
  · have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
    conv_lhs => rw [← Psi_Phi Q]
    rw [mingarc_eq]
    rw [← Polyomino.bounceEndpointPairs_eq_mingarcIntervals (Psi Q) hn]
    exact (Polyomino.bounce_eq_greedy_endpoint_sum (Psi Q) hn).symm
  · have hn0 : n = 0 := by omega
    subst hn0
    have hm1 : m = 1 := NC_m_eq_one_of_n_zero Q
    subst hm1
    have hQ := NC_zero_one_unique Q
    have h1 : (maximaPacketsMinimumGapsInverseMap Q).mingarc = 0 := by
      rw [hQ]
      simp [mingarc, mingarcIntervals, leftEndpoints, N]
    have h2 : (Psi Q).bounce = 0 := by
      rw [hQ]
      simp only [Psi, dif_neg (show ¬(0 < 0) by omega)]
      simp [Polyomino.bounce, Polyomino.bounce']
    omega

theorem Polyomino.Phi_inverse_mingarc (P : Polyomino m n) [NeZero m] :
    (maximaPacketsMinimumGapsInverseMap (Phi P)).mingarc = P.bounce := by
  rw [NC.mingarc_inverse_eq_Psi_bounce]
  congr 1
  exact Polyomino.Phi_Psi P

/-! ## Main theorem -/

namespace NC

/-- The `skip` and `mingarc` statistics on noncrossing partitions form
the Narayana pair, transported from polyomino `(area, bounce)` via `Phi`.

Requires only `[NeZero m]`; the `n = 0` edge case is handled internally. -/
theorem skip_mingarc_pair (m n : ℕ) [NeZero m] :
    pair m n (skip (n := N m n) (k := m)) (mingarc (n := N m n) (k := m)) := by
  set e_fwd := fun (P : Polyomino m n) ↦
    (maximaPacketsMinimumGapsEquiv (n := N m n) (k := m)).symm (Phi P)
  set e_inv := fun (Q : NC (N m n) m) ↦
    Psi ((maximaPacketsMinimumGapsEquiv (n := N m n) (k := m)) Q)
  have h_left : ∀ P, e_inv (e_fwd P) = P := fun P ↦ by
    simp only [e_inv, e_fwd, Equiv.apply_symm_apply]
    exact Polyomino.Phi_Psi P
  have h_right : ∀ Q, e_fwd (e_inv Q) = Q := fun Q ↦ by
    simp only [e_fwd, e_inv, Psi_Phi _, Equiv.symm_apply_apply]
  let e : Polyomino m n ≃ NC (N m n) m :=
    { toFun := e_fwd, invFun := e_inv, left_inv := h_left, right_inv := h_right }
  refine pair_of_equiv Polyomino.area Polyomino.bounce skip mingarc e ?_ ?_ ?_
  · intro P
    change (maximaPacketsMinimumGapsInverseMap (Phi P)).skip = Polyomino.area P
    rw [NC.inverse_skip_eq_area, Polyomino.Phi_area P]
  · intro P
    change (maximaPacketsMinimumGapsInverseMap (Phi P)).mingarc = Polyomino.bounce P
    exact Polyomino.Phi_inverse_mingarc P
  · exact Polyomino.area_bounce_pair m n

end NC
