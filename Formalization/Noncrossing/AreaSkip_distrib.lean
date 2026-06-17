import Formalization.Noncrossing.MaximaPacketsMinimumGaps
import Formalization.Noncrossing.Stats
import Formalization.qt.Polynomial

open Finset List

noncomputable section

namespace NC

variable {n k : ℕ}

lemma areaSkip_skip_eq_parts_sum (P : NC n k) :
    P.skip = P.parts.sum (fun B ↦ block_max B - blockMin B + 1 - B.card) := by
  refine sum_bij (fun x _ ↦ x.val) ?_ ?_ ?_ ?_ <;> simp +decide
  unfold block_max blockMin
  aesop

lemma areaSkip_skip_add_min_add_card (P : NC n k) :
    P.skip + P.parts.sum blockMin + P.parts.sum card = P.parts.sum (fun B ↦ block_max B + 1) := by
  rw [areaSkip_skip_eq_parts_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun B hB ↦ ?_
  rw [tsub_add_eq_add_tsub, tsub_add_cancel_of_le]
  · rw [add_right_comm, Nat.sub_add_cancel]
    unfold blockMin block_max
    split_ifs <;> [exact min'_le _ _ (max'_mem _ _); exact Nat.zero_le _]
  · have h_card_le : B.card ≤ (Icc (blockMin B) (block_max B)).card := by
      refine card_le_card ?_
      intro x hx
      generalize_proofs at *
      unfold blockMin block_max
      simp +decide
      split_ifs <;> simp_all +decide [min', max']
      exact ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩
    norm_num at *
    omega
  · have h_card_le : B.card ≤ card (Icc (blockMin B) (block_max B)) := by
      refine card_le_card ?_
      intro x hx
      generalize_proofs at *
      unfold blockMin block_max
      simp +decide
      split_ifs <;> simp_all +decide [min', max']
      exact ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩
    cases le_total (block_max B) (blockMin B) <;> simp_all +decide [Nat.sub_add_comm]
    omega

lemma areaSkip_parts_sum_card_eq_n (P : NC n k) : P.parts.sum card = n := by
  have := P.FP.sum_card_parts
  aesop

lemma areaSkip_parts_sum_max_add_one (P : NC n k) :
    P.parts.sum (fun B ↦ block_max B + 1) = P.parts.sum block_max + P.parts.card := by
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]

lemma areaSkip_skip_additive (P : NC n k) :
    P.skip + P.parts.sum blockMin + n = P.parts.sum block_max + P.parts.card := by
  have h1 := areaSkip_skip_add_min_add_card P
  have h2 := areaSkip_parts_sum_card_eq_n P
  have h3 := areaSkip_parts_sum_max_add_one P
  omega

lemma areaSkip_parts_sum_block_max_eq (P : NC n k) : P.parts.sum block_max = P.blockMaxima.sum := by
  rw [← sum_map_toList]
  have h_perm : Perm P.parts.toList P.sorted_blocks := (P.parts.sort_perm_toList blockRel).symm
  exact h_perm.map _ |> Perm.sum_eq

lemma areaSkip_parts_sum_blockMin_eq (P : NC n k) : P.parts.sum blockMin = P.blockMinima.sum := by
  unfold blockMinima
  have h_perm : Perm P.parts.toList P.blocksByMin := Perm.symm (mergeSort_perm _ _)
  grind

lemma areaSkip_blockMaxima_length_eq (P : NC n k) : P.blockMaxima.length = P.parts.card := by
  simp [blockMaxima, sorted_blocks]

lemma areaSkip_area'_forwardMap_eq (P : NC n k) :
    (maximaPacketsMinimumGapsForwardMap P).area' =
      (P.blockMaxima.mapIdx (fun i c ↦ c - (P.minimumGaps.take i).sum)).sum - n := by
  unfold maximaPacketsMinimumGapsForwardMap area'
  rw [← forwardMap_blockSizes, ← forwardMap_blockMaxima]
  congr! 2
  unfold maximaPacketsMinimumGapsForwardMap
  simp +decide
  unfold blockSizes blockMaxima
  simp +decide [mapIdx_eq_zipIdx_map]
  unfold block_max
  aesop

lemma areaSkip_mapIdx_prefix_sum_additive (cs gs ms : List ℕ) (hlen : cs.length = gs.length)
    (hms : ms = derivedMinima gs) (hge : ∀ i, i < cs.length → cs[i]! ≥ (gs.take i).sum) :
    (cs.mapIdx (fun i c ↦ c - (gs.take i).sum)).sum + ms.sum = cs.sum + cs.length := by
  rw [hms, derivedMinima]
  have h_scanl :
    sum (scanl (fun x1 x2 ↦ x1 + x2) 0 gs).dropLast =
      sum (List.map (fun i ↦ (take i gs).sum) (List.range cs.length)) := by
    have h_scanl :
      scanl (fun x1 x2 ↦ x1 + x2) 0 gs =
        List.map (fun i ↦ (take i gs).sum) (List.range (gs.length + 1)) := by
      refine ext_get ?_ ?_ <;> simp +decide
      exact fun _ _ ↦ by rw [sum_eq_foldl]
    simp_all +decide [List.range_succ]
  have h_mapIdx :
    sum (mapIdx (fun i c ↦ c - (take i gs).sum) cs) +
        sum (List.map (fun i ↦ (take i gs).sum) (List.range cs.length)) =
      sum cs := by
    have h_mapIdx :
      ∀ (l : List ℕ) (f : ℕ → ℕ),
        (∀ i < l.length, f i ≤ l[i]!) →
          sum (mapIdx (fun i c ↦ c - f i) l) + sum (List.map f (List.range l.length)) = sum l := by
      intros l f hf
      induction' l using reverseRecOn with l ih <;> simp_all +decide [List.range_succ]
      grind
    exact h_mapIdx cs _ hge
  have h_mapIdx :
    sum (List.map (fun x ↦ x + 1) (scanl (fun x1 x2 ↦ x1 + x2) 0 gs).dropLast) =
      sum (scanl (fun x1 x2 ↦ x1 + x2) 0 gs).dropLast +
        length (scanl (fun x1 x2 ↦ x1 + x2) 0 gs).dropLast :=
    by induction (scanl (fun x1 x2 ↦ x1 + x2) 0 gs).dropLast <;> simp +arith +decide [*]
  simp_all +decide [length_scanl]
  linarith

lemma areaSkip_area'_forwardMap_additive (P : NC n k) :
    (maximaPacketsMinimumGapsForwardMap P).area' + P.blockMinima.sum + n =
      P.blockMaxima.sum + P.blockMaxima.length := by
  rw [areaSkip_area'_forwardMap_eq]
  have hlen : P.blockMaxima.length = P.minimumGaps.length := by
    simp [blockMaxima_length, minimumGaps_length]
  have hms : P.blockMinima = derivedMinima P.minimumGaps := (derivedMinima_minimumGaps P).symm
  have hge : ∀ i, i < P.blockMaxima.length → P.blockMaxima[i]! ≥ (P.minimumGaps.take i).sum := by
    have h_block_maxima_ge_partial_gaps :
      ∀ i < P.minimumGaps.length, (P.minimumGaps.take (i + 1)).sum ≤ P.blockMaxima[i]! := by
      convert P.blockMaxima_ge_partial_gaps using 1
      aesop
    grind +splitImp
  have h :=
    areaSkip_mapIdx_prefix_sum_additive P.blockMaxima P.minimumGaps P.blockMinima hlen hms hge
  have hge2 : (P.blockMaxima.mapIdx (fun i c ↦ c - (P.minimumGaps.take i).sum)).sum ≥ n := by
    have h_skip := areaSkip_skip_additive P
    rw [areaSkip_parts_sum_block_max_eq, areaSkip_parts_sum_blockMin_eq] at h_skip
    have hbl := areaSkip_blockMaxima_length_eq P
    omega
  omega

/-- The forward maxima-packets/minimum-gaps map turns area into skip. -/
lemma areaSkip_skip_eq_area_forwardMap (P : NC n k) :
    P.skip = (maximaPacketsMinimumGapsForwardMap P).area := by
  have h_skip := areaSkip_skip_additive P
  rw [areaSkip_parts_sum_block_max_eq, areaSkip_parts_sum_blockMin_eq] at h_skip
  have h_bml := areaSkip_blockMaxima_length_eq P
  have hbc := P.blocks_card
  have h_area := areaSkip_area'_forwardMap_additive P
  rw [h_bml] at h_area
  rw [area_eq_area']
  omega

lemma areaSkip_inverse_skip_eq_area (Q : NC n k) :
    (maximaPacketsMinimumGapsInverseMap Q).skip = Q.area := by
  set P := maximaPacketsMinimumGapsInverseMap Q
  have hFP : maximaPacketsMinimumGapsForwardMap P = Q := maximaPacketsMinimumGaps_forward_inverse Q
  rw [← hFP]
  exact areaSkip_skip_eq_area_forwardMap P

/-- The skip and area statistics are equally distributed on `NC n k`.
-/
theorem EquallyDistributed_area_skip {n k : ℕ} :
    EquallyDistributed (area (n := n) (k := k)) (skip (n := n) (k := k)) := by
  rw [equallyDistributed_iff_qPoly_eq]
  intro q
  unfold qPoly
  refine sum_bij (fun P _ ↦ maximaPacketsMinimumGapsInverseMap P) ?_ ?_ ?_ ?_
  · exact fun _ _ ↦ mem_univ _
  · intro P _ Q _ h
    exact maximaPacketsMinimumGapsEquiv.symm.injective h
  · intro Q _
    exact
      ⟨maximaPacketsMinimumGapsForwardMap Q, mem_univ _, maximaPacketsMinimumGaps_inverse_forward Q⟩
  · intro P _
    show q ^ P.area = q ^ (maximaPacketsMinimumGapsInverseMap P).skip
    rw [areaSkip_inverse_skip_eq_area]

end NC
