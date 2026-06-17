import Mathlib.Data.Nat.Lattice
import Formalization.Noncrossing.basic

/-!
# Noncrossing Partition Statistics

This file collects the **statistics** defined on general noncrossing partitions
`NC n k`.

## Main definitions

* `NC.skip` — the skip statistic
* `NC.area` / `NC.area'` — two equivalent formulations of the area statistic
* `NC.mingarc` — the min-gap-arc statistic
-/

namespace NC

variable {n k : ℕ}

/-! ## Skip statistic -/

/-- The skip statistic on noncrossing partitions. -/
def skip (P : NC n k) : ℕ :=
  P.parts.attach.sum
    (fun ⟨B, hB⟩ ↦
      let maxB := B.max' (P.nonempty_of_mem_parts hB)
      let minB := B.min' (P.nonempty_of_mem_parts hB)
      (maxB - minB + 1) - B.card)

/-! ## Area statistic -/

section Area

/-- **Area statistic**:
sum over blocks B of (max(B) - sum of sizes of blocks with smaller max) - n. -/
def area (P : NC n k) : ℕ :=
  (P.parts.attach.sum
      (fun ⟨B, hB⟩ ↦
        let maxB := B.max' (P.nonempty_of_mem_parts hB)
        let smaller_blocks_size :=
          (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < maxB else False)).sum
            Finset.card
        maxB - smaller_blocks_size)) -
    n

/-- Alternative definition of the **area statistic**:
sum over sorted blocks B_i of (max(B_i) - sum of sizes of preceding blocks) - n. -/
def area' (P : NC n k) : ℕ :=
  let blocks := P.sorted_blocks
  (blocks.mapIdx
        (fun i B ↦
          let maxB := if h : B.Nonempty then B.max' h else 0
          let s_i := (blocks.take i).map Finset.card |>.sum
          maxB - s_i)).sum -
    n

set_option maxHeartbeats 400000 in
/-- The two definitions of area are equivalent. -/
theorem area_eq_area' (P : NC n k) : area P = area' P := by
  have h_sorted :
    ∀ i j : Fin P.sorted_blocks.length,
      i < j → block_max (P.sorted_blocks.get i) ≤ block_max (P.sorted_blocks.get j) := by
    intro i j hij
    have := List.pairwise_iff_get.mp (Finset.pairwise_sort P.FP.parts blockRel) i j hij
    unfold blockRel at this
    contrapose! this
    exact Prod.Lex.left _ _ this
  have h_preceding_blocks :
    ∀ i : Fin P.sorted_blocks.length,
      P.parts.filter
          (fun B' ↦
            if h : B'.Nonempty then B'.max' h < block_max (P.sorted_blocks.get i) else False) =
        (Finset.univ.filter (fun j : Fin P.sorted_blocks.length ↦ j.val < i.val)).image
          (fun j ↦ P.sorted_blocks.get j) := by
    intro i
    ext B'
    simp [Finset.mem_image]
    constructor
    · intro hB'
      obtain ⟨a, ha⟩ : ∃ a : Fin P.sorted_blocks.length, P.sorted_blocks.get a = B' := by
        have h_exists_a : B' ∈ P.sorted_blocks := by
          exact Finset.mem_sort (α := Finset ℕ) (fun x x_1 ↦ blockRel x x_1) |>.2 hB'.1
        rw [List.mem_iff_get] at h_exists_a
        grind
      by_cases ha_lt_i : a < i
      · exact ⟨a, ha_lt_i, ha⟩
      · contrapose! hB'
        intros hB'_mem hB'_nonempty
        obtain ⟨y, hy⟩ : ∃ y ∈ B', y ≥ block_max (P.sorted_blocks.get i) := by
          have h_max_ge : block_max (P.sorted_blocks.get i) ≤ block_max B' := by
            cases lt_or_eq_of_le (le_of_not_gt ha_lt_i) <;> grind
          refine ⟨Finset.max' B' hB'_nonempty, Finset.max'_mem _ _, h_max_ge.trans ?_⟩
          unfold block_max
          grind
        grind
    · rintro ⟨j, hj, rfl⟩
      have h_block_max_lt : block_max (P.sorted_blocks.get j) < block_max (P.sorted_blocks.get i) := by
        refine lt_of_le_of_ne (h_sorted _ _ hj) ?_
        have h_distinct_max :
          ∀ B₁ B₂ : Finset ℕ, B₁ ∈ P.parts → B₂ ∈ P.parts → B₁ ≠ B₂ → block_max B₁ ≠ block_max B₂ := by
          intro B₁ B₂ hB₁ hB₂ hne hmax
          have h_inter : B₁ ∩ B₂ ≠ ∅ := by
            unfold block_max at hmax
            split_ifs at hmax <;> simp_all [Finset.ext_iff]
            · exact ⟨_, Finset.max'_mem _ _, hmax.symm ▸ Finset.max'_mem _ _⟩
            · have := P.le hB₁
              simp_all [Finset.subset_iff]
              refine absurd (this (Finset.max'_mem B₁ ‹_›)) ?_
              grind
            · refine absurd (P.FP.nonempty_of_mem_parts hB₁) ?_
              grind
          have := P.disjoint hB₁ hB₂
          simp_all [Finset.disjoint_iff_inter_eq_empty]
        apply h_distinct_max
        · exact Finset.mem_sort (α := Finset ℕ) blockRel |>.1 (List.get_mem _ _)
        · convert Finset.mem_sort (α := Finset ℕ) blockRel |>.1 (List.get_mem _ _)
        · have := List.nodup_iff_injective_get.mp (show List.Nodup P.sorted_blocks from ?_)
          · exact this.ne hj.ne
          · exact Finset.sort_nodup _ _
      have h_block_max_lt : ∀ y ∈ P.sorted_blocks.get j, y < block_max (P.sorted_blocks.get i) := by
        unfold block_max at *
        intro y a
        split
        · simp_all only [↓reduceDIte]
          split at h_block_max_lt
          next h_1 => simp_all only [Finset.max'_lt_iff]
          next h_1 => simp_all only [Finset.not_nonempty_iff_eq_empty, Finset.notMem_empty]
        · simp_all only [↓reduceDIte, not_lt_zero']
      have h_block_max_lt : P.sorted_blocks.get j ∈ P.parts := by
        have h_block_max_lt : P.sorted_blocks.get j ∈ P.parts.sort blockRel :=
          List.get_mem (P.parts.sort blockRel) j
        exact Finset.mem_sort (α := Finset ℕ) blockRel |>.1 h_block_max_lt
      have := P.nonempty_of_mem_parts h_block_max_lt
      simp_all only [List.get_eq_getElem, implies_true, and_self]
        -- Therefore, the sum in `area` is equal to the sum in `area'`.
  have h_sum_eq :
    (P.parts.attach.sum
        (fun ⟨B, hB⟩ ↦
          let maxB := B.max' (P.nonempty_of_mem_parts hB)
          let smaller_blocks_size :=
            (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < maxB else False)).sum
              Finset.card
          maxB - smaller_blocks_size)) =
      (P.sorted_blocks.mapIdx
          (fun i B ↦
            let maxB := if h : B.Nonempty then B.max' h else 0
            let s_i := (P.sorted_blocks.take i).map Finset.card |>.sum
            maxB - s_i)).sum := by
    have h_sum_eq :
      (P.parts.attach.sum
          (fun ⟨B, hB⟩ ↦
            let maxB := B.max' (P.nonempty_of_mem_parts hB)
            let smaller_blocks_size :=
              (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < maxB else False)).sum
                Finset.card
            maxB - smaller_blocks_size)) =
        (Finset.sum (Finset.univ : Finset (Fin P.sorted_blocks.length))
          (fun i ↦
            let maxB :=
              if h : (P.sorted_blocks.get i).Nonempty then (P.sorted_blocks.get i).max' h else 0
            let s_i :=
              (Finset.univ.filter (fun j : Fin P.sorted_blocks.length ↦ j.val < i.val)).sum
                (fun j ↦ (P.sorted_blocks.get j).card)
            maxB - s_i)) := by
      have h_sum_eq :
        (P.parts.attach.sum
            (fun ⟨B, hB⟩ ↦
              let maxB := B.max' (P.nonempty_of_mem_parts hB)
              let smaller_blocks_size :=
                (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < maxB else False)).sum
                  Finset.card
              maxB - smaller_blocks_size)) =
          ((Finset.image (fun i ↦ P.sorted_blocks.get i) Finset.univ).sum
            (fun B ↦
              let maxB := if h : B.Nonempty then B.max' h else 0
              let smaller_blocks_size :=
                (P.parts.filter (fun B' ↦ if h : B'.Nonempty then B'.max' h < maxB else False)).sum
                  Finset.card
              maxB - smaller_blocks_size)) := by
        refine Finset.sum_bij (fun x _ ↦ x.val) ?_ ?_ ?_ ?_ <;> simp
        · intro a ha
          have ⟨w, h⟩ := List.mem_iff_get.mp (Finset.mem_sort (fun x x_1 ↦ blockRel x x_1) |>.2 ha)
          simp_all only [List.get_eq_getElem]
          exact h ▸ ⟨_, rfl⟩
        · intro i
          have h_mem : P.sorted_blocks.get i ∈ P.parts.sort blockRel :=
            List.get_mem (P.parts.sort blockRel) i
          exact Finset.mem_sort (α := Finset ℕ) blockRel |>.1 h_mem
        · intro a b
          simp_all only [List.get_eq_getElem, Finset.max'_lt_iff, dite_eq_ite, if_false_right,
            Fin.val_fin_lt]
          split
          · simp_all only
          · simp_all only [Finset.not_nonempty_iff_eq_empty, Finset.max'_le_iff, zero_tsub,
              Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Nat.sub_eq_zero_of_le]
      rw [h_sum_eq, Finset.sum_image]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp
        congr! 2
        convert congr_arg (fun s ↦ s.sum Finset.card) (h_preceding_blocks i) using 1
        · congr! 1
          ext
          simp [block_max]
        · rw [Finset.sum_image]
          simp_all only [List.get_eq_getElem, Finset.max'_lt_iff, dite_eq_ite, if_false_right,
            Fin.val_fin_lt, Finset.mem_univ]
          intro j hj j' hj' h_eq
          have := List.nodup_iff_injective_get.mp (show List.Nodup (P.sorted_blocks) from ?_)
          simp_all only [List.get_eq_getElem, Finset.max'_lt_iff, dite_eq_ite, if_false_right,
            Fin.val_fin_lt, Finset.mem_univ, Finset.coe_filter, true_and, Set.mem_setOf_eq]
          apply this
          simp_all only [List.get_eq_getElem]
          exact Finset.sort_nodup _ _
      · intro i hi j hj hij
        have := List.nodup_iff_injective_get.mp (show List.Nodup (P.sorted_blocks) from ?_)
        simp_all only [List.get_eq_getElem, Finset.max'_lt_iff, dite_eq_ite, if_false_right,
          Fin.val_fin_lt, Finset.coe_univ, Set.mem_univ]
        apply this
        simp_all only [List.get_eq_getElem]
        exact Finset.sort_nodup _ _
    convert h_sum_eq using 1
    refine congr_arg ?_ ?_
    refine List.ext_get ?_ ?_ <;> simp
    intro i hi₁ hi₂
    congr! 1
    induction i <;> simp_all [List.take_add_one]
    · simp [Fin.lt_def]
    · rename_i i hi
      rw [show
          (Finset.univ.filter fun x : Fin P.sorted_blocks.length ↦ x < ⟨i + 1, hi₂⟩) =
            Finset.univ.filter
                (fun x : Fin P.sorted_blocks.length ↦ x < ⟨i, Nat.lt_of_succ_lt hi₂⟩) ∪
              {⟨i, Nat.lt_of_succ_lt hi₂⟩}
          from ?_]
      rw [Finset.sum_union] <;> simp [*, Finset.sum_singleton]
      · rw [hi (Nat.lt_of_succ_lt hi₂), List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi₂)]
        simp_all only [Option.map_some, Option.toList_some, List.sum_cons, List.sum_nil, add_zero]
      · ext ⟨x, hx⟩
        simpa [Nat.lt_succ_iff] using le_iff_eq_or_lt
  simp_all only [area, area']

end Area

/-! ## Min-gap-arc statistic (`mingarc`) -/

section Mingarc

/-! ### Opener-gap loads -/

/-- Opener-gap loads: given sorted minima `[m₁, …, m_h]` and sentinel `m_{h+1}`,
    returns `[m₂ - m₁ - 1, m₃ - m₂ - 1, …, sentinel - m_h - 1]`.
    The total sum telescopes to `sentinel - m₁ - h`. -/
def openerGapLoads (minima : List ℕ) (sentinel : ℕ) : List ℕ :=
  List.zipWith (fun m m_next ↦ m_next - m - 1) minima (minima.tail ++ [sentinel])

/-! ### Left and right endpoints -/

/-- Left endpoints: labels in `[1, n]` that are not block maxima, sorted increasingly. -/
def leftEndpoints (P : NC n k) : List ℕ :=
  ((Finset.Icc 1 n) \ P.blockMaximaFinset).sort (· ≤ ·)

/-- Repeat each element of `cs` according to the corresponding count in `nus`. -/
def repeatByLoads : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | c :: cs, nu :: nus => List.replicate nu c ++ repeatByLoads cs nus

/-- Right endpoints of the min-gap arcs: each closer `c_r` repeated `ν_r` times. -/
def rightEndpoints (P : NC n k) : List ℕ :=
  let minima := P.orderedBlockMinima
  let maxima := P.orderedBlockMaxima
  let loads := openerGapLoads minima (n + 1)
  repeatByLoads maxima loads

/-! ### Intervals and greedy chain -/

/-- The min-gap arc intervals `[(x₁, y₁), …, (x_{k-1}, y_{k-1})]`. -/
def mingarcIntervals (P : NC n k) : List (ℕ × ℕ) :=
  P.leftEndpoints.zip P.rightEndpoints

/-- Greedy non-overlapping chain with threshold: select the first interval with
    left endpoint `≥ threshold`, then continue with the selected interval's right
    endpoint as the new threshold. Structurally recursive on the list. -/
def greedyChainAux (threshold : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (x, y) :: rest =>
    if x ≥ threshold then (x, y) :: greedyChainAux y rest else greedyChainAux threshold rest

/-- Left-greedy non-overlapping chain of intervals. -/
def greedyChain (intervals : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  greedyChainAux 0 intervals

/-- The **min-gap-arc statistic** `mingarc` on a noncrossing partition `NC n k`.

    Build the min-gap arc intervals from left and right endpoints, run the
    left-greedy non-overlapping chain, and sum `n - y_i` over selected intervals. -/
def mingarc (P : NC n k) : ℕ :=
  (greedyChain P.mingarcIntervals).map (fun (_, y) ↦ n - y) |>.sum

/-! ### API lemmas -/

section API

/-! #### `openerGapLoads` -/

@[simp]
theorem openerGapLoads_nil (s : ℕ) : openerGapLoads [] s = [] :=
  rfl

theorem openerGapLoads_length (minima : List ℕ) (sentinel : ℕ) :
    (openerGapLoads minima sentinel).length = minima.length := by
  simp only [openerGapLoads, List.length_zipWith]
  cases minima with
  | nil => simp
  | cons _ ms => simp [List.length_append]

/-! #### `repeatByLoads` -/

@[simp]
theorem repeatByLoads_nil_left (nus : List ℕ) : repeatByLoads [] nus = [] :=
  rfl

@[simp]
theorem repeatByLoads_nil_right (cs : List ℕ) : repeatByLoads cs [] = [] := by cases cs <;> rfl

theorem repeatByLoads_cons (c : ℕ) (cs : List ℕ) (nu : ℕ) (nus : List ℕ) :
    repeatByLoads (c :: cs) (nu :: nus) = List.replicate nu c ++ repeatByLoads cs nus :=
  rfl

theorem repeatByLoads_length (cs nus : List ℕ) (h : cs.length = nus.length) :
    (repeatByLoads cs nus).length = nus.sum := by
  induction cs generalizing nus with
  | nil =>
    cases nus with
    | nil => simp [repeatByLoads]
    | cons => simp at h
  | cons c cs ih =>
    match nus, h with
    | nu :: nus,
      h =>
      simp only [repeatByLoads, List.length_append, List.length_replicate, List.sum_cons]
      have hlen : cs.length = nus.length := by
        simp at h
        omega
      congr 1
      exact ih nus hlen

/-! #### `greedyChainAux` -/

@[simp]
theorem greedyChainAux_nil (t : ℕ) : greedyChainAux t [] = [] :=
  rfl

theorem greedyChainAux_cons_ge {t x y : ℕ} {rest : List (ℕ × ℕ)} (h : x ≥ t) :
    greedyChainAux t ((x, y) :: rest) = (x, y) :: greedyChainAux y rest := by
  simp [greedyChainAux, h]

theorem greedyChainAux_cons_lt {t x y : ℕ} {rest : List (ℕ × ℕ)} (h : x < t) :
    greedyChainAux t ((x, y) :: rest) = greedyChainAux t rest := by
  simp [greedyChainAux, show ¬(x ≥ t) from by omega]

/-! #### `greedyChain` -/

@[simp]
theorem greedyChain_nil : greedyChain ([] : List (ℕ × ℕ)) = [] :=
  rfl

theorem greedyChain_cons (x y : ℕ) (rest : List (ℕ × ℕ)) :
    greedyChain ((x, y) :: rest) = (x, y) :: greedyChainAux y rest := by
  simp [greedyChain, greedyChainAux_cons_ge (Nat.zero_le _)]

/-! #### Two-element greedy chain (for `k = 3`) -/

theorem greedyChain_pair_nonoverlap {x₁ y₁ x₂ y₂ : ℕ} (h : x₂ ≥ y₁) :
    greedyChain [(x₁, y₁), (x₂, y₂)] = [(x₁, y₁), (x₂, y₂)] := by
  simp [greedyChain_cons, greedyChainAux_cons_ge h]

theorem greedyChain_pair_overlap {x₁ y₁ x₂ y₂ : ℕ} (h : x₂ < y₁) :
    greedyChain [(x₁, y₁), (x₂, y₂)] = [(x₁, y₁)] := by
  simp [greedyChain_cons, greedyChainAux_cons_lt h]

/-! #### `mingarc` unfolding helpers -/

theorem mingarc_eq (P : NC n k) :
    P.mingarc = ((greedyChain P.mingarcIntervals).map (fun p ↦ n - p.snd)).sum :=
  rfl

theorem mingarcIntervals_eq (P : NC n k) :
    P.mingarcIntervals = P.leftEndpoints.zip P.rightEndpoints :=
  rfl

/-! #### Left endpoints length -/

theorem leftEndpoints_length (P : NC n k) :
    P.leftEndpoints.length = ((Finset.Icc 1 n) \ P.blockMaximaFinset).card := by
  simp [leftEndpoints, Finset.length_sort]

end API

end Mingarc

end NC
