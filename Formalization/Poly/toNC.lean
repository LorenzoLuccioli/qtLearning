import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.CategoryTheory.Category.Basic
import Formalization.Noncrossing.basic
import Formalization.Poly.utils

/-- Definitions of N, step endpoints, and green heights. -/
def N (m n : ℕ) : ℕ :=
  m + n - 1

variable {m n k h : ℕ}

def PolyominoPath.stepEndpoints (p : PolyominoPath m n) : List (ℕ × ℕ) :=
  (p.vertices.tail).take (N m n)

def green_heights (L : PolyominoPath m n) : List ℕ :=
  (L.stepEndpoints).map Prod.snd

/-- Definitions of green cells and black cell locations. -/
def green_cells (L : PolyominoPath m n) : List (ℕ × ℕ) :=
  L.stepEndpoints.map fun (u, v) ↦ (u - 1, v)

def black_cell_locations (U : PolyominoPath m n) : List (ℕ × ℕ) :=
  U.stepEndpoints.map fun (u, v) ↦ (u, v - 1)

/-- Definitions of eligible set and compute black labels. -/
def eligible_set (green_cells : List (ℕ × ℕ)) (h : ℕ) : List ℕ :=
  (List.range green_cells.length).filterMap fun i ↦
    if (green_cells[i]!).2 ≤ h then some (i + 1) else none

def compute_black_labels (green_cells : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) : List ℕ :=
  let rec loop (locs : List (ℕ × ℕ)) (used : List ℕ) (acc : List ℕ) : List ℕ :=
    (match locs with
    | [] => acc.reverse
    | (_, h) :: rest =>
      let eligible := eligible_set green_cells h
      let available := eligible.filter (fun x ↦ ¬used.contains x)
      let choice := available.maximum
      match choice with
      | some b => loop rest (b :: used) (b :: acc)
      | none => acc.reverse)
  loop black_locs [] []

/-- Definition of `Phi_blocks` which computes the blocks of the partition. -/
def Phi_blocks (P : Polyomino m n) : Finset (Finset ℕ) :=
  let U := P.upper
  let L := P.lower
  let green := green_cells L
  let black_locs := black_cell_locations U
  let black_labels := compute_black_labels green black_locs
  let rows := black_locs.map Prod.snd
  let zipped := List.zip black_labels rows
  let blocks_list := (List.range n).map fun r ↦ (zipped.filter fun (_, row) ↦ row == r).map Prod.fst
  blocks_list.toFinset.image List.toFinset

/-- Definitions of the steps for the lower and upper paths of the reconstructed polyomino. -/
def Psi_lower_steps (P : NC (N m n) m) : List Bool :=
  let blocks := P.sorted_blocks
  let maxima := blocks.map block_max
  let rec aux (l : List ℕ) (prev : ℕ) : List Bool :=
    (match l with
    | [] => []
    | b :: rest =>
      let count := if prev == 0 then b else b - prev - 1
      List.replicate count false ++ [true] ++ aux rest b)
  aux maxima 0

def Psi_upper_steps (P : NC (N m n) m) : List Bool :=
  let blocks := P.sorted_blocks
  let block_steps (B : Finset ℕ) : List Bool := true :: List.replicate (B.card - 1) false
  (blocks.map block_steps).flatten ++ [false]

lemma Psi_upper_steps_count_true_eq_length_blocks (P : NC (N m n) m) :
    (Psi_upper_steps P).count true = P.sorted_blocks.length := by
  unfold Psi_upper_steps
  induction P.sorted_blocks <;> simp_all +arith [List.count]

/-- Auxiliary function for `Psi_lower_steps`. -/
def Psi_lower_steps_aux (l : List ℕ) (prev : ℕ) : List Bool :=
  match l with
  | [] => []
  | b :: rest =>
    let count := if prev == 0 then b else b - prev - 1
    List.replicate count false ++ [true] ++ Psi_lower_steps_aux rest b

/-- The number of blocks in `sorted_blocks P` is `n`. Only requires `[NeZero m]`. -/
lemma sorted_blocks_length (P : NC (N m n) m) [NeZero m] : P.sorted_blocks.length = n := by
  convert P.sorted_blocks_length
  unfold N
  have : m ≥ 1 := Nat.pos_of_ne_zero (NeZero.ne m)
  omega

/-- The number of North steps in the upper path is `n`. Only requires `[NeZero m]`. -/
lemma Psi_upper_steps_count_north (P : NC (N m n) m) [NeZero m] :
    (Psi_upper_steps P).count true = n := by
  convert Psi_upper_steps_count_true_eq_length_blocks P using 1
  exact Eq.symm (sorted_blocks_length P)

/-- The number of East steps in the upper path is `m`. Only requires `[NeZero m]`. -/
lemma Psi_upper_steps_count_east (P : NC (N m n) m) [NeZero m] :
    (Psi_upper_steps P).count false = m := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  have h_total_false : (Psi_upper_steps P).count false = ∑ B ∈ P.parts, (B.card - 1) + 1 := by
    -- The total count of false steps in the upper path is the sum of the
          -- counts from each block plus the final false step.
    have h_total_false_count :
      (Psi_upper_steps P).count false =
        (List.map (fun B ↦ (true :: List.replicate (B.card - 1) false).count false)
              P.sorted_blocks).sum +
          1 := by
      unfold Psi_upper_steps
      induction' P.sorted_blocks using List.reverseRecOn with B blocks ih <;>
        aesop
          -- Since `sorted_blocks P` is a permutation of `P.parts`, their sums are equal.
    have h_perm : List.Perm P.sorted_blocks (Finset.toList P.parts) :=
      Finset.sort_perm_toList P.parts blockRel
    rw [h_total_false_count, ← Finset.sum_map_toList, ← h_perm.map _ |> List.Perm.sum_eq]
    aesop
  have h_sum_card : ∑ B ∈ P.parts, B.card = N m n := by
    have := P.1.sum_card_parts
    aesop
  have h_sum_card_minus_one : ∑ B ∈ P.parts, (B.card - 1) = ∑ B ∈ P.parts, B.card - P.parts.card := by
    rw [Nat.sub_eq_of_eq_add]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Nat.sub_add_cancel (Finset.card_pos.mpr (P.nonempty_of_mem_parts hx))]
  have := P.blocks_card
  unfold N at *
  omega

/-- Lemma stating that the number of true steps in `Psi_lower_steps_aux` equals
  the length of the input list. -/
lemma Psi_lower_steps_aux_count_true (l : List ℕ) (prev : ℕ) :
    (Psi_lower_steps_aux l prev).count true = l.length := by
  induction' l with b l ih generalizing prev <;> simp_all +arith [Psi_lower_steps_aux]
  rw [List.count_replicate]
  aesop

/-- The number of North steps in the lower path is `n`. Only requires `[NeZero m]`. -/
lemma Psi_lower_steps_count_north (P : NC (N m n) m) [NeZero m] :
    (Psi_lower_steps P).count true = n := by
  -- By `sorted_blocks_length`, `blocks.length = n`.
  have := sorted_blocks_length P
  have := Psi_lower_steps_aux_count_true (List.map block_max P.sorted_blocks) 0
  simp_all [Psi_lower_steps]
  convert this using 1
    -- By definition of `Psi_lower_steps.aux`, it is equal to `Psi_lower_steps_aux`.
  have h_aux_eq :
    ∀ (l : List ℕ) (prev : ℕ), Psi_lower_steps.aux l prev = Psi_lower_steps_aux l prev := by
    intros l prev
    induction' l with b l ih generalizing prev <;>
      simp [*, Psi_lower_steps.aux, Psi_lower_steps_aux]
  rw [h_aux_eq]

/-- Definition of `telescoping_sum` and lemma equating it to the false count of
  `Psi_lower_steps_aux`. -/
def telescoping_sum (l : List ℕ) (prev : ℕ) : ℕ :=
  match l with
  | [] => 0
  | b :: rest => (if prev == 0 then b else b - prev - 1) + telescoping_sum rest b

lemma Psi_lower_steps_aux_count_false_eq_sum (l : List ℕ) (prev : ℕ) :
    (Psi_lower_steps_aux l prev).count false = telescoping_sum l prev := by
  -- By definition of `telescoping_sum`, we have that it equals the sum of
      -- the differences between consecutive elements in the list.
  induction' l with b l ih generalizing prev <;> norm_num [Psi_lower_steps_aux, telescoping_sum]
  exact ih b

/-- The telescoping sum of a strictly increasing list of positive integers,
    starting with `prev = 0`, equals the last element minus `length - 1`.
-/
lemma telescoping_sum_eq_last_sub_length (l : List ℕ) (hl : l.Pairwise (· < ·))
    (hpos : ∀ x ∈ l, x > 0) (h_len : l.length > 0) :
    telescoping_sum l 0 = l.getLast (List.ne_nil_of_length_pos h_len) - (l.length - 1) := by
  revert hl hpos h_len
  exact List.rec (motive := fun l ↦
      ∀ (hl : l.Pairwise (· < ·)) (hpos : ∀ x ∈ l, x > 0) (h_len : l.length > 0),
        telescoping_sum l 0 = l.getLast (List.ne_nil_of_length_pos h_len) - (l.length - 1)) (by
        intro hl hpos h_len
        contradiction) (by
        intro x l ih hl hpos h_len
        by_cases h : l.length > 0
        · have := ih (List.pairwise_cons.mp hl |>.2) (fun y hy ↦ hpos y (by simp [hy])) h
          simp_all +decide [List.getLast_eq_getElem]
          rcases l with (_ | ⟨y, l⟩) <;> simp_all +decide
          · contradiction
          · simp_all +decide [telescoping_sum]
            split_ifs <;> omega
        · simp_all +decide
          aesop)
      l

def Psi_maxima (P : NC (N m n) m) : List ℕ :=
  P.sorted_blocks.map block_max

/-- If `A` and `B` are distinct blocks of a non-crossing partition `P` and
  `A ≤ B` in the block order, then `max(A) < max(B)`. -/
lemma blockRel_lt_of_ne {n k : ℕ} (P : NC n k) {A B : Finset ℕ} (hA : A ∈ P.parts)
    (hB : B ∈ P.parts) (h : blockRel A B) (hne : A ≠ B) : block_max A < block_max B := by
  -- Since `P` is a non-crossing partition, `A` and `B` are either disjoint or
    -- disjoint except for a common element.
  contrapose! hne
  have h_max_eq : block_max A = block_max B := by
    exact
      le_antisymm (le_of_not_gt fun h' ↦ absurd h (not_le_of_gt (Prod.Lex.lt_iff.2 (Or.inl h'))))
        hne
  have h_max_eq : A.max' (P.nonempty_of_mem_parts hA) = B.max' (P.nonempty_of_mem_parts hB) := by
    unfold block_max at h_max_eq
    grind
  have h_disjoint : Disjoint A B ∨ A = B := by
    have h_disjoint : ∀ A B : Finset ℕ, A ∈ P.parts → B ∈ P.parts → A ≠ B → Disjoint A B :=
      fun A B hA hB hne ↦ P.FP.disjoint hA hB hne
    exact or_iff_not_imp_right.2 fun h ↦ h_disjoint A B hA hB h
  cases h_disjoint <;> simp_all [Finset.disjoint_left]
  exact False.elim <|
      ‹∀ a ∈ A, a ∉ B› _ (Finset.max'_mem _ <| P.nonempty_of_mem_parts hA) <|
        h_max_eq ▸ Finset.max'_mem _ (P.nonempty_of_mem_parts hB)

/-- The list of blocks of a non-crossing partition `P`, when sorted by
  `blockRel`, is indeed sorted by `blockRel`. -/
lemma sorted_blocks_sorted {n k : ℕ} (P : NC n k) : P.sorted_blocks.Pairwise blockRel := by
  -- By definition of `Finset.sort`, the list of blocks is sorted by the blockRel relation.
  apply Finset.pairwise_sort

/-- The list of maxima of the blocks of `P` is strictly sorted. -/
lemma Psi_maxima_strict_sorted (P : NC (N m n) m) : (Psi_maxima P).Pairwise (· < ·) := by
  -- Since the blocks are sorted by their maximum elements, the maximum
    -- elements of the sorted blocks are also sorted.
  have h_sorted_max : List.Pairwise (fun A B ↦ blockRel A B ∧ A ≠ B) P.sorted_blocks := by
    have h_sorted_max : List.Pairwise blockRel P.sorted_blocks := by exact sorted_blocks_sorted P
    have h_nodup : List.Nodup P.sorted_blocks := by
      have h_nodup : List.Nodup (P.parts.toList) := by exact Finset.nodup_toList _
      exact List.Perm.nodup_iff (by exact NC.sorted_blocks_toList_Perm P) |>.2 h_nodup
    rw [List.pairwise_iff_get] at *
    exact fun i j hij ↦
      ⟨h_sorted_max i j hij, fun h ↦
        hij.ne <| by
          have := List.nodup_iff_injective_get.mp h_nodup
          have := @this i j
          aesop⟩
  have h_sorted_max : List.Pairwise (fun A B ↦ block_max A < block_max B) P.sorted_blocks := by
    have h_sorted_max :
      ∀ A B : Finset ℕ,
        A ∈ P.sorted_blocks →
          B ∈ P.sorted_blocks → blockRel A B ∧ A ≠ B → block_max A < block_max B := by
      intros A B hA hB hAB
      apply blockRel_lt_of_ne P
          (by exact Finset.mem_sort (α := Finset ℕ) blockRel |>.1 hA |> fun h ↦ by simpa using h)
          (by exact Finset.mem_sort (α := Finset ℕ) (blockRel) |>.1 hB |> fun x ↦ by aesop) hAB.left
          hAB.right
    rw [List.pairwise_iff_get] at *
    exact fun i j hij ↦ h_sorted_max _ _ (by simp) (by simp) (by solve_by_elim)
  convert h_sorted_max.map _
  rotate_left
  exact ℕ
  exact fun x y ↦ x < y
  exact fun x ↦ block_max x
  aesop

/-- The length of the list of maxima is `n`. -/
lemma Psi_maxima_length (P : NC (N m n) m) [NeZero m] : (Psi_maxima P).length = n := by
  unfold Psi_maxima
  rw [List.length_map, sorted_blocks_length P]

/-- If a list is sorted and contains an element `y` that is ≥ every element,
    then the last element of the list is `y`. -/
lemma List.Pairwise.getLast_eq_of_mem_of_forall_le {α : Type*} [LinearOrder α] (l : List α)
    (h_sorted : l.Pairwise (· ≤ ·)) (y : α) (hy_mem : y ∈ l) (hy_max : ∀ x ∈ l, x ≤ y) :
    l.getLast (List.ne_nil_of_mem hy_mem) = y := by
  induction' l using List.reverseRecOn with l ih
  · contradiction
  · simp +zetaDelta at *
    exact le_antisymm (hy_max _ (Or.inr rfl))
        (hy_max _ (Or.inr rfl) |> fun h ↦ by
          have := List.pairwise_append.mp h_sorted
          aesop)

/-- The last element of the list of maxima is `N m n`. -/
lemma Psi_maxima_last_eq_N (P : NC (N m n) m) [NeZero m] (hn : n > 0) :
    (Psi_maxima P).getLast
        (List.ne_nil_of_length_pos (by
            rw [Psi_maxima_length P]
            exact hn)) =
      N m n := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  apply List.Pairwise.getLast_eq_of_mem_of_forall_le
  · exact (List.Pairwise.imp_of_mem (fun x y h ↦ le_of_lt h) (Psi_maxima_strict_sorted P))
  · -- Since the partition has n blocks and each block must have a maximum, the maximum of the last block should be N m n.
    have h_max_last : ∃ B ∈ P.parts, block_max B = N m n := by
      have h_last_block_max : N m n ∈ P.parts.sup id := by
        have h_last_block_max : N m n ∈ Finset.Icc 1 (N m n) :=
          Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt (by omega), le_rfl⟩
        have := P.FP.sup_parts
        aesop
      contrapose! h_last_block_max
      simp_all [block_max]
      intro x hx
      specialize h_last_block_max x hx
      split_ifs at h_last_block_max <;> simp_all [Finset.max']
      exact fun h ↦
        h_last_block_max <|
          le_antisymm (Finset.sup'_le _ _ fun y hy ↦ Finset.mem_Icc.mp (P.FP.le hx hy) |>.2)
            (Finset.le_sup' (fun y ↦ y) h)
    obtain ⟨B, hB₁, hB₂⟩ := h_max_last
    have h_max_last : B ∈ P.sorted_blocks := by
      unfold NC.sorted_blocks
      aesop
    unfold Psi_maxima
    aesop
  · unfold Psi_maxima
    intro x hx
    obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, x = block_max B := by
      unfold NC.sorted_blocks at hx
      aesop
        -- Since $B$ is a block of $P$, its maximum element is at most $N m n$.
    have hB_max_le_N : ∀ b ∈ B, b ≤ N m n := by
      have := P.FP.le hB.1
      exact fun b hb ↦ Finset.mem_Icc.mp (this hb) |>.2
    unfold block_max at hB
    aesop

/-- `Psi_lower_steps` is equal to `Psi_lower_steps_aux` applied to the maxima. -/
lemma Psi_lower_steps_eq_aux (P : NC (N m n) m) :
    Psi_lower_steps P = Psi_lower_steps_aux (Psi_maxima P) 0 := by
  -- By definition of Psi_lower_steps, we have Psi_lower_steps P =
      -- Psi_lower_steps_aux (Psi_maxima P) 0.
  simp [Psi_lower_steps, Psi_maxima]
  congr! 1
  funext l prev
  exact (by
      -- By definition of `Psi_lower_steps.aux`, we have
          -- `Psi_lower_steps.aux l prev = Psi_lower_steps_aux l prev`.
      induction' l with b rest ih generalizing prev <;>
        simp [Psi_lower_steps.aux, Psi_lower_steps_aux]
      exact ih b)

/-- All elements in `Psi_maxima` are positive. -/
lemma Psi_maxima_pos (P : NC (N m n) m) : ∀ x ∈ Psi_maxima P, x > 0 := by
  simp [Psi_maxima]
  unfold block_max NC.sorted_blocks
  intro x hx
  split_ifs <;> simp_all [Finset.nonempty_iff_ne_empty]
  have := P.FP.le hx
  exact Finset.mem_Icc.mp (this (Finset.max'_mem x ‹_›)) |>.1

/-- The number of East steps in the lower path is `m`. -/
lemma Psi_lower_steps_count_east (P : NC (N m n) m) [NeZero m] (hn : n > 0) :
    (Psi_lower_steps P).count false = m := by
  have h_telescope : telescoping_sum (Psi_maxima P) 0 = N m n - (n - 1) := by
    convert telescoping_sum_eq_last_sub_length (Psi_maxima P) _ _ _
    any_goals linarith [Psi_maxima_length P]
    · exact Eq.symm (Psi_maxima_last_eq_N P hn)
    · exact Psi_maxima_strict_sorted P
    · exact fun x a ↦ Psi_maxima_pos P x a
  rw [Psi_lower_steps_eq_aux, Psi_lower_steps_aux_count_false_eq_sum, h_telescope]
  unfold N
  omega

/-- The upper path of the reconstructed polyomino. -/
def Psi_upper_path (P : NC (N m n) m) [NeZero m] : PolyominoPath m n :=
  { steps := Psi_upper_steps P
    count_north := Psi_upper_steps_count_north P
    count_east := Psi_upper_steps_count_east P }

/-- The lower path of the reconstructed polyomino. -/
def Psi_lower_path (P : NC (N m n) m) [NeZero m] (hn : n > 0) : PolyominoPath m n :=
  { steps := Psi_lower_steps P
    count_north := Psi_lower_steps_count_north P
    count_east := Psi_lower_steps_count_east P hn }

/-- If a list of disjoint finsets has all elements positive and bounded by `M`,
    then the sum of their cardinalities is at most `M`.
-/
lemma sum_card_le_max_of_disjoint_and_bounded_pos (L : List (Finset ℕ))
    (h_disjoint : L.Pairwise Disjoint) (M : ℕ) (h_bounded : ∀ B ∈ L, ∀ x ∈ B, x ≤ M)
    (h_pos : ∀ B ∈ L, ∀ x ∈ B, 0 < x) : (L.map Finset.card).sum ≤ M := by
  have h_union_card : (Finset.biUnion (L.toFinset) id).card ≤ M := by
    exact
      le_trans (Finset.card_le_card (show _ ⊆ Finset.Icc 1 M from fun x hx ↦ by aesop)) (by simp)
  convert h_union_card using 1
  have h_card_union :
    ∀ {L : List (Finset ℕ)},
      List.Pairwise Disjoint L →
        (Finset.card (Finset.biUnion (L.toFinset) id) = List.sum (List.map Finset.card L)) := by
    intros L h_disjoint
    induction' L with B L ih <;> simp_all +decide [Finset.disjoint_left]
  rw [h_card_union h_disjoint]

lemma sum_card_le_max_of_sorted_blocks (P : NC (N m n) m) (i : ℕ) (hi : i < n) :
    (P.sorted_blocks.take (i + 1)).foldl (fun acc B ↦ acc + B.card) 0 ≤
      block_max
        (P.sorted_blocks.get
          ⟨i, by
            have := P.sorted_blocks_length_add
            unfold N at *
            omega⟩) := by
  -- The sum of the cardinalities of the first i+1 blocks is at most the
      -- maximum of the (i+1)-th block.
  have h_sum_card_le_max :
    ∀ (L : List (Finset ℕ)),
      List.Pairwise Disjoint L →
        ∀ (M : ℕ),
          (∀ B ∈ L, ∀ x ∈ B, x ≤ M) →
            (∀ B ∈ L, ∀ x ∈ B, 0 < x) → (List.map Finset.card L).sum ≤ M :=
    by exact fun L a M a_1 a_2 ↦ sum_card_le_max_of_disjoint_and_bounded_pos L a M a_1 a_2
  generalize_proofs
  convert h_sum_card_le_max (List.take (i + 1) (P.sorted_blocks)) ?_
      (block_max ((P.sorted_blocks).get ⟨i, by omega⟩)) ?_ ?_ using 1
  · induction (List.take (i + 1) (P.sorted_blocks)) using List.reverseRecOn <;> aesop
  · have h_disjoint : List.Pairwise Disjoint P.sorted_blocks := by
      have h_disjoint :
        ∀ (B1 B2 : Finset ℕ),
          B1 ∈ P.parts.toList → B2 ∈ P.parts.toList → B1 ≠ B2 → Disjoint B1 B2 := by
        intro B1 B2 hB1 hB2 hne
        simp_all only [Finset.mem_toList, ne_eq]
        exact P.FP.disjoint hB1 hB2 hne
      have h_disjoint : List.Pairwise Disjoint (P.parts.toList) :=
        List.Pairwise.imp_of_mem (by grind) (Finset.nodup_toList _)
      exact (List.Perm.pairwise_iff (fun {x y} a ↦ id (Disjoint.symm a))
              (id (List.Perm.symm P.sorted_blocks_toList_Perm))).mp
          h_disjoint
    exact h_disjoint.sublist (List.take_sublist _ _)
  · have h_max_sorted :
      ∀ (B : Finset ℕ),
        B ∈ List.take (i + 1) P.sorted_blocks →
          block_max B ≤ block_max (P.sorted_blocks.get ⟨i, by grind⟩) := by
      have h_max_sorted : List.Pairwise (fun B1 B2 ↦ block_max B1 ≤ block_max B2) P.sorted_blocks := by
        have h_sorted : List.Pairwise (· ≤ ·) (List.map block_max P.sorted_blocks) :=
          List.Pairwise.imp_of_mem (fun x y ↦ le_of_lt) (Psi_maxima_strict_sorted P)
        simpa [List.pairwise_map] using h_sorted
      intro B hB
      have := List.pairwise_iff_get.mp h_max_sorted
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hB
      simp_all [List.getElem_take]
      by_cases h_cases : j.val < i
      · exact hj ▸ this ⟨j, by grind⟩ ⟨i, by grind⟩ h_cases
      · rw [← hj]
        rw [show j = ⟨i, by grind⟩ from
            le_antisymm (Nat.le_of_lt_succ <| by grind) (Nat.le_of_not_lt h_cases)]
    contrapose! h_max_sorted
    obtain ⟨B, hB₁, x, hx₁, hx₂⟩ := h_max_sorted
    refine' ⟨B, hB₁, _⟩
    unfold block_max at *
    split_ifs at * <;> simp_all
    · exact fun y hy ↦ lt_of_lt_of_le (hx₂ y hy) (Finset.le_max' _ _ hx₁)
    · exact lt_of_lt_of_le hx₂ (Finset.le_max' _ _ hx₁)
  · have h_pos : ∀ B ∈ P.sorted_blocks, ∀ x ∈ B, 0 < x := by
      intro B hB x hx
      simp_all only [Finset.mem_sort, NC.sorted_blocks]
      exact Finset.mem_Icc.mp (P.FP.le hB hx) |>.1
    exact fun B hB x hx ↦ h_pos B (List.mem_of_mem_take hB) x hx

/-- Definitions of the x-coordinates of the upper and lower paths at height `k`. -/
def Psi_upper_x (P : NC (N m n) m) (k : ℕ) : ℕ :=
  (P.sorted_blocks.take k).foldl (fun acc B ↦ acc + B.card) 0 - k

def Psi_lower_x (P : NC (N m n) m) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else
    if hk : k - 1 < P.sorted_blocks.length then
      block_max (P.sorted_blocks.get ⟨k - 1, hk⟩) - (k - 1)
    else 0

/-- The x-coordinate of the upper path at height `k` is strictly less than the
  x-coordinate of the lower path at height `k`, for `1 ≤ k ≤ n`. -/
lemma Psi_upper_x_lt_Psi_lower_x (P : NC (N m n) m) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Psi_upper_x P k < Psi_lower_x P k := by
  unfold Psi_upper_x Psi_lower_x
  rw [tsub_lt_iff_left]
  · have := sum_card_le_max_of_sorted_blocks P (k - 1) (by omega)
    grind
  · -- Each block has at least one element, so the sum of the first k blocks is at least k.
    have h_card_ge_one : ∀ B ∈ P.sorted_blocks, 1 ≤ B.card := by
      have h_card_ge_one : ∀ B ∈ P.parts, 1 ≤ B.card := by
        intro B hB
        have := P.FP.nonempty_of_mem_parts hB
        aesop
      unfold NC.sorted_blocks
      aesop
    have h_sum_ge_k :
      ∀ (l : List (Finset ℕ)),
        (∀ B ∈ l, 1 ≤ B.card) →
          ∀ k, k ≤ l.length → k ≤ List.foldl (fun acc B ↦ acc + B.card) 0 (List.take k l) := by
      intros l hl k hk
      induction' k with k ih
      · norm_num
      · rw [List.take_add_one]
        grind +ring
    exact h_sum_ge_k _ h_card_ge_one _ (by
          have := P.sorted_blocks_length_add
          unfold N at *
          omega)


def satisfies_hall_condition (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) : Prop :=
  ∀ k < black_locs.length, (eligible_set green (black_locs[k]!).2).length ≥ k + 1

/-- Definitions of `green_count` and `black_count`. -/
def green_count (L : PolyominoPath m n) (h : ℕ) : ℕ :=
  (green_cells L).countP (fun c ↦ c.2 ≤ h)

lemma compute_black_labels_nodup (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) :
    (compute_black_labels green black_locs).Nodup := by
  have h_unique :
    ∀ (locs : List (ℕ × ℕ)) (used : List ℕ) (acc : List ℕ),
      List.Nodup acc →
        (∀ x ∈ acc, x ∈ used) → List.Nodup (compute_black_labels.loop green locs used acc) := by
    intros locs used acc hacc hused
    induction' locs with loc locs ih generalizing used acc <;> simp_all [compute_black_labels.loop]
    cases h : List.maximum ((eligible_set green loc.2).filter (fun x ↦ !decide (x ∈ used))) <;>
      simp_all
    have := List.maximum_mem h
    aesop
  exact h_unique _ _ _ (by simp) (by simp)

/-- If the Hall condition is satisfied, `compute_black_labels` returns a list of
  the same length as `black_locs`. -/
lemma compute_black_labels_length_eq_of_hall (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ))
    (h_hall : satisfies_hall_condition green black_locs) :
    (compute_black_labels green black_locs).length = black_locs.length := by
  set L := black_locs
  set E : ℕ → List ℕ := fun h ↦ eligible_set green h
  set U : List ℕ → List ℕ := fun s ↦ s
  have h_loop_length :
    ∀ (locs : List (ℕ × ℕ)) (used : List ℕ) (acc : List ℕ),
      (∀ k < locs.length, (E (locs[k]!).2).length ≥ k + 1 + used.length) →
        (compute_black_labels.loop green locs used acc).length = locs.length + acc.length := by
    intros locs used acc h_hall
    induction' locs with loc locs ih generalizing used acc
    · simp [compute_black_labels.loop]
    · have h_loop_def :
        compute_black_labels.loop green (loc :: locs) used acc =
          match List.maximum (E loc.2 |>.filter fun x ↦ ¬used.contains x) with
          | some b => compute_black_labels.loop green locs (b :: used) (b :: acc)
          | none => acc.reverse :=
        rfl
      cases h : List.maximum (E loc.2 |>.filter fun x ↦ ¬used.contains x) <;> simp_all
      · specialize h_hall 0
        simp_all
        have h_card : (E loc.2).toFinset.card ≤ used.length := by
          exact (Finset.card_le_card <|
                  show (E loc.2 |> List.toFinset) ⊆ used.toFinset from fun x hx ↦ by aesop).trans
              (List.toFinset_card_le _)
        have h_card : (E loc.2).length ≤ (E loc.2).toFinset.card := by
          rw [List.toFinset_card_of_nodup]
          exact List.Nodup.filterMap (fun x hx ↦ by aesop) (List.nodup_range)
        omega
      · grind
  simpa using h_loop_length black_locs [] [] fun k hk ↦ by simpa using h_hall k hk

/-- The labels returned by `compute_black_labels` are valid indices (1-based).
-/
lemma compute_black_labels_subset (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) :
    ∀ x ∈ compute_black_labels green black_locs, x ∈ List.range (green.length + 1) ∧ x ≠ 0 := by
  -- By definition of `compute_black_labels`, the labels are chosen from the eligible set, which consists of indices `i + 1` where the green cell's height is ≤ `h`.
  have h_eligible : ∀ x ∈ compute_black_labels green black_locs, ∃ i < green.length, x = i + 1 := by
    intro x hx
    contrapose! hx
    have h_eligible :
      ∀ (locs : List (ℕ × ℕ)) (used : List ℕ) (acc : List ℕ),
        (∀ i < green.length, x ≠ i + 1) →
          x ∉ acc → x ∉ compute_black_labels.loop green locs used acc := by
      intros locs used acc hx hacc
      induction' locs with loc locs ih generalizing used acc <;>
        simp_all +decide [compute_black_labels.loop]
      cases h :
          List.maximum (List.filter (fun x ↦ !decide (x ∈ used)) (eligible_set green loc.2)) <;>
        simp_all +decide
      have := List.maximum_mem h
      simp_all +decide [eligible_set]
      grind +qlia
    exact h_eligible _ _ _ hx (by simp +decide)
  grind

lemma compute_black_labels_is_perm (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ))
    (h_hall : satisfies_hall_condition green black_locs)
    (h_len : green.length = black_locs.length) :
    (compute_black_labels green black_locs).Perm (List.range (green.length + 1)).tail := by
  have h_nodup : (compute_black_labels green black_locs).Nodup :=
    compute_black_labels_nodup green black_locs
  have h_range :
    ∀ x ∈ compute_black_labels green black_locs, x ∈ List.range (green.length + 1) ∧ x ≠ 0 :=
    fun x a ↦ compute_black_labels_subset green black_locs x a
  have h_length : (compute_black_labels green black_locs).length = black_locs.length :=
    compute_black_labels_length_eq_of_hall green black_locs h_hall
  have h_perm :
    (compute_black_labels green black_locs).toFinset = Finset.Ico 1 (green.length + 1) := by
    refine' Finset.eq_of_subset_of_card_le (fun x hx ↦ _) _
    · exact Finset.mem_Ico.mpr
          ⟨Nat.pos_of_ne_zero (h_range x (List.mem_toFinset.mp hx) |>.2),
            List.mem_range.mp (h_range x (List.mem_toFinset.mp hx) |>.1)⟩
    · rw [List.toFinset_card_of_nodup h_nodup]
      aesop
  rw [List.perm_iff_count]
  intro x
  by_cases hx : x ∈ compute_black_labels green black_locs <;> simp_all [Finset.ext_iff]
  · exact ⟨x - 1, by omega, by omega⟩
  · grind +ring

lemma Phi_blocks_pairwise_disjoint (P : Polyomino m n) :
    (Phi_blocks P : Set (Finset ℕ)).Pairwise Disjoint := by
  have h_black_labels_unique :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).Nodup :=
    compute_black_labels_nodup (green_cells P.lower) (black_cell_locations P.upper)
  unfold Phi_blocks
  intro x hx y hy hxy
  simp_all [Finset.disjoint_left]
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  intro z hz₁ hz₂
  simp_all [List.mem_toFinset]
  rw [List.mem_iff_get] at hz₁ hz₂
  obtain ⟨i, hi⟩ := hz₁
  obtain ⟨j, hj⟩ := hz₂
  simp_all
  have := List.nodup_iff_injective_get.mp h_black_labels_unique
  have := @this ⟨i, i.2.trans_le (by simp)⟩ ⟨j, j.2.trans_le (by simp)⟩
  simp_all

lemma vertex_y_step_eq (p : PolyominoPath m n) (k : ℕ) (hk : k < m + n) :
    (p.vertices[k + 1]!).2 = (p.vertices[k]!).2 + if p.steps[k]! then 1 else 0 := by
  have h_vertices_aux :
    ∀ (x y : ℕ) (steps : List Bool),
      (PolyominoPath.vertices.aux x y steps).length = steps.length + 1 := by
    intro x y steps
    induction' steps with b l ih generalizing x y <;> simp +arith [*]
    · rfl
    · cases b <;> simp +arith [*, PolyominoPath.vertices.aux]
  rcases p with ⟨steps, h⟩
  simp
  have h_vertices_aux :
    ∀ (x y : ℕ) (steps : List Bool),
      ∀ (k : ℕ),
        k < steps.length →
          (PolyominoPath.vertices.aux x y steps)[k + 1]!.2 =
            (PolyominoPath.vertices.aux x y steps)[k]!.2 + if steps[k]? = some true then 1 else 0 := by
    intros x y steps k hk
    induction' steps with step steps ih generalizing x y k
    · contradiction
    rcases k with (_ | k)
    swap
    · simp_all +arith only [add_lt_add_iff_right, getElem!_pos, List.getElem!_eq_getElem?_getD,
        getElem?_pos, Option.some.injEq, List.length_cons, PolyominoPath.vertices.aux,
        List.getElem_cons_succ, List.getElem?_cons_succ]
    simp_all +arith only [add_lt_add_iff_right, getElem!_pos, List.getElem!_eq_getElem?_getD,
      getElem?_pos, Option.some.injEq, List.length_cons, lt_add_iff_pos_left, add_pos_iff,
      zero_lt_one, or_true, PolyominoPath.vertices.aux, zero_add, List.getElem_cons_succ,
      Nat.ofNat_pos, List.getElem_cons_zero]
    cases step <;> simp
    · cases steps <;> simp_all [PolyominoPath.vertices.aux]
    · induction steps <;> simp [*, PolyominoPath.vertices.aux] at *
  convert h_vertices_aux 0 0 steps k (by grind) using 1
  · simp only [List.getElem!_eq_getElem?_getD]
    congr
  cases h : steps[k]?
  · simp
    rfl
  · rename_i h_1 count_east val
    subst count_east h_1
    simp_all only [add_lt_add_iff_right, getElem!_pos, List.getElem!_eq_getElem?_getD, getElem?_pos,
      Option.some.injEq, List.count_false_add_count_true, Option.getD_some,
      Nat.add_right_cancel_iff]
    subst h
    rfl


lemma List.eq_head_append_take_drop_last {α : Type*} [Inhabited α] (l : List α) (h : l.length ≥ 2) :
    l = l.head! :: (l.tail.take (l.length - 2)) ++ [l.getLast!] := by
  rcases l with (_ | ⟨x, _ | ⟨y, l⟩⟩) <;> simp_all
  cases l <;> simp [List.getLast?]
  induction ‹List α› <;> simp_all [List.getLast]
  induction ‹List α› using List.reverseRecOn <;> aesop

/-- Decomposition of vertices into head, `stepEndpoints`, and last. -/
lemma vertices_eq_cons_append (p : PolyominoPath m n) [NeZero m] (hn : n > 0) :
    p.vertices = p.vertices.head! :: p.stepEndpoints ++ [p.vertices.getLast!] := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  convert List.eq_head_append_take_drop_last _ _
  · unfold PolyominoPath.stepEndpoints N
    simp [vertices_length]
  · rw [vertices_length]
    omega

lemma upper_ends_with_east (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.upper.steps.getLast! = false := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  have h_upper_last_step :
    P.upper.steps.length = m + n ∧ P.upper.steps.count true = n ∧ P.upper.steps.count false = m := by
    have h_upper_last_step :
      P.upper.steps.length = m + n ∧ P.upper.steps.count true = n ∧ P.upper.steps.count false = m := by
      refine ⟨?_, P.upper.count_north, P.upper.count_east⟩
      have h_upper_last_step :
        P.upper.steps.length = P.upper.steps.count true + P.upper.steps.count false := by grind
      rw [h_upper_last_step, P.upper.count_north, P.upper.count_east, add_comm]
    exact h_upper_last_step
  have h_y_diff_last : y_diff P (m + n) = 0 := y_diff_last P
  have h_y_diff_penultimate : y_diff P (m + n - 1) > 0 := by
    convert y_diff_pos P (Nat.sub_pos_of_lt (by omega)) (Nat.sub_lt (by omega) zero_lt_one) using 1
  have h_y_diff_step :
    y_diff P (m + n) =
      y_diff P (m + n - 1) + (if P.upper.steps[m + n - 1]! then 1 else 0) -
        (if P.lower.steps[m + n - 1]! then 1 else 0) := by
    have h_y_diff_step :
      y_diff P (m + n) =
        y_diff P (m + n - 1) + (P.upper.vertices[m + n]!).2 - (P.upper.vertices[m + n - 1]!).2 -
          ((P.lower.vertices[m + n]!).2 - (P.lower.vertices[m + n - 1]!).2) := by
      unfold y_diff
      ring_nf
      simp +zetaDelta at *
      ring!
    have h_y_diff_step :
      (P.upper.vertices[m + n]!).2 =
          (P.upper.vertices[m + n - 1]!).2 + (if P.upper.steps[m + n - 1]! then 1 else 0) ∧
        (P.lower.vertices[m + n]!).2 =
          (P.lower.vertices[m + n - 1]!).2 + (if P.lower.steps[m + n - 1]! then 1 else 0) := by
      have h_y_diff_step :
        ∀ p : PolyominoPath m n,
          ∀ k < m + n,
            (p.vertices[k + 1]!).2 = (p.vertices[k]!).2 + (if p.steps[k]! then 1 else 0) :=
        fun p k a ↦ vertex_y_step_eq p k a
      refine ⟨?_, ?_⟩
      · simpa only [Nat.sub_add_cancel (by grind : 1 ≤ m + n)] using
          h_y_diff_step P.upper (m + n - 1) (Nat.sub_lt (by grind) (by grind))
      · simpa only [Nat.sub_add_cancel (by grind : 1 ≤ m + n)] using
          h_y_diff_step P.lower (m + n - 1) (Nat.sub_lt (by grind) (by grind))
    split_ifs at * <;> omega
  grind

/-- `green_count` is equivalent to counting `stepEndpoints` with height `≤ h`. -/
lemma green_count_eq_stepEndpoints_count (L : PolyominoPath m n) (h : ℕ) :
    green_count L h = L.stepEndpoints.countP (fun v ↦ v.2 ≤ h) := by
  have h_inj :
    (L.stepEndpoints.map (fun (u, v) ↦ (u - 1, v))).countP (fun c ↦ c.2 ≤ h) =
      L.stepEndpoints.countP (fun c ↦ c.2 ≤ h) := by
    rw [List.countP_map]
    congr! 2
  convert h_inj using 1

/-- The `i`-th step endpoint is the `(i+1)`-th vertex. -/
lemma stepEndpoints_getElem (p : PolyominoPath m n) (i : ℕ) (hi : i < N m n) :
    p.stepEndpoints[i]? = p.vertices[i + 1]? := by
  unfold PolyominoPath.stepEndpoints
  aesop


lemma black_heights_ge_green_heights (P : Polyomino m n) (k : ℕ) (hk : k < N m n) :
    (green_cells P.lower)[k]!.2 ≤ (black_cell_locations P.upper)[k]!.2 := by
  -- By definition of `Phi`, we know that for any `k`, the height of the k-th
      -- green cell is at most the height of the k-th black cell.
  have h_heights : ∀ k < N m n, (P.lower.vertices[k + 1]!).2 ≤ (P.upper.vertices[k + 1]!).2 - 1 := by
    intro k hk
    have h_y_diff_pos : y_diff P (k + 1) > 0 := by
      apply y_diff_pos P (by omega) (by exact Nat.lt_pred_iff.mp hk)
    exact Nat.le_sub_one_of_lt (by
          norm_num [y_diff] at *
          omega)
  convert h_heights k hk using 1
  · unfold green_cells
    rw [show P.lower.stepEndpoints = List.take (N m n) (List.tail P.lower.vertices) from ?_]
    · grind
    · exact rfl
  · unfold black_cell_locations
    have h_stepEndpoints : ∀ k < N m n, (P.upper.stepEndpoints)[k]! = (P.upper.vertices[k + 1]!) := by
      unfold PolyominoPath.stepEndpoints
      aesop
    convert congr_arg Prod.snd (congr_arg (fun x ↦ (x.1, x.2 - 1)) (h_stepEndpoints k hk)) using 1
    cases h : P.upper.stepEndpoints[k]? <;> aesop

/-- The green heights are sorted. -/
lemma green_heights_sorted (L : PolyominoPath m n) : (green_heights L).Pairwise (· ≤ ·) := by
  have h_sorted : List.Pairwise (· ≤ ·) (L.vertices.map Prod.snd) := by
    convert PolyominoPath.y_coords_mono L using 1
  convert h_sorted.sublist ?_ using 1
  exact List.Sublist.map _ <| List.take_sublist _ _ |> List.Sublist.trans <| List.tail_sublist _

/-- The Hall condition is satisfied for the green and black cells of a `Polyomino`. -/
lemma hall_condition_of_polyomino (P : Polyomino m n) :
    satisfies_hall_condition (green_cells P.lower) (black_cell_locations P.upper) := by
  intro k hk_lt_length
  have h_green_le_black :
    ∀ i ≤ k, (green_cells P.lower)[i]!.snd ≤ (black_cell_locations P.upper)[k]!.snd := by
    intro i hi_le_k
    have h_green_le_black_i : (green_cells P.lower)[i]!.snd ≤ (green_cells P.lower)[k]!.snd := by
      have h_green_le_black_i : (green_heights P.lower)[i]! ≤ (green_heights P.lower)[k]! := by
        have h_green_le_black_i : (green_heights P.lower)[i]! ≤ (green_heights P.lower)[k]! := by
          have h_sorted : List.Pairwise (· ≤ ·) (green_heights P.lower) := by
            exact green_heights_sorted P.lower
          have h_sorted :
            ∀ i j : ℕ,
              i ≤ j →
                j < (green_heights P.lower).length →
                  (green_heights P.lower)[i]! ≤ (green_heights P.lower)[j]! := by
            intros i j hij hj_lt_length
            have h_sorted :
              ∀ i j : ℕ,
                i < j →
                  j < (green_heights P.lower).length →
                    (green_heights P.lower)[i]! ≤ (green_heights P.lower)[j]! := by
              intros i j hij hj_lt_length
              exact (by
                  have := List.pairwise_iff_get.mp h_sorted
                  convert this ⟨i, by omega⟩ ⟨j, by omega⟩ hij using 1 <;> simp [hj_lt_length]
                  rw [List.getElem?_eq_getElem]
                  aesop)
            cases lt_or_eq_of_le hij <;> aesop
          apply h_sorted i k hi_le_k
          convert hk_lt_length using 1
          unfold green_heights black_cell_locations
          simp [List.length_map]
          unfold PolyominoPath.stepEndpoints
          simp
          rw [vertices_length, vertices_length]
        exact h_green_le_black_i
      convert h_green_le_black_i using 1 <;> simp [green_heights, green_cells]
      · cases h : P.lower.stepEndpoints[i]? <;> aesop
      · cases h : P.lower.stepEndpoints[k]? <;> aesop
    apply le_trans h_green_le_black_i
        (black_heights_ge_green_heights P k (by
            refine' lt_of_lt_of_le hk_lt_length _
            simp +arith [black_cell_locations, N]
            unfold PolyominoPath.stepEndpoints
            aesop))
          -- The eligible set contains the indices 1 to k+1 because each green cell
              -- up to k satisfies the condition.
  have h_eligible_set :
    List.toFinset
        (List.filterMap
          (fun i ↦
            if (green_cells P.lower)[i]!.snd ≤ (black_cell_locations P.upper)[k]!.snd then
              some (i + 1)
            else none)
          (List.range (green_cells P.lower).length)) ⊇
      Finset.Icc 1 (k + 1) := by
    intro i hiaesop
    simp +zetaDelta at *
    refine' ⟨i - 1, _, _, _⟩ <;> rcases hiaesop with ⟨_, _⟩ <;> rcases i with (_ | i) <;>
      simp_all +arith
    refine' lt_of_le_of_lt ‹_› _
    convert hk_lt_length using 1
    unfold green_cells black_cell_locations
    simp +arith
    unfold PolyominoPath.stepEndpoints
    simp +arith
    unfold N
    rw [vertices_length, vertices_length]
  have h_eligible_set_card :
    (List.filterMap
          (fun i ↦
            if (green_cells P.lower)[i]!.snd ≤ (black_cell_locations P.upper)[k]!.snd then
              some (i + 1)
            else none)
          (List.range (green_cells P.lower).length)).length ≥
      (Finset.Icc 1 (k + 1)).card :=
    by exact le_trans (Finset.card_le_card h_eligible_set) (List.toFinset_card_le _)
  convert h_eligible_set_card using 1
  norm_num

/-- The upper path of a `Polyomino` starts with a North step. -/
lemma upper_starts_with_north (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.upper.steps.head? = some true := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  by_contra htra
  have h_upper_first_vertex : (P.upper.vertices[1]!) = (1, 0) := by
    rcases k : P.upper.steps <;> simp_all
    · have := P.upper.count_north
      have := P.upper.count_east
      aesop
    · simp_all [PolyominoPath.vertices]
      induction ‹List Bool› <;>
        simp_all [PolyominoPath.vertices.aux]
          -- Since the upper path starts with a false step, the first vertex of the
              -- lower path must also be (1,0).
  have h_lower_first_vertex : (P.lower.vertices[1]!) = (1, 0) := by
    have h_lower_first_vertex : (P.lower.vertices[1]!).2 = 0 := by
      have h_lower_first_vertex : (P.lower.vertices[1]!).2 ≤ (P.upper.vertices[1]!).2 := by
        have h_lower_first_vertex :
          ∀ k < m + n, (P.lower.vertices[k]!).2 ≤ (P.upper.vertices[k]!).2 := by
          intros k hk
          have h_lower_first_vertex :
            ∀ k < m + n, (P.lower.vertices[k]!).2 ≤ (P.upper.vertices[k]!).2 := by
            intros k hk
            have h_y_diff_nonneg : ∀ k < m + n, 0 ≤ y_diff P k := by
              intros k hk
              by_cases hk_zero : k = 0
              · exact hk_zero.symm ▸ by simp [y_diff_zero]
              · exact le_of_lt (y_diff_pos P (Nat.pos_of_ne_zero hk_zero) hk)
            exact le_of_not_gt fun h ↦ by
                have := h_y_diff_nonneg k hk
                exact this.not_gt <| by
                    unfold y_diff
                    aesop
          exact h_lower_first_vertex k hk
        exact h_lower_first_vertex 1 (by omega)
      aesop
    have h_lower_first_vertex : (P.lower.vertices[1]!).1 + (P.lower.vertices[1]!).2 = 1 := by
      convert vertex_coord_sum P.lower (k := 1) _
      rw [vertices_length]
      omega
    aesop
      -- Since the upper and lower paths touch only at the ends, this contradicts
          -- the assumption that the upper path starts with a false step.
  have h_touch : (P.upper.vertices[1]!) ∈ P.lower.vertices := by
    convert List.getElem_mem _
    convert h_upper_first_vertex.trans h_lower_first_vertex.symm
    refine Eq.symm (getElem!_pos P.lower.vertices 1 ?_)
    all_goals
      rw [vertices_length]
      omega
  have h_touch : P.upper.vertices[1]! ∈ P.upper.vertices ∩ P.lower.vertices := by
    have h_touch : P.upper.vertices.length ≥ 2 := by
      rw [vertices_length]
      omega
    grind
  rw [P.touch_only_at_ends] at h_touch
  aesop

/-- A discrete function with step size `0` or `1` starting at `0` and ending at
  `m` covers the range `0` to `m`. -/
lemma range_subset_of_step_one_surjective (f : ℕ → ℕ) (n : ℕ) (h0 : f 0 = 0) (hn : f n = m)
    (hstep : ∀ k < n, f (k + 1) = f k ∨ f (k + 1) = f k + 1) :
    List.range (m + 1) ⊆ (List.range (n + 1)).map f := by
  have h_ivt_aux : ∀ k ≤ n, ∀ x, 0 ≤ x → x ≤ f k → x ∈ List.map f (List.range (k + 1)) := by
    intro k hk x hx_nonneg hx_le_fk
    induction' k with k ih generalizing x
    · aesop
    · cases hstep k (Nat.lt_of_succ_le hk) <;> simp_all [List.range_succ]
      · exact ih (Nat.le_of_succ_le hk) x hx_le_fk |> Or.imp (fun ⟨a, ha₁, ha₂⟩ ↦ ⟨a, ha₁, ha₂⟩) id
      · exact if hx : x ≤ f k then ih (Nat.le_of_succ_le hk) x hx |> Or.imp id (by tauto)
          else Or.inr <| Or.inr <| by omega
  intro x hx
  simp at hx
  exact h_ivt_aux n le_rfl x (Nat.zero_le x) (by omega)

/-- The y-coordinate of the second vertex of the upper path is `1`. -/
lemma upper_vertex_one_y (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (P.upper.vertices[1]!).2 = 1 := by
  -- Since the upper path starts with a North step, the first list element is
      -- (0,0). So the second element, which is head of (tail of (vertices)),
      -- should be (0,1), making the y-coordinate 1.
  have h_upper_start :
    P.upper.vertices[0]!.1 = 0 ∧ P.upper.vertices[0]!.2 = 0 ∧ (P.upper.steps[0]! = true) := by
    have h_upper_start : P.upper.vertices[0]! = (0, 0) := by
      -- By definition of `vertices`, the first element is `(0, 0)`.
      have h_vertices_start :
        ∀ (l : List Bool), (PolyominoPath.vertices.aux 0 0 l)[0]? = some (0, 0) := by
        intro l
        induction l <;> aesop
      convert h_vertices_start P.upper.steps using 1
      cases h : PolyominoPath.vertices P.upper
      aesop
      unfold PolyominoPath.vertices at h
      aesop
    have h_upper_start : P.upper.steps.head? = some true := by exact upper_starts_with_north P hn
    cases h : P.upper.steps <;> aesop
  have := vertex_y_step_eq P.upper 0 (by omega)
  aesop

/-- The upper path of a `Polyomino` ends with an East step. -/
lemma upper_ends_with_east_aux (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.upper.steps.getLast! = false :=
  upper_ends_with_east P hn

/-- The y-coordinate of the penultimate vertex of the upper path is `n`.
-/
lemma upper_penultimate_vertex_y (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (P.upper.vertices[m + n - 1]!).2 = n := by
  have h_last_y : (P.upper.vertices[m + n]!).2 = n := by
    have h_upper_last : (P.upper.vertices[m + n]!) = (m, n) := by
      have h_upper_last_step : P.upper.vertices.getLast! = (m, n) := by
        -- The vertices are constructed by adding steps, and the last step is an east, so the last vertex is (m, n).
        have h_vertices_last : P.upper.vertices.getLast? = some (m, n) := by
          -- By definition of `PolyominoPath.vertices.aux`, the last element of the list is `(m, n)`.
          have h_last :
            ∀ (steps : List Bool) (x y : ℕ),
              (List.getLast? (PolyominoPath.vertices.aux x y steps)) =
                some (x + (steps.count false), y + (steps.count true)) := by
            intros steps x y
            induction' steps with b steps ih generalizing x y <;>
              simp +decide [*, PolyominoPath.vertices.aux]
            cases b <;> simp +decide [*]
            · grind +splitImp
            · grind +qlia
          generalize_proofs at *
          convert h_last P.upper.steps 0 0 using 1
          simp +decide [P.upper.count_north, P.upper.count_east]
        generalize_proofs at *
        grind +revert
      rw [← h_upper_last_step, List.getLast!_eq_getElem!]
      rw [vertices_length]
      rfl
    exact h_upper_last.symm ▸ rfl
  have h_last_step : P.upper.steps.getLast! = false := by exact upper_ends_with_east_aux P hn
  have h_last_step :
    ∀ k < m + n,
      (P.upper.vertices[k + 1]!).2 =
        (P.upper.vertices[k]!).2 + if P.upper.steps[k]! then 1 else 0 :=
    by exact fun k a ↦ vertex_y_step_eq P.upper k a
  have h_last_step : P.upper.steps.length = m + n := by
    have h_last_step :
      P.upper.steps.length = P.upper.steps.count true + P.upper.steps.count false := by
      exact Eq.symm (List.count_true_add_count_false P.upper.steps)
    linarith [P.upper.count_north, P.upper.count_east]
  grind

lemma list_surjective_of_step_one (l : List ℕ) (n : ℕ) (h_len : l.length > 0)
    (h_start : l.head! = 1) (h_end : l.getLast! = n)
    (h_step : ∀ i < l.length - 1, l[i + 1]! = l[i]! ∨ l[i + 1]! = l[i]! + 1) :
    ∀ y ∈ List.range (n + 1), y > 0 → y ∈ l := by
  intros y hy hy_pos
  have h_f : ∃ i < l.length, y = l[i]! := by
    have hf : ∃ i < l.length, (l[i]! - 1) = y - 1 := by
      have hf_cover : List.range (n) ⊆ List.map (fun i ↦ l[i]! - 1) (List.range l.length) := by
        have hf_cover :
          List.range (l.getLast! - 1 + 1) ⊆ List.map (fun i ↦ l[i]! - 1) (List.range l.length) := by
          convert range_subset_of_step_one_surjective (fun i ↦ l[i]! - 1) (l.length - 1) _ _ _ using 1
          · rw [Nat.sub_add_cancel h_len]
          · cases l <;> aesop
          · simp only [List.getElem!_eq_getElem?_getD, Nat.default_eq_zero,
              List.getLast!_eq_getLast?_getD]
            grind
          · refine fun i hi ↦ ?_
            rcases h_step i hi with (h_eq | h_eq)
            · grind
            · dsimp
              refine Or.inr ?_
              rw [h_eq]
              by_cases h : l[i]! = 0
              · exfalso
                have (j : ℕ) (hj : j ≤ i) : l[0]! ≤ l[j]! := by
                  induction j with
                  | zero => exact h.symm ▸ le_rfl
                  | succ j ih =>
                    refine (ih (by omega)).trans ?_
                    rcases h_step j (by omega) with (h_eq' | h_eq') <;> omega
                have : l[0]! ≤ l[i]! := this i (by omega)
                have : l[0]! = 0 := by omega
                have : l.head! = 0 := by
                  rw [← this]
                  induction l <;> simp
                omega
              omega
        grind
      have : y - 1 ∈ List.range n := by grind
      have := hf_cover this
      subst h_end
      simp_all only [gt_iff_lt, List.getElem!_eq_getElem?_getD, Nat.default_eq_zero, List.mem_map,
        List.mem_range, List.getLast!_eq_getLast?_getD]
    obtain ⟨i, hi, hi'⟩ := hf
    rcases y with (_ | _ | y)
    · simp at hy_pos
    · rcases l <;> simp_all +arith
      exact ⟨0, by norm_num⟩
    · simp only [List.getElem!_eq_getElem?_getD, Nat.default_eq_zero]
      exact ⟨i, hi, by
          rw [List.getElem?_eq_getElem hi]
          aesop⟩
  grind

/-- The y-coordinates of the step endpoints of the upper path cover the range `1` to `n`. -/
lemma stepEndpoints_y_surjective (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    ∀ y ∈ List.range (n + 1), y > 0 → y ∈ (P.upper.stepEndpoints).map Prod.snd := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  set l : List ℕ := (P.upper.stepEndpoints).map Prod.snd
  have h_len : l.length > 0 := by
    simp +zetaDelta at *
    simp [PolyominoPath.stepEndpoints]
    exact ⟨Nat.sub_pos_of_lt (by omega), by
        rw [show P.upper.vertices.length = m + n + 1 from vertices_length P.upper]
        omega⟩
  have h_start : l.head! = 1 := by
    have h_start : (P.upper.vertices[1]!).2 = 1 := by exact upper_vertex_one_y P hn
    have h_start : (P.upper.stepEndpoints[0]!).snd = 1 := by
      have h_start : (P.upper.stepEndpoints[0]!) = (P.upper.vertices[1]!) := by
        have h_step : P.upper.stepEndpoints = P.upper.vertices.tail.take (N m n) := rfl
        grind
      aesop
    cases h : P.upper.stepEndpoints <;> aesop
  have h_end : l.getLast! = n := by
    have h_end : (P.upper.vertices[m + n - 1]!).2 = n := upper_penultimate_vertex_y P hn
    have h_last : (P.upper.stepEndpoints)[(N m n) - 1]? = (P.upper.vertices[m + n - 1]?) := by
      convert stepEndpoints_getElem P.upper _ using 1
      rotate_left
      exact N m n - 1
      rcases m with (_ | m) <;> rcases n with (_ | n) <;> simp_all +arith [N]
    have h_last : l.length = N m n := by
      simp +zetaDelta at *
      unfold N
      simp +arith [PolyominoPath.stepEndpoints]
      rw [show P.upper.vertices.length = m + n + 1 from vertices_length P.upper]
      simp +arith [N]
    grind
  have h_step : ∀ i < l.length - 1, l[i + 1]! = l[i]! ∨ l[i + 1]! = l[i]! + 1 := by
    intro i hi
    have h_step :
      (P.upper.vertices[i + 2]!).2 = (P.upper.vertices[i + 1]!).2 ∨
        (P.upper.vertices[i + 2]!).2 = (P.upper.vertices[i + 1]!).2 + 1 := by
      convert PolyominoPath.y_coords_step P.upper (k := i + 1) _ using 1
      unfold l at *
      simp_all +arith
      unfold PolyominoPath.stepEndpoints at *
      simp_all only [List.length_take, List.length_tail, le_inf_iff, List.map_take, List.map_tail]
      unfold N at *
      omega
    have h_step : l[i]! = (P.upper.vertices[i + 1]!).2 ∧ l[i + 1]! = (P.upper.vertices[i + 2]!).2 := by
      have h_step : ∀ i < l.length, l[i]! = (P.upper.vertices[i + 1]!).2 := by
        intros i hi
        have h_step : l = List.map Prod.snd (List.take (N m n) (P.upper.vertices.tail)) := rfl
        simp_all only [List.getElem!_eq_getElem?_getD, getElem!_pos]
        grind
      exact
        ⟨h_step i (Nat.lt_of_lt_of_le hi (Nat.pred_le _)), h_step (i + 1) (Nat.lt_pred_iff.mp hi)⟩
    grind
  exact list_surjective_of_step_one l n h_len h_start h_end h_step

/-- The black cell rows cover the range `0` to `n - 1`. -/
lemma black_cell_rows_surjective (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    ∀ r ∈ List.range n, r ∈ (black_cell_locations P.upper).map Prod.snd := by
  intro r hr
  obtain ⟨y, hy_range, hy_eq⟩ : ∃ y ∈ List.range (n + 1), y > 0 ∧ y = r + 1 :=
    ⟨r + 1, List.mem_range.mpr (by grind), Nat.succ_pos _, rfl⟩
  obtain ⟨u, v, hv_eq⟩ : ∃ u v, (u, v) ∈ P.upper.stepEndpoints ∧ v = y := by
    have := stepEndpoints_y_surjective P hn y hy_range hy_eq.1
    aesop
  unfold black_cell_locations
  aesop

/-- `Phi_blocks` is the image of `Phi_blocks_list`. -/
def Phi_blocks_list (P : Polyomino m n) : List (List ℕ) :=
  let black_locs := black_cell_locations P.upper
  let black_labels := compute_black_labels (green_cells P.lower) black_locs
  let rows := black_locs.map Prod.snd
  let zipped := List.zip black_labels rows
  (List.range n).map fun r ↦ (zipped.filter fun (_, row) ↦ row == r).map Prod.fst

lemma Phi_blocks_eq_image (P : Polyomino m n) :
    Phi_blocks P = (Phi_blocks_list P).toFinset.image List.toFinset := by
  unfold Phi_blocks Phi_blocks_list
  aesop

/-- The computed black labels form a permutation of `1..N`. -/
lemma compute_black_labels_perm (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).Perm
      (List.range (N m n + 1)).tail := by
  convert compute_black_labels_is_perm _ _ _ _
  · unfold green_cells
    simp +arith [List.length_map]
    unfold N
    simp +arith [PolyominoPath.stepEndpoints]
    rw [show P.lower.vertices.length = m + n + 1 from ?_]
    · unfold N
      omega
    · exact vertices_length P.lower
  · exact hall_condition_of_polyomino P
  · unfold black_cell_locations green_cells
    simp [PolyominoPath.stepEndpoints]
    rw [vertices_length, vertices_length]

/-- For every row index `r`, there is at least one black cell in that row. -/
lemma Phi_blocks_row_nonempty (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ) (hr : r < n) :
    let black_locs := black_cell_locations P.upper
    let black_labels := compute_black_labels (green_cells P.lower) black_locs
    let rows := black_locs.map Prod.snd
    let zipped := List.zip black_labels rows
    (zipped.filter fun (_, row) ↦ row == r).length > 0 := by
  -- By `black_cell_rows_surjective`, there exists an index `i` such that `rows[i] = r`.
  obtain ⟨i, hi⟩ :
    ∃ i < (black_cell_locations P.upper).length, (black_cell_locations P.upper)[i]!.2 = r := by
    have h_exists_i : r ∈ (black_cell_locations P.upper).map Prod.snd := by
      have := black_cell_rows_surjective P hn r (by simp [hr])
      aesop
    obtain ⟨i, hi⟩ := List.mem_map.mp h_exists_i
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi.1
    use j
    aesop
      -- Since `compute_black_labels` returns a list of the same length as
          -- `black_locs`, `zipped` has the same length as `rows`.
  have h_zip_length :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).length =
      (black_cell_locations P.upper).length := by
    apply compute_black_labels_length_eq_of_hall
    exact hall_condition_of_polyomino P
  refine' List.length_pos_iff.mpr _
  refine' List.ne_nil_of_mem (List.mem_filter.mpr _)
  exact (((compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[i]!), r)
  simp_all
  rw [List.mem_iff_get]
  use ⟨i, by aesop⟩
  aesop

/-- The y-coordinates of the step endpoints of the upper path are between `1` and `n`. -/
lemma stepEndpoints_y_bounded (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    ∀ y ∈ (P.upper.stepEndpoints).map Prod.snd, 1 ≤ y ∧ y ≤ n := by
  intro y hy
  obtain ⟨k, hk⟩ : ∃ k < N m n, y = (P.upper.stepEndpoints)[k]!.2 := by
    obtain ⟨k, hk⟩ := List.mem_map.mp hy
    have h_exists_i : ∃ i, i < P.upper.stepEndpoints.length ∧ P.upper.stepEndpoints[i]! = k := by
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hk.1
      use i
      aesop
    unfold PolyominoPath.stepEndpoints at *
    simp_all only [gt_iff_lt, List.map_take, List.map_tail, List.length_take, List.length_tail,
      lt_inf_iff, List.getElem!_eq_getElem?_getD]
    obtain ⟨left, right⟩ := hk
    obtain ⟨w, ⟨⟨h, _⟩, _⟩⟩ := h_exists_i
    refine ⟨w, h, ?_⟩
    simp_all only [List.length_take, List.length_tail, lt_inf_iff, and_self, getElem?_pos,
      List.getElem_take, List.getElem_tail, Option.getD_some]
      -- By definition of `vertices`, we know that the y-coordinate of the
          -- (k+1)-th vertex is between 1 and n.
  have h_vertex_bounds : 1 ≤ (P.upper.vertices[k + 1]!).2 ∧ (P.upper.vertices[k + 1]!).2 ≤ n := by
    have h_vertex_bounds : (P.upper.vertices[1]!).2 = 1 ∧ (P.upper.vertices[m + n - 1]!).2 = n :=
      ⟨upper_vertex_one_y P hn, upper_penultimate_vertex_y P hn⟩
    have h_vertex_bounds :
      ∀ i j : ℕ, i ≤ j → j < m + n + 1 → (P.upper.vertices[i]!).2 ≤ (P.upper.vertices[j]!).2 := by
      intro i j hij hj
      have h_sorted : List.Pairwise (· ≤ ·) (P.upper.vertices.map Prod.snd) := P.upper.y_coords_mono
      have := List.pairwise_iff_get.mp h_sorted
      by_cases hi : i < List.length P.upper.vertices <;>
        by_cases hj : j < List.length P.upper.vertices
      · simp_all only [List.get_eq_getElem, List.getElem_map, getElem!_pos]
        cases lt_or_eq_of_le hij
        · exact this ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ ‹_›
        · simp_all only [le_refl]
      · have : P.upper.vertices.length = m + n + 1 := vertices_length P.upper
        exact absurd hj (by omega)
      · omega
      · simp_all only [not_lt, getElem!_neg, le_refl]
    have hmn : 1 ≤ m + n := by omega
    have hkmn : k < m + n - 1 := hk.1
    have := h_vertex_bounds 1 _ (Nat.le_add_left 1 k) (by omega)
    refine ⟨by omega, ?_⟩
    have := h_vertex_bounds (k + 1) (m + n - 1) (by omega) (Nat.lt_succ_of_le (Nat.sub_le _ _))
    omega
  rw [show P.upper.stepEndpoints[k]! = P.upper.vertices[k + 1]! from ?_] at hk
  · omega
  rw [PolyominoPath.stepEndpoints]
  cases h : P.upper.vertices
  · simp
  · simp_all only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.tail_cons,
      List.getElem?_take_of_lt]

/-- The row indices of black cells are strictly less than `n`. -/
lemma black_cell_rows_bounded (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    ∀ r ∈ (black_cell_locations P.upper).map Prod.snd, r < n := by
  unfold black_cell_locations at *
  simp +zetaDelta at *
  intros r x x_1 h_mem h_eq
  have h_bound : x_1 ≤ n := by
    have h_bound : x_1 ∈ (P.upper.stepEndpoints).map Prod.snd := by
      exact List.mem_map.mpr ⟨_, h_mem, rfl⟩
    exact stepEndpoints_y_bounded P hn x_1 h_bound |>.2
  cases x_1 <;> aesop

lemma Phi_blocks_union (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (Phi_blocks P).sup id = Finset.Icc 1 (N m n) := by
  -- By definition of `Phi`, we know that the union of the blocks in
      -- `Phi_blocks P` is `black_labels`.
  have h_union_blocks :
    (Phi_blocks P).sup id =
      (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).toFinset := by
    unfold Phi_blocks
    refine' le_antisymm _ _
    · simp_all [Finset.subset_iff]
      intro a ha x hx
      rw [List.mem_iff_get] at hx
      aesop
    · intro x hx
      simp +zetaDelta at *
      have h_zip :
        ∀ x ∈ compute_black_labels (green_cells P.lower) (black_cell_locations P.upper),
          ∃ a < n,
            (x, a) ∈
              List.zip (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))
                (List.map Prod.snd (black_cell_locations P.upper)) := by
        intro x hx
        obtain ⟨i, hi⟩ :
          ∃ i < (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).length,
            x = (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[i]! := by
          obtain ⟨i, hi⟩ := List.mem_iff_get.1 hx
          use i
          aesop
        have h_zip : i < (black_cell_locations P.upper).length := by
          have h_zip :
            (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).length =
              (black_cell_locations P.upper).length := by
            apply compute_black_labels_length_eq_of_hall
            exact hall_condition_of_polyomino P
          omega
        have h_zip :
          (x, (black_cell_locations P.upper)[i]!.2) ∈
            List.zip (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))
              (List.map Prod.snd (black_cell_locations P.upper)) := by
          rw [List.mem_iff_get]
          use ⟨i, by
              convert hi.1 using 1
              rw [List.length_zip, min_eq_left]
              rw [compute_black_labels_length_eq_of_hall]
              · norm_num
              · exact hall_condition_of_polyomino P⟩
          aesop
        exact ⟨_, by
            simpa [List.getElem?_eq_getElem ‹_›] using
              black_cell_rows_bounded P hn _ <| List.mem_map.mpr ⟨_, List.getElem_mem ‹_›, rfl⟩,
            h_zip⟩
      exact h_zip x hx
  have h_black_labels_perm :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).Perm
      (List.range (N m n + 1)).tail :=
    by exact compute_black_labels_perm P hn
  have h_black_labels_perm :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).toFinset =
      (List.range (N m n + 1)).tail.toFinset := by
    exact List.toFinset_eq_of_perm
        (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))
        (List.range (N m n + 1)).tail h_black_labels_perm
  simp_all [Finset.ext_iff, List.range_succ_eq_map]
  exact fun a ↦
    ⟨fun ⟨b, hb₁, hb₂⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hb₁, hb₂⟩ ↦ ⟨a - 1, by omega, by omega⟩⟩

lemma Phi_blocks_bot_notMem (P : Polyomino m n) [NeZero m] (hn : n > 0) : ∅ ∉ Phi_blocks P := by
  -- By definition of `Phi_blocks`, if `∅` were in `Phi_blocks P`, there
      -- would exist a row `r` such that the corresponding block is empty.
  by_contra h_empty
  obtain ⟨r, hr⟩ : ∃ r ∈ List.range n, (Phi_blocks_list P)[r]! = [] := by
    unfold Phi_blocks at h_empty
    unfold Phi_blocks_list at *
    aesop
      -- By definition of `Phi_blocks_list`, the block corresponding to row `r` is non-empty.
  have h_block_nonempty : (Phi_blocks_list P)[r]!.length > 0 := by
    convert Phi_blocks_row_nonempty P hn r (List.mem_range.mp hr.1) using 1
    unfold Phi_blocks_list
    aesop
  aesop

/-- The blocks in `Phi_blocks_list` are pairwise disjoint. -/
lemma Phi_blocks_list_pairwise_disjoint (P : Polyomino m n) :
    ∀ i < n,
      ∀ j < n,
        i ≠ j → Disjoint ((Phi_blocks_list P)[i]!.toFinset) ((Phi_blocks_list P)[j]!.toFinset) := by
  intros i hi j hj hij
  unfold Phi_blocks_list
  simp
  intro x hx₁ hx₂
  simp_all [List.mem_filter, List.mem_map]
  have h_perm :
    List.Nodup (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)) := by
    exact compute_black_labels_nodup (green_cells P.lower) (black_cell_locations P.upper)
  rw [List.mem_iff_get] at hx₁ hx₂
  obtain ⟨k₁, hk₁⟩ := hx₁
  obtain ⟨k₂, hk₂⟩ := hx₂
  simp_all
  have := List.nodup_iff_injective_get.mp h_perm
  have := @this ⟨k₁, by grind⟩ ⟨k₂, by exact k₂.2.trans_le (by simp)⟩
  aesop

/-- The number of blocks in `Phi(P)` is `n`. -/
lemma Phi_blocks_card (P : Polyomino m n) [NeZero m] (hn : n > 0) : (Phi_blocks P).card = n := by
  -- Applying the definition of `Phi_blocks`, we know that it's the image of
      -- `Phi_blocks_list` under `toFinset`.
  have h_image : (Phi_blocks P).card = (Phi_blocks_list P).length := by
    have h_image :
      (Phi_blocks P).card =
        (Finset.image (fun i ↦ (Phi_blocks_list P)[i]!.toFinset) (Finset.range n)).card := by
      rw [Phi_blocks_eq_image]
      refine' congr_arg Finset.card _
      ext
      simp [Phi_blocks_list]
      constructor <;> rintro ⟨a, ha, rfl⟩ <;> use a <;> aesop
    rw [h_image, Finset.card_image_of_injOn]
    · unfold Phi_blocks_list
      aesop
    · intro i hi j hj hij
      have h_disjoint :
        ∀ i < n,
          ∀ j < n,
            i ≠ j →
              Disjoint ((Phi_blocks_list P)[i]!.toFinset) ((Phi_blocks_list P)[j]!.toFinset) :=
        fun i a j a_1 a_2 ↦ Phi_blocks_list_pairwise_disjoint P i a j a_1 a_2
      contrapose! h_disjoint
      use i, Finset.mem_range.mp hi, j, Finset.mem_range.mp hj, h_disjoint
      have h_nonempty : ∀ r < n, (Phi_blocks_list P)[r]!.toFinset.Nonempty := by
        intro r hr
        have h_nonempty : (Phi_blocks_list P)[r]!.length > 0 := by
          have h_nonempty : (Phi_blocks_list P)[r]!.length > 0 := by
            have := Phi_blocks_row_nonempty P hn r hr
            unfold Phi_blocks_list
            aesop
          exact h_nonempty
        exact Exists.elim (List.length_pos_iff_exists_mem.mp h_nonempty) fun x hx ↦
            ⟨x, List.mem_toFinset.mpr hx⟩
      exact Finset.not_disjoint_iff_nonempty_inter.mpr (by
            obtain ⟨x, hx⟩ := h_nonempty i (Finset.mem_range.mp hi)
            exact ⟨x, by aesop⟩)
  unfold Phi_blocks_list at *
  aesop

/-- The `Finpartition` associated with `Phi(P)`. -/
def Phi_FP (P : Polyomino m n) [NeZero m] (hn : n > 0) : Finpartition (Finset.Icc 1 (N m n)) :=
  { parts := Phi_blocks P
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      exact Phi_blocks_pairwise_disjoint P
    sup_parts := by exact Phi_blocks_union P hn
    bot_notMem := by exact Phi_blocks_bot_notMem P hn }

/-- The row indices of black cells are sorted. -/
lemma rows_sorted (P : Polyomino m n) :
    List.Pairwise (· ≤ ·) ((black_cell_locations P.upper).map Prod.snd) := by
  have h_y_coords_sorted : List.Pairwise (· ≤ ·) (P.upper.stepEndpoints.map Prod.snd) := by
    have h_y_coords_mono : List.Pairwise (· ≤ ·) (P.upper.vertices.map Prod.snd) := by
      exact P.upper.y_coords_mono
    have h_stepEndpoints_sorted :
      List.Pairwise (· ≤ ·) (List.map Prod.snd (P.upper.vertices.tail)) := by
      exact h_y_coords_mono.sublist (List.tail_sublist _) |> List.Pairwise.sublist (by aesop)
    exact h_stepEndpoints_sorted.sublist (List.take_sublist _ _ |> List.Sublist.map _)
  have h_row_indices_sorted :
    List.Pairwise (· ≤ ·) ((P.upper.stepEndpoints.map Prod.snd).map (fun y ↦ y - 1)) := by
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun _ _ h ↦ Nat.sub_le_sub_right h 1) h_y_coords_sorted
  unfold black_cell_locations
  aesop

def Psi_upper_x_list (blocks : List (Finset ℕ)) (k : ℕ) : ℕ :=
  (blocks.take k).foldl (fun acc B ↦ acc + B.card) 0 - k

def blocks_to_steps_main (blocks : List (Finset ℕ)) : List Bool :=
  (blocks.map (fun B ↦ true :: List.replicate (B.card - 1) false)).flatten

lemma foldl_add_card_eq_sum_card (blocks : List (Finset ℕ)) :
    List.foldl (fun acc B ↦ acc + B.card) 0 blocks = (blocks.map Finset.card).sum := by
  induction blocks using List.reverseRecOn <;> aesop

/-- `Psi_upper_x_list` equals the sum of the cardinalities of the first `k`
  blocks minus `k`. -/
lemma Psi_upper_x_list_eq_sum (blocks : List (Finset ℕ)) (k : ℕ) :
    Psi_upper_x_list blocks k = ((blocks.take k).map Finset.card).sum - k := by
  -- Apply the lemma that states the foldl of adding cardinals is equal to
      -- the sum of the cardinalities.
  apply congr_arg₂ _ (foldl_add_card_eq_sum_card (blocks.take k)) rfl

def compute_black_labels_aux (green_cells : List (ℕ × ℕ)) (locs : List (ℕ × ℕ)) (used : List ℕ)
    (acc : List ℕ) : List ℕ :=
  match locs with
  | [] => acc.reverse
  | (_, h) :: rest =>
    let eligible := eligible_set green_cells h
    let available := eligible.filter (fun x ↦ ¬used.contains x)
    let choice := available.maximum
    match choice with
    | some b => compute_black_labels_aux green_cells rest (b :: used) (b :: acc)
    | none => acc.reverse

lemma compute_black_labels_eq_aux (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) :
    compute_black_labels green black_locs = compute_black_labels_aux green black_locs [] [] := by
  unfold compute_black_labels compute_black_labels_aux
  rcases black_locs with (_ | ⟨a, _ | black_locs⟩) <;> simp [*]
  · rfl
  · unfold compute_black_labels.loop
    aesop
  · rcases h : (eligible_set green a.2).maximum with (_ | b) <;> simp
    · unfold compute_black_labels.loop
      simp_all [List.maximum]
    · -- By definition of `compute_black_labels.loop`, we can split the list
              -- into `a` and `black_locs :: tail✝`.
      have h_loop_split :
        compute_black_labels.loop green (a :: black_locs :: ‹_›) [] [] =
          compute_black_labels.loop green (black_locs :: ‹_›) [b] [b] := by
        rw [compute_black_labels.loop]
        simp +zetaDelta at *
        rw [h]
      convert h_loop_split using 1
        -- By definition of `compute_black_labels.loop`, we can split the list
                -- into `black_locs` and `tail✝`.
      have h_loop_split :
        ∀ (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) (labels : List ℕ) (seen : List ℕ),
          compute_black_labels.loop green black_locs labels seen =
            compute_black_labels_aux green black_locs labels seen := by
        intros green black_locs labels seen
        induction' black_locs with black_locs ih generalizing green labels seen
        aesop
        unfold compute_black_labels.loop compute_black_labels_aux
        aesop
      rw [h_loop_split]

/-- `compute_black_labels_aux` with an accumulator is equivalent to appending the result of
`compute_black_labels_aux` with an empty accumulator to the reversed accumulator. -/
lemma compute_black_labels_aux_eq_reverse_append (green : List (ℕ × ℕ)) (locs : List (ℕ × ℕ))
    (used : List ℕ) (acc : List ℕ) :
    compute_black_labels_aux green locs used acc =
      acc.reverse ++ compute_black_labels_aux green locs used [] := by
  -- By induction on the list `locs`, we can show that adding the current
      -- block's label to the accumulator and then reversing is the same as
      -- adding it directly to the accumulator without reversing.
  induction' locs with loc locs ih generalizing acc used
  · simp [compute_black_labels_aux]
  · -- By definition of `compute_black_labels_aux`, we can split the list into the head and the tail.
    unfold compute_black_labels_aux
    grind

lemma compute_black_labels_aux_get (green : List (ℕ × ℕ)) (locs : List (ℕ × ℕ)) (used : List ℕ)
    (i : ℕ) (hi : i < (compute_black_labels_aux green locs used []).length)
    (hi_locs : i < locs.length) :
    (compute_black_labels_aux green locs used [])[i]! =
      ((eligible_set green (locs[i]!).2).filter
            (fun x ↦
              ¬(used ++ (compute_black_labels_aux green locs used []).take i).contains
                  x)).maximum.getD
        0 := by
  -- We proceed by induction on `locs`.
  induction' locs with loc locs ih generalizing used i
  · contradiction
  · rcases i with (_ | i) <;> simp +arith at hi hi_locs ⊢
    · rw [compute_black_labels_aux]
      cases h :
          List.maximum (List.filter (fun x ↦ !decide (x ∈ used)) (eligible_set green loc.2)) <;>
        simp_all
      · rw [List.filter_eq_nil_iff.mpr] <;> aesop
      · rw [compute_black_labels_aux_eq_reverse_append]
        cases h' : compute_black_labels_aux green locs (‹_› :: used) [] <;> aesop
    · -- Let's unfold the definition of `compute_black_labels_aux` for the first element.
      have h_def :
        compute_black_labels_aux green (loc :: locs) used [] =
          match (eligible_set green loc.2).filter (fun x ↦ ¬used.contains x) |> List.maximum with
          | some x => compute_black_labels_aux green locs (x :: used) [x]
          | none => [] :=
        by exact rfl
      rcases h :
          (List.filter (fun x ↦ decide ¬used.contains x = true)
              (eligible_set green loc.2)).maximum with
          (_ | x) <;>
        simp_all
      convert ih (x :: used) i _ _ using 1
      all_goals try omega
      rw [compute_black_labels_aux_eq_reverse_append]
      grind
      · rw [show
            List.take (i + 1) (compute_black_labels_aux green locs (x :: used) [x]) =
              x :: List.take i (compute_black_labels_aux green locs (x :: used) [])
            from ?_]
        · grind
        · rw [compute_black_labels_aux_eq_reverse_append]
          simp +arith [List.take_succ_cons]
      · rw [compute_black_labels_aux_eq_reverse_append] at hi
        aesop

/-- The `i`-th label computed by `compute_black_labels` is the maximum of the eligible labels for
the `i`-th black cell, excluding the labels already chosen for the first `i` black cells. -/
lemma compute_black_labels_property (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) (i : ℕ)
    (hi : i < (compute_black_labels green black_locs).length) (hi_locs : i < black_locs.length) :
    (compute_black_labels green black_locs)[i]! =
      ((eligible_set green (black_locs[i]!).2).filter
            (fun x ↦ ¬((compute_black_labels green black_locs).take i).contains x)).maximum.getD
        0 := by
  -- By definition of `compute_black_labels`, we can rewrite the goal using
        -- `compute_black_labels_aux`.
  have h_aux :
    compute_black_labels green black_locs = compute_black_labels_aux green black_locs [] [] := by
    exact compute_black_labels_eq_aux green black_locs
  convert compute_black_labels_aux_get green black_locs [] i _ _ using 1 <;>
    aesop  (simp_config := { singlePass := true })

/-- The `k`-th label computed by `compute_black_labels` is in the eligible set of the
`k`-th black cell. -/
lemma compute_black_labels_mem_eligible (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) (k : ℕ)
    (hk : k < (compute_black_labels green black_locs).length) (hk_locs : k < black_locs.length) :
    (compute_black_labels green black_locs)[k]! ∈ eligible_set green (black_locs[k]!).2 := by
  have h_max_in_eligible :
    (compute_black_labels green black_locs)[k]! ∈
      ((eligible_set green (black_locs[k]!).2).filter
        (fun x ↦ ¬((compute_black_labels green black_locs).take k).contains x)) := by
    have h_max :
      (compute_black_labels green black_locs)[k]! =
        ((eligible_set green (black_locs[k]!).2).filter
              (fun x ↦ ¬((compute_black_labels green black_locs).take k).contains x)).maximum.getD
          0 :=
      by exact compute_black_labels_property green black_locs k hk hk_locs
    have h_nonempty :
      ((eligible_set green (black_locs[k]!).2).filter
          (fun x ↦ ¬((compute_black_labels green black_locs).take k).contains x)) ≠
        [] := by
      intro h_empty_filter
      have h_max_zero : (compute_black_labels green black_locs)[k]! = 0 := by
        rw [h_max, h_empty_filter]
        rfl
      have h_max_zero : ∀ x ∈ compute_black_labels green black_locs, x ≠ 0 := by
        exact fun x hx ↦ by
          have := compute_black_labels_subset green black_locs
          have := this x hx
          aesop
      grind
    convert List.maximum_mem ?_
    all_goals try infer_instance
    cases h :
        List.maximum
          (List.filter
            (fun x ↦
              decide ¬(List.take k (compute_black_labels green black_locs)).contains x = true)
            (eligible_set green black_locs[k]!.2)) <;>
      aesop
  rw [List.mem_filter] at h_max_in_eligible
  aesop

/-- Any candidate label `x` (eligible and not yet chosen) at step `i` is less than or equal to the
label `L[i]` chosen at step `i`. -/
lemma compute_black_labels_candidate_le_choice (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ))
    (i : ℕ) (x : ℕ) (hi : i < (compute_black_labels green black_locs).length)
    (hi_locs : i < black_locs.length) (h_eligible : x ∈ eligible_set green (black_locs[i]!).2)
    (h_available : ¬((compute_black_labels green black_locs).take i).contains x) :
    x ≤ (compute_black_labels green black_locs)[i]! := by
  -- By definition of `compute_black_labels`, the i-th label is the maximum
      -- of the eligible labels at step i.
  have h_max :
    (compute_black_labels green black_locs)[i]! =
      ((eligible_set green (black_locs[i]!).2).filter
            (fun x ↦ ¬((compute_black_labels green black_locs).take i).contains x)).maximum.getD
        0 :=
    by convert compute_black_labels_property green black_locs i hi hi_locs using 1
  have h_max_ge : ∀ {l : List ℕ}, x ∈ l → x ≤ l.maximum.getD 0 := by
    intros l hl
    induction' l with hd tl ih <;> simp_all [List.maximum_cons]
    cases hl <;> simp_all [Option.getD]
    · cases h : List.maximum tl <;> aesop
    · cases h : tl.maximum <;> aesop
  grind

/-- If a list has no duplicates, an element at index `j` is not in the first `i`
elements if `i ≤ j`. -/
lemma not_mem_take_of_nodup_of_lt {α : Type*} [DecidableEq α] [Inhabited α] (l : List α) (i j : ℕ)
    (h_nodup : l.Nodup) (hij : i ≤ j) (hj : j < l.length) : l[j]! ∉ l.take i := by
  by_contra h_contra
  have h_eq : ∃ k < i, l[j]! = l[k]! := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h_contra
    use k.val
    grind
  obtain ⟨k, hk₁, hk₂⟩ := h_eq
  have h_eq_k : j = k := by
    have h_eq_k : ∀ {i j : ℕ}, i < l.length → j < l.length → l[i]! = l[j]! → i = j := by
      intro i j hi hj h
      have := List.nodup_iff_injective_get.mp h_nodup
      have := @this ⟨i, hi⟩ ⟨j, hj⟩
      aesop
    exact h_eq_k hj (by omega) hk₂ ▸ rfl
  have h_eq_k' : k < j := by omega
  have h_eq_k'' : j = k → k < j → False := by
    exact fun h ↦ by
      subst h
      exact Nat.lt_irrefl _
  exact h_eq_k'' h_eq_k h_eq_k'

/-- If a natural number `x` is in a list `l`, then `x` is less than or equal to the maximum of `l`
(defaulting to 0). -/
lemma le_maximum_of_mem_nat (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.maximum.getD 0 := by
  cases h_max_zero' : l.maximum
  aesop
  exact List.le_maximum_of_mem hx h_max_zero'

/-- If two black cells are in the same row, the one that appears earlier in the list
(smaller index) gets a strictly larger label. -/
lemma compute_black_labels_decreasing_in_row (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ))
    (h_hall : satisfies_hall_condition green black_locs) (i j : ℕ) (hij : i < j)
    (hj : j < black_locs.length) (h_same_row : (black_locs[i]!).2 = (black_locs[j]!).2) :
    let labels := compute_black_labels green black_locs
    labels[i]! > labels[j]! := by
  -- Apply the lemma compute_black_labels_candidate_le_choice with x = labels[j]!.
  have h_candidate_le_choice :
    (compute_black_labels green black_locs)[j]! ≤ (compute_black_labels green black_locs)[i]! := by
    apply compute_black_labels_candidate_le_choice
    · have h_length : (compute_black_labels green black_locs).length = black_locs.length := by
        convert compute_black_labels_length_eq_of_hall green black_locs h_hall
      omega
    · omega
    · convert compute_black_labels_mem_eligible green black_locs j _ _ using 1
      · rw [h_same_row]
      · rw [compute_black_labels_length_eq_of_hall] <;> aesop
      · assumption
    · have h_not_mem :
        (compute_black_labels green black_locs)[j]! ∉
          (compute_black_labels green black_locs).take i := by
        have h_nodup : (compute_black_labels green black_locs).Nodup := by
          exact compute_black_labels_nodup green black_locs
        apply_rules [not_mem_take_of_nodup_of_lt]
        · grind
        · have h_len : (compute_black_labels green black_locs).length = black_locs.length := by
            convert compute_black_labels_length_eq_of_hall green black_locs h_hall
          omega
      grind
  refine' lt_of_le_of_ne h_candidate_le_choice _
  have h_disjoint :
    ∀ (i j : ℕ),
      i < j →
        i < (compute_black_labels green black_locs).length →
          j < (compute_black_labels green black_locs).length →
            (compute_black_labels green black_locs)[i]! ≠
              (compute_black_labels green black_locs)[j]! := by
    intros i j hij hi hj h_eq
    have := List.nodup_iff_injective_get.mp (compute_black_labels_nodup green black_locs)
    have := @this ⟨i, hi⟩ ⟨j, hj⟩
    aesop
  have h_len : (compute_black_labels green black_locs).length = black_locs.length := by
    convert compute_black_labels_length_eq_of_hall green black_locs h_hall
  exact Ne.symm (h_disjoint i j hij (by omega) (by omega))

/-- If a smaller label `x` is chosen before a larger label `y`, then `y` was not eligible when
`x` was chosen. -/
lemma greedy_property (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) (i j : ℕ) (hij : i < j)
    (hi : i < (compute_black_labels green black_locs).length)
    (hj : j < (compute_black_labels green black_locs).length) (hi_locs : i < black_locs.length)
    (h_lt :
      (compute_black_labels green black_locs)[i]! < (compute_black_labels green black_locs)[j]!) :
    let y := (compute_black_labels green black_locs)[j]!
    y - 1 < green.length ∧ (green[y - 1]!).2 > (black_locs[i]!).2 := by
  -- By definition of `compute_black_labels`, we know that `labels[j]!` is a valid label.
  have h_valid_label :
    (compute_black_labels green black_locs)[j]! ∈ List.range (green.length + 1) ∧
      (compute_black_labels green black_locs)[j]! ≠ 0 := by
    have :=
        compute_black_labels_subset green black_locs ((compute_black_labels green black_locs)[j]!)
          ?_ <;>
      aesop
  have h_not_eligible :
    ¬((eligible_set green (black_locs[i]!).2).contains
        ((compute_black_labels green black_locs)[j]!)) := by
    have h_not_eligible :
      (compute_black_labels green black_locs)[i]! =
        ((eligible_set green (black_locs[i]!).2).filter
              (fun x ↦ ¬((compute_black_labels green black_locs).take i).contains x)).maximum.getD
          0 :=
      by exact compute_black_labels_property green black_locs i hi hi_locs
    have h_not_eligible :
      ∀
        x ∈
          (eligible_set green (black_locs[i]!).2).filter
            (fun x ↦ ¬((compute_black_labels green black_locs).take i).contains x),
        x ≤ (compute_black_labels green black_locs)[i]! := by
      intro x hx
      rw [h_not_eligible]
      exact le_trans (le_maximum_of_mem_nat _ _ <| by aesop) (Nat.le_refl _)
    contrapose! h_not_eligible
    use (compute_black_labels green black_locs)[j]!
    simp_all [List.mem_filter]
    intro H
    have := List.mem_iff_get.1 H
    obtain ⟨k, hk⟩ := this
    simp_all
    have := List.nodup_iff_injective_get.mp (compute_black_labels_nodup green black_locs) hk
    simp_all [Fin.ext_iff]
    linarith [Fin.is_lt k, List.length_take_le i (compute_black_labels green black_locs)]
  unfold eligible_set at h_not_eligible
  grind

/-- If the row index of the `i`-th black cell is strictly less than that of the `j`-th black cell,
then `i < j`. -/
lemma indices_ordered_by_rows (P : Polyomino m n) (i j : ℕ)
    (hi : i < (black_cell_locations P.upper).length)
    (hj : j < (black_cell_locations P.upper).length)
    (h_lt : (black_cell_locations P.upper)[i]!.2 < (black_cell_locations P.upper)[j]!.2) : i < j := by
  -- By definition of `black_cell_locations`, the list of row indices is sorted.
  have h_rows_sorted : List.Pairwise (· ≤ ·) (List.map Prod.snd (black_cell_locations P.upper)) :=
    by exact rows_sorted P
  rw [List.pairwise_iff_get] at h_rows_sorted
  simp_all
  exact lt_of_not_ge fun h ↦
      h_lt.not_ge <|
        h_rows_sorted ⟨j, by simpa using hj⟩ ⟨i, by simpa using hi⟩ <|
          lt_of_le_of_ne h <| by aesop_cat

/-- If an index is in the eligible set, the corresponding green cell has height at most `h`. -/
lemma green_y_le_of_eligible (green : List (ℕ × ℕ)) (h : ℕ) (x : ℕ)
    (hx : x ∈ eligible_set green h) : x - 1 < green.length ∧ (green[x - 1]!).2 ≤ h := by
  unfold eligible_set at hx
  aesop

/-- If a list of pairs is sorted by the second component, then the second component of the element
at index `i` is less than or equal to that at index `j` for `i < j`. -/
lemma green_y_le_of_lt (green : List (ℕ × ℕ)) (i j : ℕ)
    (h_sorted : green.Pairwise (fun a b ↦ a.2 ≤ b.2)) (hij : i < j) (hj : j < green.length) :
    (green[i]!).2 ≤ (green[j]!).2 := by
  have := List.pairwise_iff_get.mp h_sorted
  convert this ⟨i, by omega⟩ ⟨j, by omega⟩ hij
  · grind
  · grind

/-- If `a < b` and `a` appears before `b` in the labels list, then the green cell corresponding
to `b` has height strictly greater than the row of `a`. -/
lemma green_gt_of_greedy_choice (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ)) (i_a i_b : ℕ)
    (r1 : ℕ) (a b : ℕ)
    (h_labels_len : (compute_black_labels green black_locs).length = black_locs.length)
    (hi_a : i_a < black_locs.length) (hi_b : i_b < black_locs.length)
    (h_val_a : (compute_black_labels green black_locs)[i_a]! = a)
    (h_val_b : (compute_black_labels green black_locs)[i_b]! = b)
    (h_row_a : (black_locs[i_a]!).2 = r1) (hab : a < b) (h_indices : i_a < i_b) :
    b - 1 < green.length ∧ (green[b - 1]!).2 > r1 := by
  have := greedy_property green black_locs i_a i_b h_indices ?_ ?_ ?_ ?_ <;> aesop

/-- Auxiliary lemma for non-interleaving: derives contradiction from indices and values. -/
lemma Phi_blocks_no_interleaving_aux (green : List (ℕ × ℕ)) (black_locs : List (ℕ × ℕ))
    (i_a i_b i_c : ℕ) (r1 r2 : ℕ) (a b c : ℕ)
    (h_green_sorted : green.Pairwise (fun a b ↦ a.2 ≤ b.2))
    (h_labels_len : (compute_black_labels green black_locs).length = black_locs.length)
    (hi_a : i_a < black_locs.length) (hi_b : i_b < black_locs.length)
    (hi_c : i_c < black_locs.length) (h_val_a : (compute_black_labels green black_locs)[i_a]! = a)
    (h_val_b : (compute_black_labels green black_locs)[i_b]! = b)
    (h_val_c : (compute_black_labels green black_locs)[i_c]! = c)
    (h_row_a : (black_locs[i_a]!).2 = r1) (h_row_c : (black_locs[i_c]!).2 = r1)
    (h_row_b : (black_locs[i_b]!).2 = r2) (h_rows : r1 < r2) (hab : a < b) (hbc : b < c)
    (h_indices : i_a < i_b) : False := by
  -- By `green_gt_of_greedy_choice`, we have `b - 1 < green.length` and `green[b-1].y > r1`.
  obtain ⟨h_b_lt_green, h_b_gt_r1⟩ :=
    green_gt_of_greedy_choice green black_locs i_a i_b r1 a b h_labels_len hi_a hi_b h_val_a h_val_b
      h_row_a hab h_indices
  have h_c_mem_eligible : c ∈ eligible_set green r1 :=
    h_val_c ▸ compute_black_labels_mem_eligible green black_locs i_c (by aesop) (by aesop) |>
      fun x ↦ by
      aesop
        -- By `green_y_le_of_eligible`, `c - 1 < green.length` and `green[c-1].y ≤ r1`.
  obtain ⟨h_c_lt_green, h_c_le_r1⟩ := green_y_le_of_eligible green r1 c h_c_mem_eligible
  have h_b_le_c : green[b - 1]!.2 ≤ green[c - 1]!.2 := by
    apply green_y_le_of_lt green (b - 1) (c - 1) h_green_sorted (by omega) (by assumption)
  omega

/-- If A is a block in Phi_blocks P, then A corresponds to some row r < n. -/
lemma exists_row_of_block (P : Polyomino m n) (A : Finset ℕ) (hA : A ∈ Phi_blocks P) :
    ∃ r < n, A = ((Phi_blocks_list P)[r]!).toFinset := by
  by_contra h_contra
  have hA_in_list : A ∈ (Phi_blocks_list P).toFinset.image List.toFinset := hA
  simp_all [Finset.mem_image]
  obtain ⟨a, ha₁, ha₂⟩ := hA_in_list
  obtain ⟨k, hk⟩ := List.mem_iff_get.1 ha₁
  convert h_contra k (?_) _
  · exact k.2.trans_le (by simp [Phi_blocks_list])
  · aesop

/-- If a is in the block corresponding to row r, then there is an index i such that the i-th label
is a and the i-th black cell is in row r. -/
lemma exists_index_of_mem_row (P : Polyomino m n) (r : ℕ) (hr : r < n) (a : ℕ)
    (ha : a ∈ ((Phi_blocks_list P)[r]!).toFinset) :
    let black_locs := black_cell_locations P.upper
    let labels := compute_black_labels (green_cells P.lower) black_locs
    ∃ i < black_locs.length, labels[i]! = a ∧ (black_locs[i]!).2 = r := by
  unfold Phi_blocks_list at *
  simp_all [List.mem_map, List.mem_filter]
  rw [List.mem_iff_get] at ha
  obtain ⟨i, hi⟩ := ha
  use i.val
  grind

/-- Case 1 of noncrossing: if row A < row B, we cannot have a < b < c with a, c in A and b in B. -/
lemma Phi_blocks_noncrossing_case1 (P : Polyomino m n) (rA rB : ℕ) (hrA : rA < n) (hrB : rB < n)
    (h_lt : rA < rB) (A B : Finset ℕ) (hA : A = ((Phi_blocks_list P)[rA]!).toFinset)
    (hB : B = ((Phi_blocks_list P)[rB]!).toFinset) (a b c : ℕ) (ha : a ∈ A) (hb : b ∈ B)
    (hc : c ∈ A) (hab : a < b) (hbc : b < c) : False := by
  -- Apply `exists_index_of_mem_row` to find `ia`, `ib`, `ic` such that
        -- `labels[ia] = a`, `labels[ib] = b`, `labels[ic] = c` and
        -- `locs[ia].2 = rA`, `locs[ib].2 = rB`, `locs[ic].2 = rA`.
  obtain ⟨ia, ha₁, ha₂⟩ :
    ∃ ia < (black_cell_locations P.upper).length,
      (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[ia]! = a ∧
        (black_cell_locations P.upper)[ia]!.2 = rA := by
    have := exists_index_of_mem_row P rA hrA a
    aesop
  obtain ⟨ib, hb₁, hb₂⟩ :
    ∃ ib < (black_cell_locations P.upper).length,
      (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[ib]! = b ∧
        (black_cell_locations P.upper)[ib]!.2 = rB := by
    convert exists_index_of_mem_row P rB hrB b _
    grind
  obtain ⟨ic, hc₁, hc₂⟩ :
    ∃ ic < (black_cell_locations P.upper).length,
      (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[ic]! = c ∧
        (black_cell_locations P.upper)[ic]!.2 = rA := by
    convert exists_index_of_mem_row P rA hrA c (hA ▸ hc) using 1
      -- Since `rA < rB`, we have `locs[ia].2 < locs[ib].2`.
  have h_locs_lt : (black_cell_locations P.upper)[ia]!.2 < (black_cell_locations P.upper)[ib]!.2 := by
    omega
      -- Apply `indices_ordered_by_rows` to get `ia < ib`.
  have h_ia_lt_ib : ia < ib := by exact indices_ordered_by_rows P ia ib ha₁ hb₁ h_locs_lt
  apply Phi_blocks_no_interleaving_aux
  convert green_heights_sorted P.lower
  rotate_left
  rotate_left
  exact ha₁
  exact hb₁
  exact hc₁
  exact ha₂.1
  exact hb₂.1
  exact hc₂.1
  exact ha₂.2
  exact hc₂.2
  exact rfl
  any_goals rw [green_heights]
  any_goals rw [green_cells]
  any_goals rw [compute_black_labels_length_eq_of_hall]
  any_goals omega
  · simp
    simp [List.pairwise_map]
  · exact hall_condition_of_polyomino P

/-- Case 2 of noncrossing: if row B < row A, we cannot have b < c < d with b, d in B and c in A. -/
lemma Phi_blocks_noncrossing_case2 (P : Polyomino m n) (rA rB : ℕ) (hrA : rA < n) (hrB : rB < n)
    (h_lt : rB < rA) (A B : Finset ℕ) (hA : A = ((Phi_blocks_list P)[rA]!).toFinset)
    (hB : B = ((Phi_blocks_list P)[rB]!).toFinset) (b c d : ℕ) (hb : b ∈ B) (hc : c ∈ A)
    (hd : d ∈ B) (hbc : b < c) (hcd : c < d) : False := by
  -- Use `exists_index_of_mem_row` to find `ib` such that `labels[ib] = b`
        -- and `locs[ib].2 = rB`.
  obtain ⟨ib, hib⟩ :
    ∃ ib < (black_cell_locations P.upper).length,
      (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[ib]! = b ∧
        (black_cell_locations P.upper)[ib]!.2 = rB := by
    apply exists_index_of_mem_row P rB hrB b
    aesop
      -- Use `exists_index_of_mem_row` to find `ic` such that `labels[ic] = c`
            -- and `locs[ic].2 = rA`.
  obtain ⟨ic, hic⟩ :
    ∃ ic < (black_cell_locations P.upper).length,
      (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[ic]! = c ∧
        (black_cell_locations P.upper)[ic]!.2 = rA := by
    apply exists_index_of_mem_row P rA hrA c
        (by grind)
          -- Use `exists_index_of_mem_row` to find `id` such that `labels[id] = d`
                -- and `locs[id].2 = rB`.
  obtain ⟨id, hid⟩ :
    ∃ id < (black_cell_locations P.upper).length,
      (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[id]! = d ∧
        (black_cell_locations P.upper)[id]!.2 = rB := by
    convert exists_index_of_mem_row P rB hrB d (hB ▸ hd) using 1
      -- Apply `Phi_blocks_no_interleaving_aux` with `ib, ic, id`, `rB, rA`, `b, c, d`.
  apply
    Phi_blocks_no_interleaving_aux (green_cells P.lower) (black_cell_locations P.upper) ib ic id rB
      rA b c d
  any_goals linarith [indices_ordered_by_rows P ib ic hib.1 hic.1 (by omega)]
  · convert green_heights_sorted P.lower using 1
    unfold green_cells green_heights
    simp
    grind
  · convert
      compute_black_labels_length_eq_of_hall (green_cells P.lower) (black_cell_locations P.upper) _
    exact hall_condition_of_polyomino P

/-- If A and B are distinct blocks in Phi(P), they cannot interleave. -/
lemma Phi_blocks_noncrossing_lemma (P : Polyomino m n) (A B : Finset ℕ) (hA : A ∈ Phi_blocks P)
    (hB : B ∈ Phi_blocks P) (hAB : A ≠ B) (a b c d : ℕ) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A)
    (hd : d ∈ B) (hab : a < b) (hbc : b < c) (hcd : c < d) : False := by
  obtain ⟨rA, hrA⟩ : ∃ rA < n, A = ((Phi_blocks_list P)[rA]!).toFinset := by
    exact exists_row_of_block P A hA
  obtain ⟨rB, hrB⟩ : ∃ rB < n, B = ((Phi_blocks_list P)[rB]!).toFinset := by
    exact exists_row_of_block P B hB
  have h_rows : rA ≠ rB := by grind
  cases lt_or_gt_of_ne h_rows <;>
    [exact
      Phi_blocks_noncrossing_case1 P rA rB hrA.1 hrB.1 (by omega) A B hrA.2 hrB.2 a b c ha hb hc hab
        hbc;
    exact
      Phi_blocks_noncrossing_case2 P rA rB hrA.1 hrB.1 (by omega) A B hrA.2 hrB.2 b c d hb hc hd hbc
        hcd]

/-- The partition Phi(P) is noncrossing. -/
lemma Phi_isNoncrossing (P : Polyomino m n) [NeZero m] (hn : n > 0) : IsNoncrossing (Phi_FP P hn) := by
  intro A hA B hB hAB a b c d ha hb hc hd hab hbc hcd
  apply Phi_blocks_noncrossing_lemma P A B hA hB hAB a ha c hc b hb d hd hab hbc hcd

/-! ### Helpers for the n = 0 edge case -/

/-- Helper: when `n = 0`, the type `NC (N m 0) m` forces `m = 1` (provided `0 < m`). -/
lemma NC_m_eq_one_of_n_zero (Q : NC (N m 0) m) [NeZero m] : m = 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h := Q.blocks_card
  unfold N at h
  have hcard : Q.parts.card = 0 := by omega
  by_contra hm1
  have hm2 : m ≥ 2 := by omega
  have : (Finset.Icc 1 (m - 1) : Finset ℕ).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
  obtain ⟨x, hx⟩ := this
  obtain ⟨B, hB, _⟩ := Q.FP.exists_mem hx
  exact absurd (Finset.card_pos.mpr ⟨B, hB⟩) (by omega)

/-- Helper: when `n = 0`, a `Polyomino m 0` with `0 < m` also forces `m = 1`. -/
lemma Polyomino_m_eq_one_of_n_zero (P : Polyomino m 0) [NeZero m] : m = 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have := P.upper_above_lower
  have := P.touch_only_at_ends
  simp_all +decide [PolyominoPath.areaUnder]
  have h_vertices :
    P.upper.vertices = List.map (fun i ↦ (i, 0)) (List.range (m + 1)) ∧
      P.lower.vertices = List.map (fun i ↦ (i, 0)) (List.range (m + 1)) := by
    have h_vertices :
      ∀ (steps : List Bool),
        steps.count true = 0 →
          ∀ (x y : ℕ),
            PolyominoPath.vertices.aux x y steps =
              List.map (fun i ↦ (x + i, y)) (List.range (steps.length + 1)) := by
      intros steps hsteps x y
      induction' steps with step steps ih generalizing x y <;>
        simp_all +decide [List.range_succ_eq_map]
      · rfl
      · cases step <;> simp_all +decide [List.count]
        induction steps generalizing x y <;> simp_all +decide [PolyominoPath.vertices.aux]
        simp +arith +decide [List.range_succ_eq_map]
    have h_vertices :
      P.upper.vertices = List.map (fun i ↦ (i, 0)) (List.range (P.upper.steps.length + 1)) ∧
        P.lower.vertices = List.map (fun i ↦ (i, 0)) (List.range (P.lower.steps.length + 1)) := by
      exact ⟨by simpa using h_vertices P.upper.steps P.upper.count_north 0 0, by
          simpa using h_vertices P.lower.steps P.lower.count_north 0 0⟩
    have := P.upper.count_north
    have := P.lower.count_north
    simp_all +decide
    grind +suggestions
  rcases m with (_ | _ | m) <;> simp_all +decide [List.range_succ_eq_map]
  cases m <;> cases this

/-- The trivial NC partition of the empty set, for `n = 0, m = 1`. -/
def NC_trivial_1_0 : NC (N 1 0) 1 where
  FP :=
    { parts := ∅
      supIndep := by simp
      sup_parts := by simp [N]
      bot_notMem := by simp }
  isNoncrossing := by
    intro _ h
    simp at h
  blocks_card := by
    unfold N
    simp

/-- The trivial polyomino for `m = 1, n = 0`. -/
def Polyomino_trivial_1_0 : Polyomino 1 0 where
  upper := ⟨[false], by simp, by simp⟩
  lower := ⟨[false], by simp, by simp⟩
  touch_only_at_ends := by decide
  upper_above_lower := by decide

/-- `NC (N 1 0) 1` has a unique element. -/
lemma NC_zero_one_unique (Q : NC (N 1 0) 1) : Q = NC_trivial_1_0 := by
  ext x
  simp [NC_trivial_1_0]
  have hcard : Q.parts.card = 0 := by
    have h := Q.blocks_card
    unfold N at h
    omega
  rw [Finset.card_eq_zero.mp hcard]
  simp

/-- `Polyomino 1 0` has a unique element. -/
lemma Polyomino_one_zero_unique (P : Polyomino 1 0) : P = Polyomino_trivial_1_0 := by
  nontriviality
  cases ‹_›
  cases P
  rename_i h₁ h₂ h₃ h₄
  congr
  · rcases h₁ with ⟨_ | ⟨a, _ | ⟨b, l⟩⟩, h₁, h₂⟩ <;> simp_all +decide
    · contradiction
    · cases a <;> trivial
    · grind
  · cases h₂
    rename_i k hk₁ hk₂
    rcases k with (_ | ⟨_, _ | k⟩) <;> simp_all +decide
    · contradiction
    · cases ‹Bool› <;> trivial
    · grind


/-- **Forward bijection** from `Polyomino m n` to `NC (N m n) m`.
    Requires only `[NeZero m]`; the `n = 0` edge case is handled explicitly. -/
def Phi (P : Polyomino m n) [NeZero m] : NC (N m n) m :=
  if hn : 0 < n then
    { FP := Phi_FP P hn
      isNoncrossing := Phi_isNoncrossing P hn
      blocks_card := by
        show (Phi_blocks P).card + m = N m n + 1
        have h := Phi_blocks_card P hn
        unfold N
        omega }
  else by
    have hn0 : n = 0 := by omega
    subst hn0
    have hm1 : m = 1 := Polyomino_m_eq_one_of_n_zero P
    subst hm1
    exact NC_trivial_1_0

/-- When `0 < n`, `(Phi P).parts = Phi_blocks P`. -/
@[simp]
lemma Phi_parts_eq (P : Polyomino m n) [NeZero m] (hn : 0 < n) : (Phi P).parts = Phi_blocks P := by
  simp only [Phi, dif_pos hn, Phi_FP]

/-- When `0 < n`, `(Phi P).FP = Phi_FP P hn`. -/
lemma Phi_FP_eq (P : Polyomino m n) [NeZero m] (hn : 0 < n) : (Phi P).FP = Phi_FP P hn := by
  simp only [Phi, dif_pos hn]

/-- The index in the steps list corresponding to the end of the k-th block. -/
def Psi_upper_steps_index (P : NC (N m n) m) (k : ℕ) : ℕ :=
  (P.sorted_blocks.take k).foldl (fun acc B ↦ acc + B.card) 0

/-- The length of the prefix of steps is equal to the index. -/
def Psi_upper_steps_prefix (P : NC (N m n) m) (k : ℕ) : List Bool :=
  ((P.sorted_blocks.take k).map (fun B ↦ true :: List.replicate (B.card - 1) false)).flatten

lemma Psi_upper_steps_prefix_length (P : NC (N m n) m) (k : ℕ) :
    (Psi_upper_steps_prefix P k).length = Psi_upper_steps_index P k := by
  -- The total number of steps (true or false) is the sum of the lengths of
      -- the lists created for each block.
  have h_total_steps :
    (List.flatten
          (List.map (fun B ↦ true :: List.replicate (B.card - 1) false)
            (List.take k P.sorted_blocks))).length =
      List.sum (List.map (fun B ↦ B.card) (List.take k P.sorted_blocks)) := by
    -- The length of each list in `Psi_upper_steps_prefix` is equal to the
          -- cardinality of the corresponding block.
    have h_length_each :
      ∀ B ∈ List.take k P.sorted_blocks,
        (true :: List.replicate (B.card - 1) false).length = B.card := by
      intro B hB
      have hB_card : B.card ≥ 1 := by
        have hB_mem : B ∈ P.FP.parts := (Finset.mem_sort blockRel).mp (List.mem_of_mem_take hB)
        exact Finset.card_pos.mpr
            (Finset.nonempty_of_ne_empty (by
                rintro rfl
                exact absurd hB_mem (by simp)))
      cases B_card : B.card <;> aesop
    rw [List.length_flatten]
    rw [List.map_map]
    exact congr_arg _ (List.map_congr_left fun x hx ↦ h_length_each x hx)
  convert h_total_steps using 1
  unfold Psi_upper_steps_index
  induction' (List.take k P.sorted_blocks) using List.reverseRecOn with B blocks ih <;> aesop

/-- The number of North steps in the prefix corresponding to the first k blocks is k. -/
lemma Psi_upper_steps_prefix_count_true (P : NC (N m n) m) (k : ℕ) (hk : k ≤ n) :
    (Psi_upper_steps_prefix P k).count true = k := by
  -- By definition of `Phi`, we know that the steps list is constructed by
      -- concatenating the North steps (true) and East steps (false) for each
      -- block.
  simp [Psi_upper_steps_prefix]
  induction' k with k ih
  · rfl
  · rw [List.take_add_one]
    cases h : (List.map (fun B ↦ true :: List.replicate (B.card - 1) false) P.sorted_blocks)[k]? <;>
      simp_all
    · have h_parts_card : P.FP.parts.card = n := by
        have := P.blocks_card
        unfold N at this
        omega
      have h_len : P.sorted_blocks.length = P.FP.parts.card := by simp [NC.sorted_blocks]
      omega
    · grind

/-- The coordinates of the i-th vertex correspond to the counts of East and North steps in
the first i steps. -/
lemma vertices_get_eq_count (p : PolyominoPath m n) (i : ℕ) (hi : i < p.vertices.length) :
    (p.vertices[i]!).1 = (p.steps.take i).count false ∧
      (p.vertices[i]!).2 = (p.steps.take i).count true := by
  -- By definition of `vertices.aux`, we can prove this by induction on `i`.
  have h_vertices_aux :
    ∀ (x y : ℕ) (steps : List Bool) (i : ℕ),
      i ≤ List.length steps →
        (PolyominoPath.vertices.aux x y steps)[i]! =
          (x + List.count false (List.take i steps), y + List.count true (List.take i steps)) := by
    intros x y steps i hi
    induction' steps with b bs ih generalizing x y i
    · aesop
    · rcases i <;> simp_all +arith [PolyominoPath.vertices.aux]
      grind
  convert h_vertices_aux 0 0 p.steps i _ using 1
  · unfold PolyominoPath.vertices
    aesop
  · have h_vertices_length : p.vertices.length = p.steps.length + 1 := by
      have h_vertices_length :
        ∀ (x y : ℕ) (steps : List Bool),
          (PolyominoPath.vertices.aux x y steps).length = steps.length + 1 := by
        intros x y steps
        induction' steps with step steps ih generalizing x y <;>
          simp +arith [*, PolyominoPath.vertices.aux]
      exact h_vertices_length 0 0 p.steps
    omega

/-- The prefix of steps corresponding to the first k blocks is equal to the first `index` steps
of the upper path. -/
lemma Psi_upper_steps_prefix_eq_take (P : NC (N m n) m) (k : ℕ) :
    Psi_upper_steps_prefix P k = (Psi_upper_steps P).take (Psi_upper_steps_index P k) := by
  have h_prefix_take :
    Psi_upper_steps_prefix P k =
      List.take (Psi_upper_steps_prefix P k |> List.length) (Psi_upper_steps P) := by
    have h_prefix_take :
      Psi_upper_steps_prefix P k =
        List.take (Psi_upper_steps_prefix P k).length
          (List.flatten
            ((P.sorted_blocks.map (fun B ↦ true :: List.replicate (B.card - 1) false)))) := by
      unfold Psi_upper_steps_prefix
      rw [← List.take_append_drop k P.sorted_blocks, List.map_append, List.flatten_append]
      cases min_cases k (P.sorted_blocks.length) <;> simp_all
    convert h_prefix_take using 1
    rw [Psi_upper_steps]
    rw [List.take_append_of_le_length]
    grind
  exact h_prefix_take.trans (by rw [Psi_upper_steps_prefix_length])

/-- The number of East steps in the prefix corresponding to the first k blocks is equal to
Psi_upper_x P k. -/
lemma Psi_upper_steps_prefix_count_false (P : NC (N m n) m) (k : ℕ) (hk : k ≤ n) :
    (Psi_upper_steps_prefix P k).count false = Psi_upper_x P k := by
  unfold Psi_upper_x Psi_upper_steps_prefix
  rw [tsub_eq_of_eq_add]
  induction' k with k ih <;> simp_all [List.take_add_one]
  rcases h : P.sorted_blocks[k]? with (_ | s) <;> simp_all [List.count]
  · have := P.blocks_card
    simp_all [List.take_of_length_le]
    have := P.FP.sup_parts
    simp_all [N]
    have h_card : P.sorted_blocks.length = P.parts.card := by simp [NC.sorted_blocks]
    omega
  · rw [ih (Nat.le_of_succ_le hk)]
    simp +arith [List.countP_replicate]
    have : s ∈ P.FP.parts := by
      have h_mem : s ∈ P.sorted_blocks := by grind
      exact (Finset.mem_sort blockRel).mp h_mem
    have : 1 ≤ s.card := Finset.card_pos.mpr (P.FP.nonempty_of_mem_parts this)
    grind

def Psi_lower_steps_prefix (P : NC (N m n) m) (k : ℕ) : List Bool :=
  Psi_lower_steps_aux ((Psi_maxima P).take k) 0

lemma Psi_lower_steps_prefix_is_prefix (P : NC (N m n) m) (k : ℕ) :
    Psi_lower_steps_prefix P k <+: Psi_lower_steps P := by
  -- By definition of `Psi_lower_steps_aux`, we can split the list into the
      -- first `k` blocks and the rest.
  have h_split :
    ∀ (l1 l2 : List ℕ) (prev : ℕ),
      Psi_lower_steps_aux (l1 ++ l2) prev =
        Psi_lower_steps_aux l1 prev ++ Psi_lower_steps_aux l2 (l1.getLast?.getD prev) := by
    intros l1 l2 prev
    induction' l1 with l1_hd l1_tl l1_ih generalizing prev
    · cases l2 <;> rfl
    · simp_all [Psi_lower_steps_aux]
      cases l1_tl <;> aesop
  convert h_split (List.take k (Psi_maxima P)) (List.drop k (Psi_maxima P)) 0 |> fun x ↦
      x.symm ▸ List.prefix_append _ _ using 1
  rw [List.take_append_drop]
  exact Psi_lower_steps_eq_aux P

/-- The vertices of a concatenated path are the vertices of the first path followed by the
shifted vertices of the second path.
-/
lemma vertices_append (l1 l2 : List Bool) :
    PolyominoPath.vertices.aux 0 0 (l1 ++ l2) =
      PolyominoPath.vertices.aux 0 0 l1 ++
        (PolyominoPath.vertices.aux 0 0 l2).tail.map
          (fun (x, y) ↦ (x + l1.count false, y + l1.count true)) := by
  induction' l2 using List.reverseRecOn with l2 ih generalizing l1 <;>
    simp_all +decide [PolyominoPath.vertices.aux]
  rename_i h
  specialize h (l1 ++ [ih])
  simp_all +decide
  have h_vertices_append :
    ∀ (l : List Bool) (acc_x acc_y : ℕ),
      PolyominoPath.vertices.aux acc_x acc_y l =
        List.map (fun (x, y) ↦ (acc_x + x, acc_y + y))
          (List.map (fun l ↦ (l.count false, l.count true)) (List.inits l)) := by
    intros l acc_x acc_y
    induction' l with l ih generalizing acc_x acc_y <;>
      simp_all +decide [PolyominoPath.vertices.aux]
    grind +splitImp
  simp +decide [List.inits_append, h_vertices_append] at h ⊢
  simp +decide [add_comm, add_left_comm, Function.comp_def]

lemma blocks_to_steps_vertices_le (blocks : List (Finset ℕ)) (h_blocks : ∀ B ∈ blocks, B.card ≥ 1) :
    let steps := (blocks.map (fun B ↦ true :: List.replicate (B.card - 1) false)).flatten
    let vertices := PolyominoPath.vertices.aux 0 0 steps
    ∀ v ∈ vertices, v.2 ≤ blocks.length → v.1 ≤ ((blocks.take v.2).map Finset.card).sum - v.2 := by
  induction' blocks with B blocks ih <;> simp_all +decide
  intro a b hab hb
  specialize ih
  rcases b with (_ | b) <;> simp_all +decide [PolyominoPath.vertices.aux]
  · have h_vertices_aux :
      ∀ (l : List Bool) (x y : ℕ), y > 0 → ∀ v ∈ PolyominoPath.vertices.aux x y l, v.2 ≥ y := by
      intros l x y hy v hv
      induction' l with l ih generalizing x y v <;> simp_all +decide [PolyominoPath.vertices.aux]
      grind +splitImp
    grind
  · have h_vertex :
      ∀ (l : List Bool) (x y : ℕ),
        PolyominoPath.vertices.aux x y l =
          List.map (fun i ↦ (x + (l.take i).count false, y + (l.take i).count true))
            (List.range (l.length + 1)) := by
      intros l x y
      induction' l with l ih generalizing x y <;> simp_all +decide [PolyominoPath.vertices.aux]
      simp +decide [List.range_succ_eq_map, List.map]
      cases l <;> simp +decide [List.count]
      · exact fun _ _ ↦ by ring
      · exact fun _ _ ↦ by ring
    simp_all +decide [List.mem_map, List.mem_range]
    rcases hab with ⟨k, hk₁, rfl, hk₂⟩
    rcases k with (_ | k) <;> simp_all +arith +decide [List.take_append]
    specialize ih
        (List.count false
          (List.take (k + 1 - (B.card - 1))
            (List.map (fun B ↦ true :: List.replicate (B.card - 1) false) blocks).flatten))
        (List.count true
          (List.take (k + 1 - (B.card - 1))
            (List.map (fun B ↦ true :: List.replicate (B.card - 1) false) blocks).flatten))
        (k + 1 - (B.card - 1))
    simp_all +decide [List.count_replicate]
    exact le_tsub_of_add_le_left (by
          linarith [Nat.sub_add_cancel (show 1 ≤ B.card from Finset.card_pos.mpr h_blocks.1),
            min_le_left (k + 1) (B.card - 1), min_le_right (k + 1) (B.card - 1),
            Nat.sub_add_cancel
              (show b ≤ (List.take b (List.map Finset.card blocks)).sum from by
                have h_sum_ge_b :
                  ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → ∀ b ≤ l.length, b ≤ (List.take b l).sum := by
                  intros l hl b hb
                  induction' b with b ih <;> simp_all +decide [List.take]
                  exact lt_add_of_le_of_pos (ih hb.le) (hl _ (by simp))
                exact h_sum_ge_b _
                    (fun x hx ↦ by
                      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                      exact Finset.card_pos.mpr (h_blocks.2 y hy))
                    _ (by simpa using hb))])

lemma sum_get_verticals_list_cons_true (bs : List Bool) :
    (get_verticals_list (true :: bs)).sum = (get_verticals_list bs).sum := by
  rw [get_verticals_list]
  grind

/-- Adding an East step at the beginning increases the x-coordinate of all subsequent vertical
steps by 1, so the sum increases by the number of vertical steps (`count true`). -/
lemma sum_get_verticals_list_cons_false (bs : List Bool) :
    (get_verticals_list (false :: bs)).sum = (get_verticals_list bs).sum + bs.count true := by
  induction bs <;> simp_all +arith +decide [get_verticals_list]
  cases ‹Bool› <;> simp_all +arith [get_verticals_list]

/-- Adding a North step at the beginning increases the height of all subsequent East steps by 1,
so the area increases by the number of East steps (`count false`). -/
lemma areaUnder_list_cons_true (bs : List Bool) :
    areaUnder_list (true :: bs) = areaUnder_list bs + bs.count false := by
  unfold areaUnder_list
  simp [add_comm]
    -- By definition of `areaUnder_list.aux`, adding a true at the beginning of
        -- the list increases the height by 1 for all subsequent East steps.
  have h_areaUnder_list_aux_true :
    ∀ (h : ℕ) (bs : List Bool), areaUnder_list.aux h (true :: bs) = areaUnder_list.aux (h + 1) bs := by
    aesop
      -- By definition of `areaUnder_list.aux`, adding 1 to the height increases
          -- the area by the count of false values in `bs`.
  have h_areaUnder_list_aux_add_one :
    ∀ (h : ℕ) (bs : List Bool),
      areaUnder_list.aux (h + 1) bs = areaUnder_list.aux h bs + List.count false bs := by
    intro h bs
    induction' bs with b bs ih generalizing h <;> simp_all +decide [areaUnder_list.aux]
    cases b <;> simp +arith +decide [List.count]
  rw [h_areaUnder_list_aux_true, h_areaUnder_list_aux_add_one, add_comm]

/-- Adding an East step at the beginning (at height 0) adds 0 to the area,
so the area is unchanged. -/
lemma areaUnder_list_cons_false (bs : List Bool) :
    areaUnder_list (false :: bs) = areaUnder_list bs := by
  have h_areaUnder_list_false :
    ∀ (bs : List Bool), areaUnder_list (false :: bs) = areaUnder_list bs := by
    intro bs
    simp [areaUnder_list]
    induction bs <;> simp_all +decide [areaUnder_list.aux]
  exact h_areaUnder_list_false bs

/-- For any list of steps `l`, the sum of the area under the path and the sum of the
x-coordinates of the vertical steps is equal to the product of the number of East steps and
the number of North steps. -/
lemma areaUnder_list_add_sum_verticals_eq_mul_counts (l : List Bool) :
    areaUnder_list l + (get_verticals_list l).sum = (l.count false) * (l.count true) := by
  -- We'll use induction on the list `l`.
  induction' l with b l ih
  · rfl
  · cases b <;> simp_all
    · convert congr_arg (· + List.count true l) ih using 1
      ring_nf
      · rw [areaUnder_list_cons_false, sum_get_verticals_list_cons_false]
        ring
      · ring
    · convert congr_arg (· + List.count false l) ih using 1
      ring_nf
      rw [areaUnder_list_cons_true, sum_get_verticals_list_cons_true]
      ring

/-- The area under a `PolyominoPath` is equal to `areaUnder_list` of its steps. -/
lemma PolyominoPath_areaUnder_eq_list (p : PolyominoPath m n) :
    p.areaUnder = areaUnder_list p.steps := by
  -- By definition of `PolyominoPath.areaUnder`, we have
      -- `p.areaUnder = areaUnder_list p.steps` by definition.
  simp [PolyominoPath.areaUnder, areaUnder_list]
    -- By definition of `areaUnder_list.aux` and `PolyominoPath.areaUnder.aux`,
        -- they are equal by definition.
  have h_eq :
    ∀ (x : ℕ) (steps : List Bool),
      areaUnder_list.aux x steps = PolyominoPath.areaUnder.aux x steps := by
    intros x steps
    induction' steps with b steps ih generalizing x <;>
      simp +decide [*, areaUnder_list.aux, PolyominoPath.areaUnder.aux]
  rw [h_eq]

/-- The `get_verticals` function of a `PolyominoPath` is equivalent to `get_verticals_aux` with
initial arguments `0` and `[]`. -/
lemma PolyominoPath_get_verticals_eq_aux (p : PolyominoPath m n) :
    p.get_verticals = get_verticals_aux 0 [] p.steps := by
  -- By definition of `get_verticals`, we know that it is equal to
      -- `get_verticals_aux 0 [] p.steps` by the unfold.
  unfold PolyominoPath.get_verticals
  convert rfl
  funext x y l
  exact (by induction' l with h t ih generalizing x y <;> unfold get_verticals_aux <;> aesop)

/-- The `get_verticals` function of a `PolyominoPath` is equivalent to
`get_verticals_list` of its steps. -/
lemma PolyominoPath_get_verticals_eq_list (p : PolyominoPath m n) :
    p.get_verticals = get_verticals_list p.steps := by
  have h_get_verticals_eq :
    ∀ (steps : List Bool), get_verticals_aux 0 [] steps = get_verticals_list steps := by
    intro steps
    rw [get_verticals_list_eq_aux_global]
    norm_num [get_verticals_list]
  convert h_get_verticals_eq p.steps using 1
  exact PolyominoPath_get_verticals_eq_aux p

/-- The sum of the area under the path and the sum of the x-coordinates of the vertical steps
is equal to `m * n`. -/
lemma areaUnder_eq_m_n_sub_sum_verticals (p : PolyominoPath m n) :
    p.areaUnder + p.get_verticals.sum = m * n := by
  have h_areaUnder_eq :
    p.areaUnder = areaUnder_list p.steps ∧ p.get_verticals = get_verticals_list p.steps := by
    exact ⟨PolyominoPath_areaUnder_eq_list p, PolyominoPath_get_verticals_eq_list p⟩
  have h_counts : p.steps.count false = m ∧ p.steps.count true = n := by
    cases p
    aesop
  rw [h_areaUnder_eq.1, h_areaUnder_eq.2, areaUnder_list_add_sum_verticals_eq_mul_counts,
    h_counts.1, h_counts.2]

/-- The `get_verticals_list` of a concatenation `l1 ++ l2` is the `get_verticals_list` of `l1`
followed by the `get_verticals_list` of `l2` shifted by the number of East steps in `l1`.
-/
lemma get_verticals_append (l1 l2 : List Bool) :
    get_verticals_list (l1 ++ l2) =
      get_verticals_list l1 ++ (get_verticals_list l2).map (· + l1.count false) := by
  -- We can prove this by induction on `l1`.
  induction' l1 with b l1 ih
  · cases l2 <;> simp +decide [*]
  · cases b <;> simp_all +decide [get_verticals_list]

lemma get_verticals_block_steps (n : ℕ) :
    get_verticals_list (true :: List.replicate n false) = [0] := by
  unfold get_verticals_list
  induction n <;> simp_all +decide [List.replicate]
  unfold get_verticals_list
  aesop

/-- Recurrence relation for `get_verticals_list` of `blocks_to_steps_main`. -/
lemma get_verticals_blocks_to_steps_cons (B : Finset ℕ) (blocks : List (Finset ℕ)) :
    get_verticals_list (blocks_to_steps_main (B :: blocks)) =
      0 :: (get_verticals_list (blocks_to_steps_main blocks)).map (· + (B.card - 1)) := by
  have h_append :
    get_verticals_list (true :: List.replicate (B.card - 1) false ++ blocks_to_steps_main blocks) =
      get_verticals_list (true :: List.replicate (B.card - 1) false) ++
        (get_verticals_list (blocks_to_steps_main blocks)).map (fun x ↦ x + (B.card - 1)) := by
    rw [get_verticals_append]
    simp +arith
  convert h_append using 1
  rw [get_verticals_block_steps]
  rfl

/-- Appending `[false]` to a list of steps does not change the list of vertical steps. -/
lemma get_verticals_list_append_false (l : List Bool) :
    get_verticals_list (l ++ [false]) = get_verticals_list l := by
  convert get_verticals_append l [false] using 1
  simp +zetaDelta at *
  native_decide +revert

/-- The vertical steps of the concatenated block steps correspond to the cumulative sums
of `card - 1`, assuming `B.card ≥ 1` for all blocks. -/
lemma get_verticals_blocks_to_steps (blocks : List (Finset ℕ)) (h_card : ∀ B ∈ blocks, B.card ≥ 1) :
    get_verticals_list (blocks_to_steps_main blocks) =
      (List.range blocks.length).map
        (fun k ↦ (blocks.take k).foldl (fun acc B ↦ acc + B.card) 0 - k) := by
  -- We proceed by induction on the length of the blocks list.
  induction' blocks with B blocks ih
  · rfl
  · specialize ih (fun x hx ↦ h_card x (List.mem_cons_of_mem _ hx))
    simp_all +decide [List.range_succ_eq_map]
    convert get_verticals_blocks_to_steps_cons B blocks using 1
    simp_all +decide [Function.comp, List.take]
    intro a ha
    rw [show
        List.foldl (fun acc B ↦ acc + B.card) B.card (List.take a blocks) =
          List.foldl (fun acc B ↦ acc + B.card) 0 (List.take a blocks) + B.card
        from ?_]
    · rw [tsub_add_tsub_comm] <;> try linarith [Finset.card_pos.mpr h_card.1]
      induction' a with a ih <;> simp_all +decide [List.take_add_one]
      rw [List.getElem?_eq_getElem (by linarith)]
      exact Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (ih (by linarith))
            (Nat.lt_add_of_pos_right (Finset.card_pos.mpr (h_card.2 _ (by simp)))))
    · induction' (List.take a blocks) using List.reverseRecOn with B blocks ih <;>
        simp_all [add_comm, add_left_comm]

/-- The k-th vertical step of the upper path has x-coordinate `Psi_upper_x P k`. -/
lemma Psi_upper_get_verticals_eq (P : NC (N m n) m) (k : ℕ) (hk : k < n) [NeZero m] :
    (Psi_upper_path P).get_verticals[k]! = Psi_upper_x P k := by
  have h_block_card_ge_one (P : NC (N m n) m) :
    ∃ blocks : List (Finset ℕ), P.sorted_blocks = blocks ∧ ∀ B ∈ blocks, B.card ≥ 1 := by
    have h_block_card_ge_one : ∀ B ∈ P.FP.parts, B.card ≥ 1 := by
      exact fun B hB ↦
        Finset.card_pos.mpr <|
          Finset.nonempty_of_ne_empty <| by
            rintro rfl
            have := P.parts_nonempty
            aesop
    unfold NC.sorted_blocks
    aesop
  obtain ⟨blocks, h_blocks_eq, h_blocks_card⟩ := h_block_card_ge_one P
  have h_verticals_blocks_to_steps :
    get_verticals_list (blocks_to_steps_main blocks ++ [false]) =
      (List.range n).map (fun k ↦ (blocks.take k).foldl (fun acc B ↦ acc + B.card) 0 - k) := by
    convert get_verticals_blocks_to_steps blocks h_blocks_card using 1
    · exact get_verticals_list_append_false (blocks_to_steps_main blocks)
    · rw [← h_blocks_eq, sorted_blocks_length]
  have h_verticals_blocks_to_steps_eq :
    (Psi_upper_path P).get_verticals =
      (List.range n).map (fun k ↦ (blocks.take k).foldl (fun acc B ↦ acc + B.card) 0 - k) := by
    convert h_verticals_blocks_to_steps using 1
    convert PolyominoPath_get_verticals_eq_list (Psi_upper_path P) using 1
    exact congrArg get_verticals_list
        (congrFun
          (congrArg HAppend.hAppend (congrArg blocks_to_steps_main (id (Eq.symm h_blocks_eq))))
          [false])
  unfold Psi_upper_x
  aesop

/-- Corrected recurrence relation for `get_verticals_list` of `Psi_lower_steps_aux`. -/
lemma get_verticals_Psi_lower_steps_aux_cons_correct (b : ℕ) (rest : List ℕ) (prev : ℕ) :
    let count := if prev == 0 then b else b - prev - 1
    get_verticals_list (Psi_lower_steps_aux (b :: rest) prev) =
      count :: (get_verticals_list (Psi_lower_steps_aux rest b)).map (· + count) := by
  -- Let's simplify the expression using the definition of `block_append_count`.
  set count := if prev == 0 then b else b - prev - 1
  convert
    get_verticals_append (List.replicate count false ++ [true]) (Psi_lower_steps_aux rest b) using 1
  have h_simp : get_verticals_list (List.replicate count false ++ [true]) = [count] := by
    induction count <;> simp_all +decide [List.replicate]
    unfold get_verticals_list
    aesop
  grind

/-- For any vertex `(x, y)` on the upper path with `y < n`, `x ≤ Psi_upper_x P y`.
-/
lemma Psi_upper_vertices_bound (P : NC (N m n) m) [NeZero m] (hn : n > 0) (v : ℕ × ℕ)
    (hv : v ∈ (Psi_upper_path P).vertices) (hvn : v.2 < n) : v.1 ≤ Psi_upper_x P v.2 := by
  have h_x_le :
    ∀ k ≤ n,
      ∀ v ∈ (PolyominoPath.vertices.aux 0 0 (Psi_upper_steps_prefix P k)),
        v.2 ≤ k → v.1 ≤ Psi_upper_x P v.2 := by
    intro k hk v hv hvk
    have h_x_le : v.1 ≤ ((P.sorted_blocks.take v.2).map Finset.card).sum - v.2 := by
      have :=
        blocks_to_steps_vertices_le (List.take k P.sorted_blocks) (by
            -- By definition of `sorted_blocks`, each block in `sorted_blocks` has a cardinality of at least 1.
            have h_card_ge_one : ∀ B ∈ P.sorted_blocks, 1 ≤ B.card := by
              intro B hB
              have :=
                P.FP.nonempty_of_mem_parts
                  (show B ∈ P.FP.parts from by exact (Finset.mem_sort blockRel).mp hB)
              aesop
            exact fun B hB ↦ h_card_ge_one B <| List.mem_of_mem_take hB)
          v hv (by
            simp +decide [List.length_take, P.sorted_blocks_length]
            unfold N
            omega)
      grind +locals
    convert h_x_le using 1
    convert Psi_upper_x_list_eq_sum (P.sorted_blocks) v.2 using 1
  have h_vertices_prefix :
    PolyominoPath.vertices.aux 0 0 (Psi_upper_steps P) =
      PolyominoPath.vertices.aux 0 0 (Psi_upper_steps_prefix P n) ++
        (PolyominoPath.vertices.aux 0 0
              (Psi_upper_steps P |>.drop (Psi_upper_steps_index P n))).tail.map
          (fun (x, y) ↦ (x + (Psi_upper_steps_index P n - n), y + n)) := by
    convert vertices_append (Psi_upper_steps_prefix P n)
        (Psi_upper_steps P |>.drop (Psi_upper_steps_index P n)) using 1
    · rw [← List.take_append_drop (Psi_upper_steps_index P n) (Psi_upper_steps P),
        Psi_upper_steps_prefix_eq_take]
      simp +decide
    · rw [show List.count false (Psi_upper_steps_prefix P n) = Psi_upper_steps_index P n - n from
          ?_, show List.count true (Psi_upper_steps_prefix P n) = n from ?_]
      · exact Psi_upper_steps_prefix_count_true P n le_rfl
      · convert Psi_upper_steps_prefix_count_false P n le_rfl using 1
  simp_all +decide [Psi_upper_path]
  simp_all +decide [PolyominoPath.vertices]
  rcases hv with (hv | hv) <;> simp_all +decide [List.mem_iff_get]
  · grind +locals
  · grind +qlia

lemma Psi_lower_steps_prefix_count_false (P : NC (N m n) m) (k : ℕ) (hk : k ≤ n) :
    (Psi_lower_steps_prefix P k).count false = Psi_lower_x P k := by
  unfold Psi_lower_x Psi_lower_steps_prefix
  split_ifs <;> simp_all +decide
  · convert Psi_lower_steps_aux_count_false_eq_sum (List.take k (Psi_maxima P)) 0 using 1
    have h_telescoping :
      telescoping_sum (List.take k (Psi_maxima P)) 0 =
        (List.take k (Psi_maxima P)).getLast
            (List.ne_nil_of_length_pos (by
                simp +zetaDelta at *
                exact ⟨Nat.pos_of_ne_zero ‹_›, by
                    rw [Psi_maxima]
                    exact List.length_pos_iff.mpr (by aesop)⟩)) -
          (k - 1) := by
      all_goals generalize_proofs at *
      convert telescoping_sum_eq_last_sub_length _ _ _ _
      · simp +zetaDelta at *
        exact le_trans (Nat.le_of_pred_lt ‹_›) (by simp +decide [Psi_maxima])
      · exact List.Pairwise.take (Psi_maxima_strict_sorted P)
      · exact fun x hx ↦ Psi_maxima_pos P x <| List.mem_of_mem_take hx
      · expose_names
        exact List.length_pos_iff.mpr pf
    generalize_proofs at *
    simp_all +decide [Psi_maxima]
    grind
  · have h_len : (P.sorted_blocks.map block_max).length = n := by
      have h_len : P.FP.parts.card = n := by
        have := P.blocks_card
        unfold N at this
        omega
      unfold NC.sorted_blocks
      aesop
    grind

/-- The number of North steps in the prefix of the lower path corresponding
to the first k blocks is k. -/
lemma Psi_lower_steps_prefix_count_true (P : NC (N m n) m) [NeZero m] (k : ℕ) (hk : k ≤ n) :
    (Psi_lower_steps_prefix P k).count true = k := by
  -- By definition of `Psi_lower_steps_prefix`, the count of true values in
      -- the prefix is equal to the length of the input list.
  have h_count_true : (Psi_lower_steps_prefix P k).count true = ((Psi_maxima P).take k).length := by
    convert Psi_lower_steps_aux_count_true (List.take k (Psi_maxima P)) 0 using 1
  convert h_count_true
  by_cases hk' : k ≤ (Psi_maxima P).length
  · rw [List.length_take, min_eq_left hk']
  · rw [Psi_maxima_length P] at hk'
    omega

lemma Psi_lower_steps_aux_ends_with_true (l : List ℕ) (prev : ℕ) (hl : l ≠ []) :
    (Psi_lower_steps_aux l prev).getLast? = some true := by
  -- We proceed by induction on the list `l`.
  induction' l with b rest ih generalizing prev
  · grind
  · by_cases h : rest = [] <;> simp_all +decide
    · cases b <;> simp +decide [Psi_lower_steps_aux]
    · -- By definition of `Psi_lower_steps_aux`, we can split the list into the first element and the rest.
      have h_split :
        Psi_lower_steps_aux (b :: rest) prev =
          List.replicate (if prev == 0 then b else b - prev - 1) false ++ [true] ++
            Psi_lower_steps_aux rest b :=
        by rfl
      grind +ring

lemma Psi_lower_steps_prefix_ends_with_true (P : NC (N m n) m) (h : ℕ) (h_pos : h > 0)
    (hn : n > 0) : (Psi_lower_steps_prefix P h).getLast? = some true := by
  have h_nonempty : (Psi_maxima P).take h ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_take]
    have hPsi : (Psi_maxima P).length = n := by
      simp [Psi_maxima, NC.sorted_blocks]
      have := P.blocks_card
      unfold N at this
      omega
    omega
  convert Psi_lower_steps_aux_ends_with_true _ _ h_nonempty using 1

/-- If `l1` and `l2` are prefixes of `L` with the same number of `true`s, and `l1`
ends with `true` (if non-empty), then `l1` is a prefix of `l2`.
-/
lemma prefix_of_prefix_count_true_eq {L l1 l2 : List Bool} (h1 : l1 <+: L) (h2 : l2 <+: L)
    (h_count : l1.count true = l2.count true) (h_end : l1 ≠ [] → l1.getLast? = some true) :
    l1 <+: l2 := by
  -- Since `l1` and `l2` are both prefixes of `L`, they are comparable: either
    -- `l1 <+: l2` or `l2 <+: l1`. We consider both cases.
  by_cases h_le : l1 <+: l2 ∨ l2 <+: l1
  · cases h_le <;> simp_all
    cases' ‹_› with p hp
    induction p using List.reverseRecOn <;> aesop
  · have h_comparable : ∀ {l1 l2 : List Bool}, l1 <+: L → l2 <+: L → l1 <+: l2 ∨ l2 <+: l1 := by
      exact fun {l1 l2} a a_1 ↦ List.prefix_or_prefix_of_prefix a a_1
    exact h_comparable h1 h2 |> Or.resolve_right <| by tauto

lemma Psi_lower_vertices_bound (P : NC (N m n) m) [NeZero m] (hn : n > 0) (v : ℕ × ℕ)
    (hv : v ∈ (Psi_lower_path P hn).vertices) : v.1 ≥ Psi_lower_x P v.2 := by
  -- Let `L` be the prefix of steps corresponding to vertex `v`.
  obtain ⟨L, hL⟩ : ∃ L : List Bool, L <+: Psi_lower_steps P ∧ (L.count false, L.count true) = v := by
    have h_vertex :
      ∀ i < (Psi_lower_path P hn).vertices.length,
        ∃ L : List Bool,
          L <+: Psi_lower_steps P ∧
            (L.count false, L.count true) = (Psi_lower_path P hn).vertices[i]! := by
      intro i hi
      use (Psi_lower_path P hn).steps.take i
      refine ⟨List.take_prefix _ _, ?_⟩
      have := vertices_get_eq_count (Psi_lower_path P hn) i hi
      aesop
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hv
    specialize h_vertex i (by simp)
    aesop
      -- By definition, `Psi_lower_x P h = (Psi_lower_steps_prefix P h).count false`.
  have h_psi_lower_x :
    Psi_lower_x P (L.count true) = (Psi_lower_steps_prefix P (L.count true)).count false := by
    convert Psi_lower_steps_prefix_count_false P (L.count true) _ |> Eq.symm
    have h_count_true_le_n : (Psi_lower_steps P).count true = n := by
      exact Psi_lower_steps_count_north P
    have h_count_true_le_n : (L.count true) ≤ (Psi_lower_steps P).count true := by
      have h_count_true_le_n :
        ∀ {l1 l2 : List Bool}, l1 <+: l2 → (l1.count true) ≤ (l2.count true) := by
        intros l1 l2 h
        induction h
        aesop
      exact h_count_true_le_n hL.left
    omega
      -- Since `Psi_lower_steps_prefix P (L.count true)` is a prefix of `L`, we
            -- have `(Psi_lower_steps_prefix P (L.count true)).count false ≤
            -- L.count false`.
  have h_prefix : Psi_lower_steps_prefix P (L.count true) <+: L := by
    apply prefix_of_prefix_count_true_eq
    any_goals exact Psi_lower_steps P
    · convert Psi_lower_steps_prefix_is_prefix P (L.count true) using 1
    · exact hL.1
    · convert Psi_lower_steps_prefix_count_true P (List.count true L) _
      have h_count_true_le_n : (Psi_lower_steps P).count true = n := Psi_lower_steps_count_north P
      have h_count_true_le_n : (L.count true) ≤ (Psi_lower_steps P).count true := by
        have h_sublist : L.Sublist (Psi_lower_steps P) := hL.1.sublist
        exact hL.1.sublist.count_le _
      omega
    · intro h_nonempty
      convert Psi_lower_steps_prefix_ends_with_true P (L.count true) (Nat.pos_of_ne_zero _) hn using 1
      exact (ne_of_apply_ne (Psi_lower_steps_prefix P) fun a ↦ h_nonempty a.symm).symm
  cases h_prefix
  aesop

/-- The only vertex on the upper path with y-coordinate 0 is (0,0).
-/
lemma Psi_upper_vertex_y_zero (P : NC (N m n) m) [NeZero m] (hn : n > 0) (v : ℕ × ℕ)
    (hv : v ∈ (Psi_upper_path P).vertices) (hy : v.2 = 0) : v = (0, 0) := by
  have h_y_zero :
    ∀ i,
      i < (Psi_upper_path P).vertices.length →
        (Psi_upper_path P).vertices[i]!.2 = 0 → (Psi_upper_path P).vertices[i]! = (0, 0) := by
    intros i hi h_y_zero
    have h_x_zero : (Psi_upper_path P).vertices[i]!.1 = 0 := by
      have h_x_zero :
        ∀ i,
          i < (Psi_upper_path P).vertices.length →
            (Psi_upper_path P).vertices[i]!.2 = 0 → (Psi_upper_path P).vertices[i]!.1 ≤ 0 := by
        intros i hi h_y_zero
        have h_x_zero : (Psi_upper_path P).vertices[i]!.1 ≤ Psi_upper_x P 0 := by
          convert Psi_upper_vertices_bound P hn _ _ _
          · exact h_y_zero.symm
          · cases h : (Psi_upper_path P).vertices <;> aesop
          · linarith
        unfold Psi_upper_x at h_x_zero
        aesop
      exact le_antisymm (h_x_zero i hi h_y_zero) (Nat.zero_le _)
    exact Prod.ext h_x_zero h_y_zero
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hv
  specialize h_y_zero i
  aesop

/-- The lower path steps end with a North step.
-/
lemma Psi_lower_steps_ends_with_true (P : NC (N m n) m) [NeZero m] (hn : n > 0) :
    (Psi_lower_steps P).getLast? = some true := by
  convert Psi_lower_steps_aux_ends_with_true (Psi_maxima P) 0 _
  · exact Psi_lower_steps_eq_aux P
  · exact List.ne_nil_of_length_pos (Psi_maxima_length P |> fun h ↦ h.symm ▸ hn)

/-- If a polyomino path ends with a North step, the only vertex with y-coordinate
`n` is the endpoint `(m, n)`.
-/
lemma PolyominoPath_last_vertex_y_eq_n_unique (p : PolyominoPath m n) (hn : n > 0)
    (h_last : p.steps.getLast? = some true) (v : ℕ × ℕ) (hv : v ∈ p.vertices) (hy : v.2 = n) :
    v = (m, n) := by
  have h_last_vertex :
    ∀ i, i < p.vertices.length → p.vertices[i]!.2 = n → p.vertices[i]! = (m, n) := by
    intro i hi h_vertex
    have h_last_vertex : i = p.steps.length := by
      have h_last_vertex : (p.steps.take i).count true = n := by
        have h_last_vertex : p.vertices[i]!.2 = (p.steps.take i).count true := by
          convert vertices_get_eq_count p i hi |>.2 using 1
        linarith
      have h_last_vertex : (p.steps.take i).count true + (p.steps.drop i).count true = n := by
        rw [← List.count_append, List.take_append_drop]
        exact p.count_north
      have h_last_vertex :
        ∀ {l : List Bool}, l ≠ [] → l.getLast? = some true → (l.count true = 0) → False := by
        intros l hl hl_last hl_count
        induction l using List.reverseRecOn <;> aesop
      contrapose! h_last_vertex
      use p.steps.drop i
      cases lt_or_gt_of_ne h_last_vertex <;> simp_all +decide [List.getLast?_eq_some_getLast]
      · exact List.getLast_of_mem_getLast? h_last
      · have h_last_vertex : p.vertices.length = p.steps.length + 1 := by
          have h_last_vertex :
            ∀ {l : List Bool}, (PolyominoPath.vertices.aux 0 0 l).length = l.length + 1 := by
            intros l
            induction l <;> simp +decide [*, PolyominoPath.vertices.aux]
            have h_last_vertex :
              ∀ {l : List Bool} {x y : ℕ},
                (PolyominoPath.vertices.aux x y l).length = l.length + 1 := by
              intros l x y
              induction l generalizing x y <;> simp +decide [*, PolyominoPath.vertices.aux]
            exact h_last_vertex
          exact h_last_vertex
        omega
    have h_last_vertex : p.vertices[p.steps.length]! = (p.steps.count false, p.steps.count true) := by
      have h_last_vertex :
        ∀ l : List Bool,
          (PolyominoPath.vertices.aux 0 0 l)[l.length]! = (l.count false, l.count true) := by
        intro l
        have h_last_vertex :
          ∀ (x y : ℕ) (l : List Bool),
            (PolyominoPath.vertices.aux x y l)[l.length]! = (x + l.count false, y + l.count true) := by
          intros x y l
          induction' l with l ih generalizing x y <;> simp_all +decide [PolyominoPath.vertices.aux]
          grind
        simpa using h_last_vertex 0 0 l
      convert h_last_vertex p.steps using 1
    have h_count_false : p.steps.count false = m := by exact p.count_east
    have h_count_true : p.steps.count true = n := by grind
    aesop
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hv
  specialize h_last_vertex i (by omega)
  have : v = p.vertices[↑i]! := by
    rw [← hi]
    simp
  convert h_last_vertex ?_
  convert hy
  simp [this]

/-- The only vertex on the lower path with y-coordinate n is (m,n).
-/
lemma Psi_lower_vertex_y_n (P : NC (N m n) m) [NeZero m] (hn : n > 0) (v : ℕ × ℕ)
    (hv : v ∈ (Psi_lower_path P hn).vertices) (hy : v.2 = n) : v = (m, n) := by
  convert PolyominoPath_last_vertex_y_eq_n_unique _ _ _ _ hv hy
  · assumption
  · convert Psi_lower_steps_ends_with_true P hn using 1

/-- The upper and lower paths do not intersect at intermediate heights.
-/
lemma Psi_no_intersection_intermediate (P : NC (N m n) m) [NeZero m] (hn : n > 0) (v : ℕ × ℕ)
    (hv_upper : v ∈ (Psi_upper_path P).vertices) (hv_lower : v ∈ (Psi_lower_path P hn).vertices)
    (hy_pos : 0 < v.2) (hy_lt : v.2 < n) : False := by
  -- By `Psi_upper_vertices_bound`, `v.1 ≤ Psi_upper_x P v.2`.
  have h_upper : v.1 ≤ Psi_upper_x P v.2 := Psi_upper_vertices_bound P hn v hv_upper hy_lt
  have h_lower : Psi_lower_x P v.2 ≤ v.1 := Psi_lower_vertices_bound P hn v hv_lower
  have h_bounds : 1 ≤ v.2 ∧ v.2 ≤ n :=
    ⟨hy_pos, hy_lt.le⟩
      -- By `Psi_upper_x_lt_Psi_lower_x`, `Psi_upper_x P v.2 < Psi_lower_x P v.2`.
  have h_ineq : Psi_upper_x P v.2 < Psi_lower_x P v.2 := by
    apply_rules [Psi_upper_x_lt_Psi_lower_x]
    exact h_bounds.2
        -- Combining these: `v.1 ≤ Psi_upper_x P v.2 < Psi_lower_x P v.2 ≤ v.1`.
  omega

/-- The y-coordinate of any vertex in a PolyominoPath is at most n.
-/
lemma PolyominoPath_vertices_y_le_n (p : PolyominoPath m n) (v : ℕ × ℕ) (hv : v ∈ p.vertices) :
    v.2 ≤ n := by
  -- The y-coordinate of any vertex in a PolyominoPath is at most n because
      -- the path ends at (m, n) and has n North steps.
  have h_count_north : v.2 ≤ p.steps.count true := by
    -- The y-coordinate of any vertex is the count of true steps in the
          -- prefix leading to that vertex.
    have h_y_eq_count_true :
      ∀ i : ℕ, i < p.vertices.length → (p.vertices[i]!).2 = (p.steps.take i).count true :=
      fun i hi ↦
      (vertices_get_eq_count p i hi).2
        -- Since v is in p.vertices, there exists an i such that v = p.vertices[i]!.
    obtain ⟨i, hi⟩ : ∃ i < p.vertices.length, v = p.vertices[i]! := by
      rw [List.mem_iff_get] at hv
      obtain ⟨i, hi⟩ := hv
      use i
      aesop
    rw [← List.take_append_drop i p.steps, List.count_append]
    aesop
  have h_count_east : p.steps.count false = m := p.count_east
  have h_count_north : p.steps.count true = n := p.count_north
  aesop

/-- Any common vertex of the upper and lower paths must be either (0,0) or (m,n).
-/
lemma Psi_common_vertices_subset (P : NC (N m n) m) [NeZero m] (hn : n > 0) (v : ℕ × ℕ)
    (hv_upper : v ∈ (Psi_upper_path P).vertices) (hv_lower : v ∈ (Psi_lower_path P hn).vertices) :
    v = (0, 0) ∨ v = (m, n) := by
  by_cases hy_zero : v.2 = 0
  by_cases hy_n : v.2 = n
  · grind
  · exact Or.inl <| Psi_upper_vertex_y_zero P hn v hv_upper hy_zero
  · by_cases hy_n : v.2 = n
    · exact Or.inr <| Psi_lower_vertex_y_n P hn v hv_lower hy_n
    · exact False.elim <|
          Psi_no_intersection_intermediate P hn v hv_upper hv_lower (Nat.pos_of_ne_zero hy_zero)
            (lt_of_le_of_ne
              (by linarith [PolyominoPath_vertices_y_le_n (Psi_upper_path P) v hv_upper]) hy_n)

/-- (0,0) is always a vertex of a PolyominoPath.
-/
lemma PolyominoPath_mem_vertices_zero (p : PolyominoPath m n) : (0, 0) ∈ p.vertices := by
  -- By definition of `PolyominoPath.vertices.aux`, the first element of the list is (0, 0).
  have h_vertex_0_0 : ∀ (l : List Bool), (0, 0) ∈ PolyominoPath.vertices.aux 0 0 l := by
    intro l
    induction' l with b l ih
    · native_decide +revert
    · cases b <;> simp_all +decide [PolyominoPath.vertices.aux]
  exact h_vertex_0_0 p.steps

/-- (m,n) is always a vertex of a PolyominoPath.
-/
lemma PolyominoPath_mem_vertices_last (p : PolyominoPath m n) : (m, n) ∈ p.vertices := by
  -- By definition of `PolyominoPath`, the vertices list is constructed by
    -- taking the first `i` steps and counting the East and North steps.
  have h_vertices_last :
    ∀ (l : List Bool), (l.count false, l.count true) ∈ PolyominoPath.vertices.aux 0 0 l := by
    intro l
    induction' l with b l ih
    · native_decide +revert
    · cases b <;> simp_all
      · simp_all [PolyominoPath.vertices.aux]
          -- By definition of `vertices`, we know that
                  -- `(List.count false l + 1, List.count true l)` is in the list of
                  -- vertices of `l` with initial coordinates `(1, 0)`.
        have h_vertices_shift :
          ∀ (x y : ℕ) (l : List Bool),
            (List.count false l + x, List.count true l + y) ∈ PolyominoPath.vertices.aux x y l := by
          intros x y l
          induction' l with b l ih generalizing x y <;>
            simp_all +decide [PolyominoPath.vertices.aux]
          cases b <;> simp_all
          · convert ih (x + 1) y using 1
            ring_nf
          · grind
        exact h_vertices_shift 1 0 l
      · -- By definition of `PolyominoPath.vertices.aux`, the vertices of `true :: l` are the vertices of `l` shifted by `(0, 1)`.
        have h_vertices_shift :
          PolyominoPath.vertices.aux 0 0 (true :: l) =
            (0, 0) :: (PolyominoPath.vertices.aux 0 0 l).map (fun (x, y) ↦ (x, y + 1)) := by
          have h_vertices_shift :
            ∀ (x y : ℕ) (l : List Bool),
              PolyominoPath.vertices.aux x y (true :: l) =
                (x, y) :: (PolyominoPath.vertices.aux x (y + 1) l) :=
            fun x y l ↦ rfl
          convert h_vertices_shift 0 0 l using 1
          have h_vertices_shift :
            ∀ (x y : ℕ) (l : List Bool),
              PolyominoPath.vertices.aux x (y + 1) l =
                (PolyominoPath.vertices.aux x y l).map (fun (x, y) ↦ (x, y + 1)) := by
            intros x y l
            induction' l with b l ih generalizing x y <;>
              simp_all +decide [PolyominoPath.vertices.aux]
            split_ifs <;> simp_all
          rw [h_vertices_shift]
        aesop
  convert h_vertices_last p.steps using 1
  rw [p.count_east, p.count_north]

/-- The vertices of a PolyominoPath are distinct.
-/
lemma PolyominoPath_vertices_nodup (p : PolyominoPath m n) : p.vertices.Nodup := by
  -- By definition of `PolyominoPath.vertices`, the vertices are distinct.
  have h_distinct :
    ∀ i j,
      i < j →
        i < p.vertices.length →
          j < p.vertices.length →
            (p.vertices[i]!).1 + (p.vertices[i]!).2 < (p.vertices[j]!).1 + (p.vertices[j]!).2 := by
    have h_distinct :
      ∀ i j,
        i < j →
          i < p.vertices.length →
            j < p.vertices.length →
              (p.vertices[i]!).1 + (p.vertices[i]!).2 = i ∧
                (p.vertices[j]!).1 + (p.vertices[j]!).2 = j := by
      exact fun i j hij hi hj ↦
        ⟨by simpa using vertex_coord_sum p hi, by simpa using vertex_coord_sum p hj⟩
    exact fun i j hij hi hj ↦ by linarith [h_distinct i j hij hi hj]
  refine' List.nodup_iff_injective_get.mpr _
  intro i j hij
  exact le_antisymm
      (le_of_not_gt fun hi ↦ by
        have := h_distinct _ _ hi (by simp) (by simp)
        aesop)
      (le_of_not_gt fun hj ↦ by
        have := h_distinct _ _ hj (by simp) (by simp)
        aesop)

/-- The elements of the intersection of the vertices of the upper and lower paths
are exactly (0,0) and (m,n).
-/
lemma Psi_intersection_elements (P : NC (N m n) m) [NeZero m] (hn : n > 0) (v : ℕ × ℕ) :
    v ∈ (Psi_upper_path P).vertices ∩ (Psi_lower_path P hn).vertices ↔ v ∈ [(0, 0), (m, n)] := by
  have h_inter :
    ∀ v,
      v ∈ (Psi_upper_path P).vertices ∩ (Psi_lower_path P hn).vertices → v = (0, 0) ∨ v = (m, n) := by
    intros v hv
    apply Psi_common_vertices_subset P hn v (by grind) (by grind)
  have h_mem_vertices :
    (0, 0) ∈ (Psi_upper_path P).vertices ∧
      (m, n) ∈ (Psi_upper_path P).vertices ∧
        (0, 0) ∈ (Psi_lower_path P hn).vertices ∧ (m, n) ∈ (Psi_lower_path P hn).vertices := by
    exact ⟨PolyominoPath_mem_vertices_zero _, PolyominoPath_mem_vertices_last _,
        PolyominoPath_mem_vertices_zero _, PolyominoPath_mem_vertices_last _⟩
  aesop

/-- Filtering a nodup list starting with `a` and ending with `b` (`a ≠ b`) for
elements equal to `a` or `b` results in `[a, b]`.
-/
lemma filter_eq_endpoints {α} [DecidableEq α] (l : List α) (a b : α) (h_nodup : l.Nodup)
    (h_head : l.head? = some a) (h_last : l.getLast? = some b) (h_ne : a ≠ b) :
    l.filter (fun x ↦ x = a ∨ x = b) = [a, b] := by
  -- Since `l` is nodup and starts with `a`, `a` appears only at the beginning.
  have h_a : List.filter (fun x ↦ x = a) l = [a] := by
    have h_a : l.count a = 1 := by
      exact List.count_eq_one_of_mem h_nodup (List.mem_of_mem_head? h_head)
    generalize_proofs at *
    rw [List.filter_eq]
    aesop
  have h_b : List.filter (fun x ↦ x = b) l = [b] := by
    -- Since `l` is nodup and ends with `b`, `b` appears exactly once in `l`.
    have h_b_in_l : b ∈ l := List.mem_of_mem_getLast? h_last
    have h_b_unique : ∀ x ∈ l, x = b → x = b := fun x hx hx' ↦ hx'
    have h_b_count : List.count b l = 1 :=
      le_antisymm (List.nodup_iff_count_le_one.mp h_nodup b) (List.count_pos_iff.mpr h_b_in_l)
    have h_b_filter : List.filter (fun x ↦ x = b) l = List.replicate (List.count b l) b :=
      List.filter_beq b
    rw [h_b_filter, h_b_count, List.replicate_one]
  have h_filter :
    List.filter (fun x ↦ decide (x = a ∨ x = b)) l =
      List.filter (fun x ↦ decide (x = a)) l ++ List.filter (fun x ↦ decide (x = b)) l := by
    rw [List.filter_eq_foldr, List.filter_eq_foldr, List.filter_eq_foldr]
    induction l <;> simp +decide [*]
    by_cases ha : ‹α› = a <;> by_cases hb : ‹α› = b <;> simp +decide [ha, hb]
    · aesop
    · induction ‹List α› <;> simp +decide [*]
      by_cases ha : ‹α› = a <;> by_cases hb : ‹α› = b <;> simp +decide [ha, hb]
      · aesop
      · simp_all +decide [List.nodup_cons]
      · simp_all +decide [List.nodup_cons]
        induction ‹List α› <;> simp +decide [*]
        simp_all +decide [List.getLast?]
      · grind
    · cases h_head
      aesop
    · cases ‹List α› <;> aesop
  rw [h_filter, h_a, h_b, List.singleton_append]

/-- The intersection of the vertices of the upper and lower paths of the
reconstructed polyomino `Psi(P)` consists exactly of the endpoints `(0,0)` and
`(m,n)`.
-/
lemma Psi_touch_only_at_ends (P : NC (N m n) m) [NeZero m] (hn : n > 0) :
    (Psi_upper_path P).vertices ∩ (Psi_lower_path P hn).vertices = [(0, 0), (m, n)] := by
  have h_filter :
    ∀ (L : List (ℕ × ℕ)),
      L.Nodup →
        L.head? = some (0, 0) →
          L.getLast? = some (m, n) →
            L.filter (fun v ↦ v = (0, 0) ∨ v = (m, n)) = [(0, 0), (m, n)] := by
    intros L hL hL_head hL_last
    apply filter_eq_endpoints L (0, 0) (m, n) hL hL_head hL_last
    aesop
  convert h_filter _ _ _ _ using 1
  convert Set.ext _
  rotate_left
  exact ℕ × ℕ
  exact {v | v ∈ (Psi_upper_path P).vertices ∩ (Psi_lower_path P hn).vertices}
  exact {(0, 0), (m, n)}
  rotate_left
  exact (Psi_upper_path P).vertices
  · exact PolyominoPath_vertices_nodup (Psi_upper_path P)
  · -- The vertices of the upper path start at (0,0), so the head? is some (0,0).
    have h_head : (Psi_upper_path P).vertices.head? = some (0, 0) := by
      have h_vertices :
        (Psi_upper_path P).vertices = PolyominoPath.vertices.aux 0 0 (Psi_upper_steps P) := by rfl
      cases h : Psi_upper_steps P <;> aesop
    exact h_head
  · have h_last_vertex :
      ∀ (l : List Bool),
        l.count false = m →
          l.count true = n → (PolyominoPath.vertices.aux 0 0 l).getLast? = some (m, n) := by
      intros l hl_false hl_true
      have h_last_vertex :
        ∀ (x y : ℕ) (l : List Bool),
          (PolyominoPath.vertices.aux x y l).getLast? =
            some (x + l.count false, y + l.count true) := by
        intros x y l
        induction' l with b l ih generalizing x y <;> simp_all +decide [PolyominoPath.vertices.aux]
        cases b <;> simp_all +decide [List.count]
        · grind
        · grind
      aesop
    convert h_last_vertex _ _ _
    · exact (Psi_upper_path P).count_east
    · exact (Psi_upper_path P).count_north
  · constructor <;> intro h <;> ext v <;> simp_all +decide [Set.ext_iff]
    · rintro (rfl | rfl) <;> [exact PolyominoPath_mem_vertices_zero _;
        exact PolyominoPath_mem_vertices_last _]
    · rw [List.filter_congr]
      rotate_right
      use fun x ↦ x ∈ (Psi_lower_path P hn).vertices
      · rw [List.inter_def]
        simp
      · grind
  · convert Psi_intersection_elements P hn using 1
    simp [List.mem_cons]

lemma get_verticals_Psi_lower_steps_aux_get_general (l : List ℕ) (prev : ℕ) (k : ℕ)
    (hk : k < l.length) (h_sorted : l.Pairwise (· < ·)) (h_pos : ∀ x ∈ l, x > 0)
    (h_prev : prev = 0 ∨ (l ≠ [] ∧ prev < l.head!)) :
    (get_verticals_list (Psi_lower_steps_aux l prev))[k]! =
      l[k]! - k - (if prev == 0 then 0 else prev + 1) := by
  induction' l with hd tl IH generalizing prev k <;> simp +arith +decide [*] at *
  rcases k with (_ | k) <;> simp_all +decide [get_verticals_Psi_lower_steps_aux_cons_correct]
  · split_ifs <;> omega
  · rcases tl with _ | ⟨head, tail⟩ <;> simp_all +decide [Nat.sub_sub]
    convert congr_arg (fun x ↦ x + (if prev = 0 then hd else hd - (prev + 1)))
        (IH hd k hk (by
            cases h_sorted
            aesop)) using 1
    · cases h : (get_verticals_list (Psi_lower_steps_aux (‹_› :: ‹_›) hd))[k]? <;> simp +decide
      contrapose! h
      rw [get_verticals_Psi_lower_steps_aux_cons_correct]
      simp +decide [*]
      convert hk using 1
      have h_length :
        ∀ (l : List ℕ) (prev : ℕ),
          (get_verticals_list (Psi_lower_steps_aux l prev)).length = l.length := by
        intros l prev
        induction' l with hd tl IH generalizing prev <;>
          simp_all +decide [get_verticals_Psi_lower_steps_aux_cons_correct]
        rfl
      exact h_length _ _
    · split_ifs <;> simp_all +decide
      · rw [tsub_add_eq_add_tsub]
        · omega
        · induction' k with k ih
          · simp +arith +decide
            have h_sorted_all : List.Pairwise (· < ·) (hd :: head :: tail) := by simp_all +decide
            exact Nat.succ_le_of_lt
                (by simpa using ((List.pairwise_cons.mp h_sorted_all).1 head (by simp)))
          · simp +arith +decide
            have h_sorted_all : List.Pairwise (· < ·) (hd :: head :: tail) := by simp_all +decide
            have := List.pairwise_iff_get.mp h_sorted_all
            specialize this
                ⟨k + 1, by
                  simp +arith +decide
                  linarith⟩
                ⟨k + 2, by
                  simp +arith +decide
                  linarith⟩
            simp_all +arith +decide
            grind
      · rw [tsub_add_eq_add_tsub]
        · omega
        · induction' k with k ih
          · have h_sorted_all : List.Pairwise (· < ·) (hd :: head :: tail) := by simp_all +decide
            exact Nat.succ_le_of_lt
                (by simpa using ((List.pairwise_cons.mp h_sorted_all).1 head (by simp)))
          · have h_sorted_all : List.Pairwise (· < ·) (hd :: head :: tail) := by simp_all +decide
            have := List.pairwise_iff_get.mp h_sorted_all
            specialize this ⟨k + 1, by grind⟩ ⟨k + 2, by grind⟩
            simp_all +decide
            generalize_proofs at *
            grind

lemma Psi_lower_get_verticals_eq (P : NC (N m n) m) [NeZero m] (hn : n > 0) (k : ℕ) (hk : k < n) :
    (Psi_lower_path P hn).get_verticals[k]! = Psi_lower_x P (k + 1) := by
  convert get_verticals_Psi_lower_steps_aux_get_general _ _ _ _ _ _ _ using 1
  rw [Psi_lower_path, PolyominoPath_get_verticals_eq_list]
  field_simp
  rw [Psi_lower_steps_eq_aux]
  · unfold Psi_lower_x Psi_maxima
    aesop
  · rw [Psi_maxima]
    have h_sorted_blocks_length : (P.sorted_blocks).length = n := sorted_blocks_length P
    aesop
  · exact Psi_maxima_strict_sorted P
  · exact fun x a ↦ Psi_maxima_pos P x a
  · exact Or.inl rfl

/-- The x-coordinate of the `k`-th vertical step of the upper path is less than or
equal to the x-coordinate of the `k`-th vertical step of the lower path.
-/
lemma Psi_upper_vertical_le_lower_vertical (P : NC (N m n) m) [NeZero m] (k : ℕ) (hk : k < n) :
    Psi_upper_x P k ≤ Psi_lower_x P (k + 1) := by
  have h_sum_card_le_max :
    (P.sorted_blocks.take (k + 1)).foldl (fun acc B ↦ acc + B.card) 0 ≤
      (P.sorted_blocks[k]!).max' (by
          have h_card_pos : ∀ B ∈ P.sorted_blocks, 0 < B.card := by
            intro B hB
            have h_card_pos : 0 < B.card := by
              have h_card_pos : ∀ B ∈ P.FP.parts, 0 < B.card := by
                exact fun B hB ↦
                  Finset.card_pos.mpr <|
                    Finset.nonempty_of_ne_empty <| by
                      rintro rfl
                      exact absurd hB <| by simp
              apply h_card_pos
              exact (Finset.mem_sort blockRel).mp hB
            exact h_card_pos
          generalize_proofs at *
          have h_card_pos : P.sorted_blocks.length = n := by exact sorted_blocks_length P
          generalize_proofs at *
          aesop) := by
    convert sum_card_le_max_of_sorted_blocks P k (by linarith) using 1
    unfold block_max
    grind
  generalize_proofs at *
  have h_card_pos : (P.sorted_blocks[k]!).card ≥ 1 := Finset.card_pos.mpr ‹_›
  unfold Psi_upper_x Psi_lower_x
  simp_all +decide [List.take_add_one]
  split_ifs at * <;> simp_all +decide [block_max]
  grind

/-- The area under the upper path is greater than or equal to the area under the
lower path in the reconstructed polyomino.
-/
lemma Psi_upper_above_lower (P : NC (N m n) m) [NeZero m] (hn : n > 0) :
    (Psi_upper_path P).areaUnder ≥ (Psi_lower_path P hn).areaUnder := by
  -- By Lemma `areaUnder_eq_m_n_sub_sum_verticals`, we have
      -- `upper.areaUnder = m * n - sum_upper_verticals` and
      -- `lower.areaUnder = m * n - sum_lower_verticals`.
  have h_area_eq :
    (Psi_upper_path P).areaUnder + (Psi_upper_path P).get_verticals.sum = m * n ∧
      (Psi_lower_path P hn).areaUnder + (Psi_lower_path P hn).get_verticals.sum = m * n := by
    exact ⟨areaUnder_eq_m_n_sub_sum_verticals _, areaUnder_eq_m_n_sub_sum_verticals _⟩
        -- By Lemma `Psi_upper_vertical_le_lower_vertical`, we have
            -- `upper_verticals[k] ≤ lower_verticals[k]` for all `k`.
  have h_vertical_le :
    ∀ k < n, (Psi_upper_path P).get_verticals[k]! ≤ (Psi_lower_path P hn).get_verticals[k]! := by
    intro k hk
    rw [Psi_upper_get_verticals_eq P k hk, Psi_lower_get_verticals_eq P hn k hk]
    exact Psi_upper_vertical_le_lower_vertical P k hk
  have h_vertical_len :
    (Psi_upper_path P).get_verticals.length = n ∧ (Psi_lower_path P hn).get_verticals.length = n := by
    have h_vertical_len : ∀ p : PolyominoPath m n, p.get_verticals.length = p.steps.count true := by
      intros p
      have h_vertical_len : ∀ (l : List Bool), (get_verticals_list l).length = l.count true := by
        intros l
        induction' l with b l ih
        · rfl
        · cases b <;> simp +decide [*, get_verticals_list]
      convert h_vertical_len p.steps using 1
      rw [PolyominoPath_get_verticals_eq_list]
    simp_all +decide [Psi_upper_path, Psi_lower_path]
    grind
      -- By Lemma `List.sum_le_sum`, we have `sum_upper_verticals ≤ sum_lower_verticals`.
  have h_sum_vertical_le :
    (Psi_upper_path P).get_verticals.sum ≤ (Psi_lower_path P hn).get_verticals.sum := by
    have h_sum_vertical_le :
      ∀ {l1 l2 : List ℕ},
        l1.length = n → l2.length = n → (∀ k < n, l1[k]! ≤ l2[k]!) → l1.sum ≤ l2.sum := by
      intros l1 l2 hl1 hl2 h_le
      exact (by
          have h_sum_vertical_le :
            List.sum l1 = List.sum (List.map (fun k ↦ l1[k]!) (List.range n)) ∧
              List.sum l2 = List.sum (List.map (fun k ↦ l2[k]!) (List.range n)) := by
            have h_sum_vertical_le :
              ∀ {l : List ℕ},
                l.length = n → List.sum l = List.sum (List.map (fun k ↦ l[k]!) (List.range n)) := by
              intros l hl
              rw [← hl]
              congr
              refine' List.ext_get _ _ <;> aesop
            exact ⟨h_sum_vertical_le hl1, h_sum_vertical_le hl2⟩
          exact h_sum_vertical_le.left.symm ▸
              h_sum_vertical_le.right.symm ▸
                List.sum_le_sum fun i hi ↦ h_le i <| List.mem_range.mp hi)
    exact h_sum_vertical_le h_vertical_len.1 h_vertical_len.2 h_vertical_le
  linarith

/-- **Backward direction** of the bijection from `NC (N m n) m` to `Polyomino m n`.
    Requires only `[NeZero m]`; the `n = 0` edge case is handled explicitly. -/
def Psi (P : NC (N m n) m) [NeZero m] : Polyomino m n :=
  if hn : 0 < n then
    { upper := Psi_upper_path P
      lower := Psi_lower_path P hn
      touch_only_at_ends := Psi_touch_only_at_ends P hn
      upper_above_lower := Psi_upper_above_lower P hn }
  else by
    have hn0 : n = 0 := by omega
    subst hn0
    have hm1 : m = 1 := NC_m_eq_one_of_n_zero P
    subst hm1
    exact Polyomino_trivial_1_0

/-- When `0 < n`, `(Psi P).upper = Psi_upper_path P`. -/
lemma Psi_upper_eq (P : NC (N m n) m) [NeZero m] (hn : 0 < n) : (Psi P).upper = Psi_upper_path P :=
  by simp only [Psi, dif_pos hn]

/-- When `0 < n`, `(Psi P).lower = Psi_lower_path P hn`. -/
lemma Psi_lower_eq (P : NC (N m n) m) [NeZero m] (hn : 0 < n) :
    (Psi P).lower = Psi_lower_path P hn := by simp only [Psi, dif_pos hn]

lemma Psi_upper_steps_eq (P : NC (N m n) m) :
    Psi_upper_steps P = blocks_to_steps_main P.sorted_blocks ++ [false] := by rfl

/-- The length of Phi_blocks_list is n.
-/
lemma Phi_blocks_list_length (P : Polyomino m n) : (Phi_blocks_list P).length = n := by
  simp [Phi_blocks_list]

/-- The eligible set for height h is {1, ..., green_count(h)}.
-/
lemma eligible_set_eq_range (green : List (ℕ × ℕ)) (h : ℕ)
    (h_sorted : green.Pairwise (fun a b ↦ a.2 ≤ b.2)) :
    eligible_set green h = (List.range ((green.countP (fun c ↦ c.2 ≤ h)) + 1)).tail := by
  induction' green using List.reverseRecOn with green c ih generalizing h <;>
    simp_all +decide [eligible_set]
  simp_all +decide [List.range_succ]
  split_ifs <;> simp_all +decide [List.countP_eq_length_filter]
  · convert congr_arg (· ++ [green.length + 1]) (ih h _) using 1
    · rw [List.filterMap_congr]
      grind
    · simp +arith +decide [List.range'_concat]
      intro a b hab
      have := List.pairwise_append.mp h_sorted
      simp_all +decide
      linarith [this.2 _ _ hab]
    · exact h_sorted.sublist (List.sublist_append_left _ _)
  · convert ih h (h_sorted.sublist <| List.sublist_append_left _ _) using 1
    refine' List.filterMap_congr fun i hi ↦ _
    rw [List.getElem?_append]
    aesop

lemma sorted_of_filter_map {α β : Type*} [LinearOrder α] [DecidableEq β] [Inhabited α] [Inhabited β]
    (l : List (α × β))
    (h : ∀ i j, i < j → i < l.length → j < l.length → (l[i]!).2 = (l[j]!).2 → (l[i]!).1 > (l[j]!).1)
    (r : β) : ((l.filter (fun x ↦ x.2 = r)).map Prod.fst).Pairwise (· > ·) := by
  refine' List.pairwise_map.mpr _
  rw [List.pairwise_filter]
  rw [List.pairwise_iff_get]
  aesop

lemma Phi_blocks_list_decreasing (P : Polyomino m n) (hn : n > 0) (r : ℕ) (hr : r < n) :
    ((Phi_blocks_list P)[r]!).Pairwise (· > ·) := by
  convert sorted_of_filter_map _ _ _
  any_goals exact ℕ
  any_goals try infer_instance
  rw [Phi_blocks_list]
  rotate_left
  exact (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).zip
      (List.map Prod.snd (black_cell_locations P.upper))
  rotate_left
  exact r
  · grind
  · intro i j hij hi hj h
    have :=
      compute_black_labels_decreasing_in_row (green_cells P.lower) (black_cell_locations P.upper)
        (by exact hall_condition_of_polyomino P) i j hij (by grind) (by grind)
    aesop

lemma block_max_eq_head_of_sorted_decreasing (l : List ℕ) (h_sorted : l.Pairwise (· > ·))
    (h_ne : l ≠ []) : block_max l.toFinset = l.head h_ne := by
  unfold block_max
  induction l <;> simp_all +decide [Finset.max']
  · contradiction
  · refine' le_antisymm _ _ <;> simp_all +decide
    exact fun x hx ↦ le_of_lt (h_sorted.1 x hx)

lemma Phi_blocks_first_idx_valid (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ) (hr : r < n) :
    let black_locs := black_cell_locations P.upper
    let rows := black_locs.map Prod.snd
    (rows.findIdx (· = r)) < black_locs.length := by
  have := Phi_blocks_row_nonempty P hn r hr
  obtain ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp this
  rw [List.mem_filter] at hx
  rw [List.mem_iff_get] at hx
  grind

/-- The index found in a zipped list based on the second component is the same as
the index found in the second list.
-/
lemma findIdx_zip_eq {α β} [DecidableEq β] (l1 : List α) (l2 : List β) (p : β → Bool)
    (h_len : l1.length = l2.length) : (l1.zip l2).findIdx (fun x ↦ p x.2) = l2.findIdx p := by
  induction' l1 with a l1 ih generalizing l2 <;> induction' l2 with b l2 ih' <;>
    simp_all +decide [List.zip, List.findIdx]
  · rfl
  · simp +decide [List.findIdx.go]
    congr! 2
    refine' funext fun x ↦ _
    induction' l1 with a l1 ih generalizing l2 x <;> induction' l2 with b l2 ih' <;>
      simp_all +decide [List.zipWith, List.findIdx.go]

/-- The head of the filtered and mapped list corresponds to the element at the
found index.
-/
lemma head_filter_map_fst_eq_fst_get_findIdx {α β} [DecidableEq β] [Inhabited α] [Inhabited β]
    (l : List (α × β)) (r : β) (h : ∃ x ∈ l, x.2 = r) :
    ((l.filter (fun x ↦ x.2 = r)).map Prod.fst).head? = some (l[l.findIdx (fun x ↦ x.2 = r)]!).1 := by
  induction' l with hd tl ih generalizing r
  aesop
  by_cases h' : hd.2 = r <;> simp_all +decide [List.findIdx_cons]
  grind

/-- The length of the computed black labels is equal to the number of black cells.
-/
lemma compute_black_labels_length_eq (P : Polyomino m n) :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).length =
      (black_cell_locations P.upper).length := by
  apply compute_black_labels_length_eq_of_hall
  exact hall_condition_of_polyomino P

/-- The first component of the i-th element of a zipped list is the i-th element of
the first list.
-/
lemma zip_get_fst {α β} [Inhabited α] [Inhabited β] (l1 : List α) (l2 : List β) (i : ℕ)
    (h : i < l1.length) (h_len : l1.length = l2.length) : ((l1.zip l2)[i]!).1 = l1[i]! := by grind

/-- The head of the block corresponding to row r is the label of the first black
cell in that row.
-/
lemma Phi_blocks_head_eq_first_label (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ)
    (hr : r < n) :
    let black_locs := black_cell_locations P.upper
    let labels := compute_black_labels (green_cells P.lower) black_locs
    let rows := black_locs.map Prod.snd
    let first_idx := (rows.findIdx (· = r))
    ((Phi_blocks_list P)[r]!).head? = some (labels[first_idx]!) := by
  have h_first_idx :
    let black_locs := black_cell_locations P.upper;
    let rows := black_locs.map Prod.snd;
    (rows.findIdx (· = r)) < black_locs.length :=
    by apply Phi_blocks_first_idx_valid P hn r hr
  have h_head_eq :
    let black_locs := black_cell_locations P.upper;
    let labels := compute_black_labels (green_cells P.lower) black_locs;
    let rows := black_locs.map Prod.snd;
    let zipped := List.zip labels rows;
    let block := ((zipped.filter (fun x ↦ x.2 = r)).map Prod.fst);
    block.head? = some (labels[(rows.findIdx (· = r))]!) := by
    have h_head_eq :
      let black_locs := black_cell_locations P.upper;
      let rows := black_locs.map Prod.snd;
      let zipped := List.zip (compute_black_labels (green_cells P.lower) black_locs) rows;
      ∃ x ∈ zipped, x.2 = r := by
      have h_exists : r ∈ (black_cell_locations P.upper).map Prod.snd := by grind
      rw [List.mem_map] at h_exists
      obtain ⟨x, hx, rfl⟩ := h_exists
      simp_all +decide [List.mem_iff_get]
      exact ⟨⟨hx.choose, by
            have := compute_black_labels_length_eq P
            simp_all +decide⟩,
          by simpa using congr_arg Prod.snd hx.choose_spec⟩
    convert head_filter_map_fst_eq_fst_get_findIdx _ _ h_head_eq using 1
    rw [show
        List.findIdx (fun x ↦ decide (x.2 = r))
            (List.zip (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))
              (List.map Prod.snd (black_cell_locations P.upper))) =
          List.findIdx (fun x ↦ decide (x = r)) (List.map Prod.snd (black_cell_locations P.upper))
        from ?_]
    · rw [zip_get_fst]
      · convert h_first_idx using 1
        exact compute_black_labels_length_eq P
      · simp +zetaDelta at *
        exact compute_black_labels_length_eq P
    · convert findIdx_zip_eq _ _ _ _
      · rfl
      · infer_instance
      · rw [compute_black_labels_length_eq P, List.length_map]
  unfold Phi_blocks_list at *
  aesop

lemma Phi_blocks_max_eq_first_label (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ)
    (hr : r < n) :
    let black_locs := black_cell_locations P.upper
    let labels := compute_black_labels (green_cells P.lower) black_locs
    let rows := black_locs.map Prod.snd
    let first_idx := (rows.findIdx (· = r))
    first_idx < black_locs.length ∧
      block_max ((Phi_blocks_list P)[r]!.toFinset) = labels[first_idx]! := by
  refine' ⟨_, _⟩
  · convert Phi_blocks_first_idx_valid P hn r hr using 1
  · have := Phi_blocks_head_eq_first_label P hn r hr
    convert block_max_eq_head_of_sorted_decreasing _ _ _
    convert this.symm
    all_goals norm_cast
    rw [← Option.some_inj]
    rw [List.head?_eq_some_head]
    · exact Phi_blocks_list_decreasing P hn r hr
    · aesop

/-- The maximum element of the block corresponding to row r is the label of the
first black cell in that row.
-/
lemma Phi_blocks_max_eq_first_label_proven (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ)
    (hr : r < n) :
    let black_locs := black_cell_locations P.upper
    let labels := compute_black_labels (green_cells P.lower) black_locs
    let rows := black_locs.map Prod.snd
    let first_idx := (rows.findIdx (· = r))
    first_idx < black_locs.length ∧
      block_max ((Phi_blocks_list P)[r]!.toFinset) = labels[first_idx]! :=
  by convert Phi_blocks_max_eq_first_label P hn r hr using 1


lemma green_count_eq_countP_indices (L : PolyominoPath m n) (k : ℕ) :
    green_count L k = (List.range (N m n)).countP (fun i ↦ (L.vertices[i + 1]!).2 ≤ k) := by
  -- The count of elements in stepEndpoints that satisfy the condition is the same as the count of elements in the range from 0 to N m n minus one that satisfy the condition.
  have h_count_eq :
    (List.countP (fun r ↦ r.2 ≤ k) (L.vertices.tail.take (N m n) |>.map (fun r ↦ (r.1, r.2))) : ℕ) =
      (List.countP (fun i ↦ (L.vertices[i + 1]!.2 ≤ k)) (List.range (N m n)) : ℕ) := by
    have h_count_eq :
      ∀ {l : List (ℕ × ℕ)},
        List.countP (fun r ↦ r.2 ≤ k) l =
          List.countP (fun i ↦ (l[i]!).2 ≤ k) (List.range l.length) := by
      intro l
      induction l <;> simp_all +decide [List.range_succ_eq_map]
      simp_all +decide [List.countP_cons]
      exact rfl
    rw [h_count_eq]
    simp +arith
    rw [min_eq_left]
    · rw [List.countP_congr]
      intro x hx
      rw [List.getElem?_take]
      aesop
    · have h_vertices_length : L.vertices.length = m + n + 1 := vertices_length L
      exact h_vertices_length.symm ▸
          Nat.le_sub_one_of_lt (by
              unfold N
              simp +arith +decide)
  unfold green_count green_cells
  aesop

def Phi_blocks_finsets (P : Polyomino m n) : List (Finset ℕ) :=
  (Phi_blocks_list P).map List.toFinset

/-- A list starting at 0 and ending at n with step size 0 or 1 contains all numbers up to n.
-/
lemma list_surjective_of_step_one_zero (l : List ℕ) (n : ℕ) (h_len : l.length > 0)
    (h_start : l.head! = 0) (h_end : l.getLast! = n)
    (h_step : ∀ i < l.length - 1, l[i + 1]! = l[i]! ∨ l[i + 1]! = l[i]! + 1) : ∀ y ≤ n, y ∈ l := by
  intro y hy
  by_cases hy_lt : y < n
  · have h_ind : ∀ j < l.length, l[j]! > y → ∃ i < j, l[i]! = y := by
      intro j hj hj_gt_y
      induction' j with j ih
      · cases l <;> aesop
      · grind
    grind
  · grind

/-- The first y-coordinate is 0.
-/
lemma y_coords_head (p : PolyominoPath m n) : p.y_coords.head! = 0 := by
  have h_head : p.vertices.head! = (0, 0) := by
    unfold PolyominoPath.vertices
    induction p.steps <;> aesop
  simp_all +decide [PolyominoPath.y_coords]
  cases h : p.vertices <;> aesop

/-- The last vertex of a PolyominoPath is (m, n).
-/
lemma vertices_last_eq_mn (p : PolyominoPath m n) : p.vertices.getLast! = (m, n) := by
  -- The vertices list is built by folding over the steps, starting from (0,0). Each step adds either (0,1) for a North step or (1,0) for an East step. Since there are n North steps and m East steps, the final vertex should be (m, n).
  have h_vertices :
    p.vertices =
      List.foldl
        (fun vertices step ↦ vertices ++ [(vertices.getLast! + if step then (0, 1) else (1, 0))])
        [(0, 0)] p.steps := by
    unfold PolyominoPath.vertices
    induction p.steps <;>
      simp_all +decide [PolyominoPath.vertices.aux]
        -- By definition of `PolyominoPath.vertices.aux`, we can split the list into the first step and the rest.
    have h_split :
      ∀ (x y : ℕ) (steps : List Bool),
        PolyominoPath.vertices.aux x y steps =
          (List.foldl
            (fun vertices step ↦
              vertices ++ [vertices.getLast?.getD default + if step = true then (0, 1) else (1, 0)])
            [(x, y)] steps) := by
      intros x y steps
      induction' steps with step steps ih generalizing x y <;>
        simp_all +decide [PolyominoPath.vertices.aux]
      induction' steps using List.reverseRecOn with step steps ih
      · cases step <;> simp
      · induction' (step ++ [steps]) using List.reverseRecOn with step steps ih <;> simp_all
        · split_ifs <;> simp [*]
        · simp_all [← ih]
          induction' step using List.reverseRecOn with step steps ih <;>
            simp_all +decide [List.foldl]
          grind
    convert congr_arg (fun l ↦ (0, 0) :: l) (h_split _ _ _) using 1
    induction' ‹List Bool› using List.reverseRecOn with _ _ ih <;> simp +decide [*]
    · aesop
    · induction' ‹List Bool› using List.reverseRecOn with _ _ ih <;> simp +decide [*]
      simp +decide [List.getLast?]
        -- By definition of `PolyominoPath`, we know that `p.steps` contains exactly `m` `false` elements (EAST steps) and `n` `true` elements (NORTH steps).
  have h_count_false : p.steps.count false = m := p.count_east
  have h_count_true : p.steps.count true = n := p.count_north
  have h_last_vertex :
    ∀ (steps : List Bool),
      List.count false steps = m →
        List.count true steps = n →
          (List.foldl
                (fun vertices step ↦
                  vertices ++ [(vertices.getLast! + if step then (0, 1) else (1, 0))])
                [(0, 0)] steps).getLast! =
            (m, n) := by
    intros steps h_count_false h_count_true
    have h_last_vertex :
      ∀ (steps : List Bool),
        (List.foldl
              (fun vertices step ↦
                vertices ++ [(vertices.getLast! + if step then (0, 1) else (1, 0))])
              [(0, 0)] steps).getLast! =
          (List.count false steps, List.count true steps) := by
      intro steps
      induction' steps using List.reverseRecOn with steps ih <;> aesop
    rw [h_last_vertex, h_count_false, h_count_true]
  grind

/-- The y-coordinates of a PolyominoPath cover the range 0 to n.
-/
lemma y_coords_surjective (p : PolyominoPath m n) : ∀ y ≤ n, y ∈ p.y_coords := by
  -- By Lemma 25, the y-coordinates of a PolyominoPath cover the range 0 to n.
  have : ∀ y ≤ n, y ∈ p.y_coords := by
    have h_sorted : p.y_coords.Pairwise (· ≤ ·) := by
      -- The y-coordinates of the vertices of a PolyominoPath are equal to the y-coordinates of the corresponding path steps.
      have h_y_coords_eq_path_steps : p.y_coords = (List.map (fun v ↦ v.2) p.vertices) := rfl
      exact PolyominoPath.y_coords_mono p
    have h_step :
      ∀ i < p.y_coords.length - 1,
        p.y_coords[i + 1]! = p.y_coords[i]! ∨ p.y_coords[i + 1]! = p.y_coords[i]! + 1 := by
      intro i hi
      have h_ylen : p.y_coords.length = m + n + 1 := by
        simp [PolyominoPath.y_coords, vertices_length]
      have hk : i < m + n := by omega
      have h_map_snd : ∀ (j : ℕ), (List.map Prod.snd p.vertices)[j]! = p.vertices[j]!.2 := by
        intro j
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_map]
        cases p.vertices[j]? <;> simp [default]
      simp only [PolyominoPath.y_coords, h_map_snd]
      exact PolyominoPath.y_coords_step p hk
    have h_head : p.y_coords.head! = 0 := by convert y_coords_head p
    have h_last : p.y_coords.getLast! = n := by
      have h_last : p.y_coords.getLast! = p.vertices.getLast!.2 := by
        have h_last :
          ∀ (l : List (ℕ × ℕ)), l ≠ [] → (List.map Prod.snd l).getLast! = l.getLast!.2 := by
          intro l hl
          induction l using List.reverseRecOn <;> aesop
        convert h_last _ _
        exact List.ne_nil_of_mem (PolyominoPath_mem_vertices_zero p)
      convert congr_arg Prod.snd (vertices_last_eq_mn p) using 1
        -- By Lemma 25, the y-coordinates of a PolyominoPath cover the range 0 to n. Hence, we can apply the lemma.
    apply list_surjective_of_step_one_zero p.y_coords n (by
          have h_len : p.y_coords.length = p.vertices.length := by
            unfold PolyominoPath.y_coords
            aesop
          have h_vertices_length : p.vertices.length = m + n + 1 := vertices_length p
          grind)
        h_head h_last h_step
  exact this

/-- If a vertex is in the path but is not the start or end, it is in the step endpoints.
-/
lemma mem_stepEndpoints_of_mem_vertices (p : PolyominoPath m n) [NeZero m] (hn : n > 0) (v : ℕ × ℕ)
    (hv : v ∈ p.vertices) (h_ne_head : v ≠ p.vertices.head!) (h_ne_last : v ≠ p.vertices.getLast!) :
    v ∈ p.stepEndpoints := by
  have h_stepEndpoints :
    p.vertices = p.vertices.head! :: p.stepEndpoints ++ [p.vertices.getLast!] :=
    vertices_eq_cons_append p hn
  grind +ring

/-- The step endpoints of the lower path cover all intermediate heights 0 < y < n.
-/
lemma lower_stepEndpoints_covers_intermediate (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    ∀ y, 0 < y → y < n → y ∈ (P.lower.stepEndpoints).map Prod.snd := by
  intro y hy₁ hy₂
  obtain ⟨v, hv⟩ : ∃ v ∈ P.lower.vertices, v.2 = y := by
    have := y_coords_surjective P.lower
    specialize this y hy₂.le
    unfold PolyominoPath.y_coords at this
    aesop
      -- Since `v` is not the start or end, it must be in `stepEndpoints`.
  have h_mem_stepEndpoints : v ∈ P.lower.vertices ∧ v ≠ (0, 0) ∧ v ≠ (m, n) := by grind
  have h_mem_stepEndpoints : v ∈ P.lower.stepEndpoints := by
    convert mem_stepEndpoints_of_mem_vertices P.lower hn v h_mem_stepEndpoints.1 _ _
    · convert h_mem_stepEndpoints.2.1 using 1
      have h_vertices_head : ∀ p : PolyominoPath m n, p.vertices.head! = (0, 0) := by
        intro p
        exact (by
            simp [PolyominoPath.vertices]
            induction p.steps <;> simp +decide [PolyominoPath.vertices.aux])
      exact h_vertices_head _
    · convert h_mem_stepEndpoints.2.2 using 1
      convert vertices_last_eq_mn P.lower
  grind

/-- The green count is strictly increasing for heights up to n-1.
-/
lemma green_count_strict_mono (P : Polyomino m n) [NeZero m] (hn : n > 0) (h : ℕ) (hh : h < n - 1) :
    green_count P.lower h < green_count P.lower (h + 1) := by
  -- By `lower_stepEndpoints_covers_intermediate`, there exists a step endpoint with height exactly `h + 1`.
  obtain ⟨p, hp⟩ : ∃ p ∈ P.lower.stepEndpoints, p.2 = h + 1 := by
    have := lower_stepEndpoints_covers_intermediate P hn (h + 1) (by linarith) (by omega)
    aesop
  have h_count :
    green_count P.lower (h + 1) =
      green_count P.lower h + (P.lower.stepEndpoints.filter (fun x ↦ x.2 = h + 1)).length := by
    have h_filter :
      ∀ k,
        green_count P.lower k =
          (List.range (N m n)).countP (fun i ↦ (P.lower.vertices[i + 1]!).2 ≤ k) :=
      fun k ↦ green_count_eq_countP_indices P.lower k
    have h_filter :
      green_count P.lower (h + 1) =
        green_count P.lower h +
          (List.range (N m n)).countP (fun i ↦ (P.lower.vertices[i + 1]!).2 = h + 1) := by
      rw [h_filter, h_filter]
      induction' (List.range (N m n)) using List.reverseRecOn with l ih <;>
        simp_all +decide [List.countP_cons]
      grind
    have h_filter :
      ∀ i < N m n, (P.lower.vertices[i + 1]!).2 = h + 1 ↔ (P.lower.stepEndpoints[i]!).2 = h + 1 := by
      intro i hi
      rw [PolyominoPath.stepEndpoints]
      aesop
    have h_filter :
      List.countP (fun i ↦ (P.lower.vertices[i + 1]!).2 = h + 1) (List.range (N m n)) =
        List.countP (fun i ↦ (P.lower.stepEndpoints[i]!).2 = h + 1) (List.range (N m n)) :=
      by exact List.countP_congr fun i hi ↦ by aesop
    have h_filter :
      List.countP (fun i ↦ (P.lower.stepEndpoints[i]!).2 = h + 1) (List.range (N m n)) =
        List.length (List.filter (fun x ↦ x.2 = h + 1) P.lower.stepEndpoints) := by
      have h_filter :
        ∀ (l : List (ℕ × ℕ)),
          List.countP (fun i ↦ (l[i]!).2 = h + 1) (List.range l.length) =
            List.length (List.filter (fun x ↦ x.2 = h + 1) l) := by
        intro l
        induction l <;> simp_all +decide [List.range_succ_eq_map]
        rw [List.countP_cons]
        aesop
      convert h_filter P.lower.stepEndpoints using 1
      simp +decide [N, PolyominoPath.stepEndpoints]
      rw [show P.lower.vertices.length = m + n + 1 from ?_]
      · rw [min_eq_left (by omega)]
      · exact vertices_length P.lower
    grind +ring
  exact h_count ▸
      Nat.lt_add_of_pos_right
        (List.length_pos_iff.mpr (by
            contrapose! hp
            aesop))

lemma green_count_mono_lt (P : Polyomino m n) [NeZero m] (hn : n > 0) (h1 h2 : ℕ) (h_lt : h1 < h2)
    (h2_lt : h2 < n) : green_count P.lower h1 < green_count P.lower h2 := by
  have h_ind : ∀ h1 h2, h1 < h2 → h2 < n → green_count P.lower h1 < green_count P.lower h2 := by
    intros h1 h2 h_lt h2_lt
    induction' h_lt with h1 h2 h_lt ih
    · exact green_count_strict_mono P hn h1 (Nat.lt_pred_iff.mpr h2_lt)
    · exact lt_trans (h_lt (Nat.lt_of_succ_lt h2_lt))
          (green_count_strict_mono P hn _ (Nat.lt_pred_iff.mpr h2_lt))
  grind

/-- If green cells are sorted, any element in the eligible set is at most the green count.
-/
lemma eligible_set_le_count (green : List (ℕ × ℕ)) (h : ℕ)
    (h_sorted : green.Pairwise (fun a b ↦ a.2 ≤ b.2)) (x : ℕ) (hx : x ∈ eligible_set green h) :
    x ≤ green.countP (fun c ↦ c.2 ≤ h) := by
  rcases x with (_ | _ | x) <;> simp_all +decide [eligible_set]
  · grind
  · -- Since `green[x + 1]?.getD default` is in the list and its second component is less than or equal to `h`, the count of elements in `green` with second component less than or equal to `h` must be at least `x + 2`.
    have h_count_ge :
      List.countP (fun c ↦ decide (c.2 ≤ h)) green ≥
        List.countP (fun c ↦ decide (c.2 ≤ h)) (List.take (x + 1) green) + 1 := by
      have h_count_ge :
        List.countP (fun c ↦ decide (c.2 ≤ h)) green =
          List.countP (fun c ↦ decide (c.2 ≤ h)) (List.take (x + 1) green) +
            List.countP (fun c ↦ decide (c.2 ≤ h)) (List.drop (x + 1) green) :=
        by rw [← List.countP_append, List.take_append_drop]
      refine' h_count_ge.symm ▸ Nat.add_le_add_left _ _
      have h_count_ge : (green[x + 1]?.getD default) ∈ List.drop (x + 1) green := by
        rw [List.mem_iff_get]
        use ⟨0, by simp +arith +decide [hx.1]⟩
        generalize_proofs at *
        simp +decide [hx.1]
      have h_count_ge :
        ∀ {l : List (ℕ × ℕ)},
          (green[x + 1]?.getD default) ∈ l →
            (green[x + 1]?.getD default).2 ≤ h → 1 ≤ List.countP (fun c ↦ decide (c.2 ≤ h)) l := by
        intros l hl hl'
        induction l <;> aesop
      exact h_count_ge ‹_› hx.2
    have h_count_ge : List.countP (fun c ↦ decide (c.2 ≤ h)) (List.take (x + 1) green) = x + 1 := by
      have h_count_ge : ∀ i < x + 1, (green[i]!).2 ≤ h := by
        intros i hi
        have h_sorted_le :
          ∀ i j,
            i < j → i < List.length green → j < List.length green → (green[i]!).2 ≤ (green[j]!).2 :=
          fun i j a a_1 a_2 ↦ green_y_le_of_lt green i j h_sorted a a_2
        exact le_trans (h_sorted_le _ _ hi (by linarith) (by linarith)) (by
              simpa [List.getElem?_eq_getElem (by linarith : x + 1 < List.length green)] using hx.2)
      have h_count_ge :
        ∀ i < x + 1,
          (green[i]!).2 ≤ h →
            List.countP (fun c ↦ decide (c.2 ≤ h)) (List.take (i + 1) green) = i + 1 := by
        intro i hi hi'
        induction' i with i ih <;> simp_all +decide [List.take_add_one]
        · grind
        · grind
      exact h_count_ge x (Nat.lt_succ_self x) (by solve_by_elim)
    linarith

/-- The green cells are sorted by their y-coordinate (height).
-/
lemma green_cells_sorted (L : PolyominoPath m n) : (green_cells L).Pairwise (fun a b ↦ a.2 ≤ b.2) := by
  have h_green_heights_sorted : List.Pairwise (· ≤ ·) (green_heights L) := by
    -- Apply the lemma green_heights_sorted to conclude the proof.
    apply green_heights_sorted
  exact (by simpa [green_cells, green_heights, List.pairwise_map] using h_green_heights_sorted)

/-- The label of a black cell is at most the green count of its row.
-/
lemma label_le_green_count_of_row (P : Polyomino m n) (i : ℕ)
    (hi : i < (black_cell_locations P.upper).length) :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[i]! ≤
      green_count P.lower ((black_cell_locations P.upper)[i]!).2 := by
  have h_label_le_green_count (i : ℕ) (hi : i < (black_cell_locations P.upper).length) :
    let label := (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[i]!
    let row_i := (black_cell_locations P.upper)[i]!.2
    label ∈ eligible_set (green_cells P.lower) row_i := by
    apply compute_black_labels_mem_eligible _ _ _ _ _
    · convert hi using 1
      convert compute_black_labels_length_eq P using 1
    · exact hi
  exact eligible_set_le_count _ _ (green_cells_sorted ..) _ (h_label_le_green_count i hi)

/--
If a black cell is in a row strictly less than r, its label is strictly less than the green count at r.
-/
lemma label_lt_green_count (P : Polyomino m n) [NeZero m] (hn : n > 0) (i : ℕ) (r : ℕ) (hr : r < n)
    (h_i : i < (black_cell_locations P.upper).length)
    (h_row_lt : (black_cell_locations P.upper)[i]!.2 < r) :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[i]! <
      green_count P.lower r := by
  -- By definition of `green_count`, we know that `green_count P.lower ((black_cell_locations P.upper)[i]!.2) < green_count P.lower r`.
  have h_green_count_lt :
    green_count P.lower ((black_cell_locations P.upper)[i]!.2) < green_count P.lower r := by
    convert green_count_mono_lt P hn _ _ _ _
    · assumption
    · grind
  exact lt_of_le_of_lt (label_le_green_count_of_row P i h_i) h_green_count_lt

/--
If a list is sorted and contains r, then any element before the first occurrence of r is strictly less than r.
-/
lemma row_lt_of_lt_findIdx {l : List ℕ} {r : ℕ} (h_sorted : l.Pairwise (· ≤ ·)) (h_mem : r ∈ l)
    {i : ℕ} (hi : i < l.findIdx (· = r)) : l[i]! < r := by
  -- Let `idx = l.findIdx (· = r)`. Since `r ∈ l`, `idx < l.length` and `l[idx] = r`.
  set idx := l.findIdx (· = r)
  have hidx_lt_len : idx < l.length := by grind
  have hidx_eq_r : l[idx]! = r := by
    grind
      -- Since `l` is sorted, `l[i] ≤ l[idx] = r`.
  have h_le_r : l[i]! ≤ l[idx]! := by
    have h_y_i_le_y_idx : ∀ j, i < j → j < l.length → (l[i]!) ≤ (l[j]!) := by
      intro j hij hj_lt_len
      have h_y_i_le_y_j : ∀ (i j : ℕ), i < j → j < l.length → l[i]! ≤ l[j]! := by
        intros i j hij hj_lt_len
        exact (by
            have := List.pairwise_iff_get.mp h_sorted
            convert this ⟨i, by linarith⟩ ⟨j, by linarith⟩ hij using 1
            · grind
            · grind)
      exact h_y_i_le_y_j i j hij hj_lt_len
    exact h_y_i_le_y_idx idx hi hidx_lt_len
  grind

/--
All labels assigned to black cells before the first black cell in row r are strictly less than the green count at r.
-/
lemma labels_take_lt_green_count (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ) (hr : r < n) :
    let black_locs := black_cell_locations P.upper
    let rows := black_locs.map Prod.snd
    let i := rows.findIdx (· = r)
    let labels := compute_black_labels (green_cells P.lower) black_locs
    ∀ x ∈ labels.take i, x < green_count P.lower r := by
  field_simp
    -- Let `x` be in `labels.take i`. Then `x = labels[k]` for some `k < i`.
  intro x hx
  obtain ⟨k, hk_lt, rfl⟩ :
    ∃ k < List.findIdx (fun x ↦ x = r) (List.map Prod.snd (black_cell_locations P.upper)),
      x = (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[k]! := by
    rw [List.mem_iff_get] at hx
    obtain ⟨k, rfl⟩ := hx
    refine' ⟨k, _, _⟩
    · exact lt_of_lt_of_le k.2 (by simp)
    · simp
      rw [List.getElem?_eq_getElem]
      rw [Option.getD_some]
  apply label_lt_green_count P hn k r hr
  · grind
  · have h_row_lt :
      ∀ {l : List ℕ},
        l.Pairwise (· ≤ ·) → ∀ r ∈ l, ∀ i < List.findIdx (fun x ↦ x = r) l, l[i]! < r :=
      by exact fun {l} a r a_1 i a_2 ↦ row_lt_of_lt_findIdx a a_1 a_2
    convert h_row_lt _ r _ k hk_lt
    · grind
    · exact rows_sorted P
    · have h_row_lt :
        List.findIdx (fun x ↦ x = r) (List.map Prod.snd (black_cell_locations P.upper)) <
          (black_cell_locations P.upper).length :=
        by convert Phi_blocks_first_idx_valid P hn r hr using 1
      grind

lemma eligible_set_eq_range_proven (P : Polyomino m n) (r : ℕ) :
    eligible_set (green_cells P.lower) r = (List.range (green_count P.lower r + 1)).tail := by
  convert eligible_set_eq_range _ _ (green_cells_sorted _) using 1

/-- Strict monotonicity of green count for any `r1 < r2 < n`.
-/
lemma green_count_strict_mono_lt (P : Polyomino m n) [NeZero m] (hn : n > 0) (r1 r2 : ℕ)
    (h_lt : r1 < r2) (h_r2 : r2 < n) : green_count P.lower r1 < green_count P.lower r2 := by
  convert green_count_mono_lt P hn r1 r2 h_lt (by linarith) using 1


lemma labels_take_lt_green_count_proven (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ)
    (hr : r < n) :
    let black_locs := black_cell_locations P.upper
    let rows := black_locs.map Prod.snd
    let i := rows.findIdx (· = r)
    let labels := compute_black_labels (green_cells P.lower) black_locs
    ∀ x ∈ labels.take i, x < green_count P.lower r :=
  by convert labels_take_lt_green_count P hn r hr using 1

/-- The maximum of `{1, ..., M} \ U` is `M` if all elements of `U` are strictly less than `M`.
-/
lemma max_range_diff_lt (M : ℕ) (U : List ℕ) (hM : M > 0) (hU : ∀ x ∈ U, x < M) :
    ((List.range (M + 1)).tail.filter (fun x ↦ ¬U.contains x)).maximum = some M := by
  refine' List.argmax_eq_some_iff.mpr _
  grind +splitImp

lemma max_range_diff (M : ℕ) (U : List ℕ) (hU : ∀ x ∈ U, x < M) :
    ((List.range (M + 1)).tail.filter (fun x ↦ ¬U.contains x)).maximum.getD 0 = M := by
  by_cases hM : M > 0 <;> simp_all +decide [List.range_succ_eq_map]
  convert Option.getD_eq_iff.mpr ?_ using 1
  convert max_range_diff_lt M U hM hU using 1
  simp +decide [List.range_succ_eq_map]
  aesop

/-- The maximum element of the block corresponding to row `r` is `green_count P.lower r`.
-/
lemma max_block_eq_green_count (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ) (hr : r < n) :
    block_max ((Phi_blocks_list P)[r]!.toFinset) = green_count P.lower r := by
  convert Phi_blocks_max_eq_first_label_proven P hn r hr |> And.right using 1
  have h_label_eq_green_count :
    (compute_black_labels (green_cells P.lower)
          (black_cell_locations
            P.upper))[(black_cell_locations P.upper).map Prod.snd |>.findIdx (· = r)]! =
      ((List.range (green_count P.lower r + 1)).tail.filter
            (fun x ↦
              ¬((compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).take
                      ((black_cell_locations P.upper).map Prod.snd |>.findIdx (· = r))).contains
                  x)).maximum.getD
        0 := by
    have h_label_eq_green_count :
      ∀ (i : ℕ)
        (hi :
          i < (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).length),
        (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))[i]! =
          ((List.range (green_count P.lower ((black_cell_locations P.upper)[i]!).2 + 1)).tail.filter
                (fun x ↦
                  ¬((compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).take
                          i).contains
                      x)).maximum.getD
            0 := by
      intros i hi
      rw [compute_black_labels_property]
      · rw [eligible_set_eq_range_proven]
      · assumption
      · convert hi using 1
        exact Eq.symm (compute_black_labels_length_eq P)
    convert h_label_eq_green_count _ _ using 2
    · have h_label_eq_green_count :
        ((black_cell_locations P.upper).map Prod.snd).findIdx (· = r) <
          (black_cell_locations P.upper).length :=
        by convert Phi_blocks_first_idx_valid P hn r hr using 1
      have h_label_eq_green_count :
        ∀ (l : List ℕ) (r : ℕ), r ∈ l → (l[List.findIdx (fun x ↦ x = r) l]! = r) := by grind
      grind
    · convert Phi_blocks_first_idx_valid P hn r hr using 1
      exact compute_black_labels_length_eq P
  have h_label_eq_green_count :
    ((List.range (green_count P.lower r + 1)).tail.filter
            (fun x ↦
              ¬((compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).take
                      ((black_cell_locations P.upper).map Prod.snd |>.findIdx (· = r))).contains
                  x)).maximum.getD
        0 =
      green_count P.lower r := by
    apply max_range_diff
    convert labels_take_lt_green_count_proven P hn r hr using 1
  linarith

lemma Phi_blocks_list_max_strict_mono (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    ∀ r1 r2,
      r1 < r2 →
        r2 < n →
          block_max ((Phi_blocks_list P)[r1]!.toFinset) <
            block_max ((Phi_blocks_list P)[r2]!.toFinset) := by
  intros r1 r2 hr1 hr2
  have h_max1 : block_max ((Phi_blocks_list P)[r1]!.toFinset) = green_count P.lower r1 :=
    max_block_eq_green_count P hn r1 (by omega)
  have h_max2 : block_max ((Phi_blocks_list P)[r2]!.toFinset) = green_count P.lower r2 :=
    max_block_eq_green_count P hn r2 (by omega)
  rw [h_max1, h_max2]
  apply green_count_strict_mono_lt P hn r1 r2 hr1 hr2

/-- The list of blocks `Phi_blocks_finsets P` is sorted with respect to `blockRel`.
-/
lemma Phi_blocks_finsets_sorted (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (Phi_blocks_finsets P).Pairwise blockRel := by
  refine'
    List.pairwise_iff_get.mpr
      _
        -- Since the maximum element of the block for row i is less than the maximum element of the block for row j, we have blockRel for the Finsets.
  have h_block_rel_finset :
    ∀ i j : ℕ,
      i < j →
        i < n →
          j < n → blockRel ((Phi_blocks_list P)[i]!).toFinset ((Phi_blocks_list P)[j]!).toFinset := by
    intros i j hij hi hj
    have h_max :
      block_max ((Phi_blocks_list P)[i]!.toFinset) < block_max ((Phi_blocks_list P)[j]!.toFinset) :=
      by apply Phi_blocks_list_max_strict_mono P hn i j hij hj
    exact Prod.Lex.left _ _ h_max
  intro i j hij
  convert h_block_rel_finset i j hij
      (by simpa using i.2.trans_le (by simp [Phi_blocks_finsets, Phi_blocks_list]))
      (by simpa using j.2.trans_le (by simp [Phi_blocks_finsets, Phi_blocks_list])) using 1
  · simp +decide [Phi_blocks_finsets, Phi_blocks_list]
    rw [List.getElem?_range]
    aesop
    exact lt_of_lt_of_le i.2 (by simp [Phi_blocks_finsets, Phi_blocks_list])
  · simp +decide [Phi_blocks_finsets, Phi_blocks_list]
    rw [List.getElem?_range]
    aesop
    exact lt_of_lt_of_le j.2 (by simp [Phi_blocks_finsets, Phi_blocks_list])

/-- The list of blocks `Phi_blocks_finsets P` has no duplicates.
-/
lemma Phi_blocks_finsets_nodup (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (Phi_blocks_finsets P).Nodup := by
  -- Since the blocks are sorted and their maxima are strictly increasing, there can't be two different blocks with the same maximum. Hence, the list is nodup.
  have h_blocks_max_distinct :
    ∀ i j,
      i < j →
        i < n →
          j < n →
            block_max ((Phi_blocks_list P)[i]!.toFinset) ≠
              block_max ((Phi_blocks_list P)[j]!.toFinset) := by
    intro i j hij hi hj
    have := Phi_blocks_list_max_strict_mono P hn i j hij hj
    aesop
  refine' List.nodup_iff_injective_get.mpr _
  intros i j hij
  contrapose! h_blocks_max_distinct
  cases lt_or_gt_of_ne h_blocks_max_distinct <;> [refine' ⟨i, j, ‹_›, _, _, _⟩;
      refine' ⟨j, i, ‹_›, _, _, _⟩] <;>
    simp_all +decide [Phi_blocks_finsets]
  any_goals
    linarith [Fin.is_lt i, Fin.is_lt j,
      show (Phi_blocks_finsets P).length = n from by
        rw [show Phi_blocks_finsets P = (Phi_blocks_list P).map List.toFinset from rfl,
          List.length_map, show (Phi_blocks_list P).length = n from Phi_blocks_list_length _]]
  · grind
  · grind

/-- If a list is sorted and nodup, then sorting its elements (as a Finset) returns the list itself.
-/
lemma sort_eq_of_sorted_nodup {α} [DecidableEq α] (r : α → α → Prop) [DecidableRel r] [IsTrans α r]
    [Std.Antisymm r] [Std.Total r] (l : List α) (h_sorted : l.Pairwise r) (h_nodup : l.Nodup) :
    l.toFinset.sort r = l :=
  (List.toFinset_sort r h_nodup).mpr h_sorted

/-- The sorted blocks of `Phi(P)` correspond exactly to `Phi_blocks_list(P)` converted to Finsets.
-/
lemma Phi_blocks_list_is_sorted_blocks (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (Phi P).sorted_blocks = (Phi_blocks_list P).map List.toFinset := by
  have h_sorted_blocks :
    (Phi_blocks_finsets P).toFinset =
      Finset.image (fun B ↦ B.toFinset) (Finset.image (fun B ↦ B) ((Phi_blocks_list P).toFinset)) := by
    ext
    simp [Phi_blocks_finsets]
      -- Since the list of blocks in Phi_blocks_finsets P is already sorted and nodup, converting it to a Finset and then back to a list with sort should give the same list.
  have h_sorted_blocks_eq :
    (Phi_blocks_finsets P).toFinset.sort blockRel = (Phi_blocks_list P).map List.toFinset := by
    apply sort_eq_of_sorted_nodup
    exact (Phi_blocks_finsets_sorted P hn)
    exact (Phi_blocks_finsets_nodup P hn)
  unfold NC.sorted_blocks
  conv_lhs => rw [show (Phi P).FP = Phi_FP P hn from Phi_FP_eq P hn]
  dsimp only [Phi_FP]
    -- Goal: (Phi_blocks P).sort blockRel = ...
          -- h_sorted_blocks_eq: (Phi_blocks_finsets P).toFinset.sort blockRel = ...
          -- Phi_blocks P = (Phi_blocks_finsets P).toFinset
  have hparts : Phi_blocks P = (Phi_blocks_finsets P).toFinset := by
    rw [Phi_blocks_eq_image]
    unfold Phi_blocks_finsets
    ext x
    simp
  rw [hparts]
  exact h_sorted_blocks_eq

def decompose_upper_aux (steps : List Bool) : List ℕ :=
  match steps with
  | [] => []
  | true :: rest =>
    let easts := rest.takeWhile (· == false)
    let rest' := rest.dropWhile (· == false)
    easts.length :: decompose_upper_aux rest'
  | false :: _ => []
termination_by steps.length
decreasing_by
  simp_wf
  show (List.dropWhile (fun x ↦ !x) rest).length ≤ rest.length
  have : (fun (x : Bool) ↦ !x) = (fun x ↦ x == false) := by
    ext x
    cases x <;> simp
  rw [this]
  exact List.length_dropWhile_le _ _

def decompose_upper (P : Polyomino m n) : List ℕ :=
  decompose_upper_aux P.upper.steps

/--
The length of the decomposition equals the number of North steps, assuming the path starts with a North step.
-/
lemma decompose_upper_aux_length (steps : List Bool) (h_start : steps.head? = some true) :
    (decompose_upper_aux steps).length = steps.count true := by
  induction' steps using List.reverseRecOn with steps ih <;> simp_all +decide
  rcases steps <;> simp_all +decide [List.count]
  · native_decide +revert
  · induction' ‹List Bool› with b bs ih <;> simp_all +decide [List.countP_cons]
    · native_decide +revert
    · cases b <;> simp_all +arith +decide
      · unfold decompose_upper_aux at ih ⊢
        aesop
      · unfold decompose_upper_aux
        simp +arith +decide [*]

lemma decompose_upper_length (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (decompose_upper P).length = n := by
  convert decompose_upper_aux_length P.upper.steps _
  · exact Eq.symm P.upper.count_north
  · -- The upper path starts with a North step, so its first step is true.
    have h_upper_start : P.upper.steps.head? = some true := by
      have := upper_starts_with_north P hn
      exact this
    exact h_upper_start

/-- The upper path can be reconstructed from its decomposition.
-/
lemma reconstruct_upper_aux (steps : List Bool) (h_start : steps.head? = some true) :
    steps = ((decompose_upper_aux steps).map (fun k ↦ true :: List.replicate k false)).flatten := by
  rcases steps with (_ | ⟨x, _ | ⟨y, steps⟩⟩) <;> simp_all +decide
  · native_decide +revert
  · unfold decompose_upper_aux
    cases y <;> simp +decide [List.replicate]
    · induction' steps with x steps ih
      · native_decide +revert
      · cases x <;> simp +decide [List.takeWhile, List.dropWhile] at ih ⊢
        · grind
        · unfold decompose_upper_aux
          simp +decide
          exact ih
    · unfold decompose_upper_aux
      simp +decide [List.map]
      induction' steps with x steps ih
      · native_decide +revert
      · cases x <;> simp +decide [List.takeWhile, List.dropWhile] at ih ⊢
        · grind
        · unfold decompose_upper_aux
          simp +decide
          exact ih

lemma reconstruct_upper (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.upper.steps = ((decompose_upper P).map (fun k ↦ true :: List.replicate k false)).flatten := by
  have h_start : P.upper.steps.head? = some true := upper_starts_with_north P hn
  exact reconstruct_upper_aux P.upper.steps h_start

/-- The length of the `r`-th block in `Phi_blocks_list` equals the number of black cells in row `r`.
-/
lemma Phi_blocks_list_length_eq_black_count (P : Polyomino m n) (r : ℕ) (hr : r < n) :
    ((Phi_blocks_list P)[r]!).length = (black_cell_locations P.upper).countP (fun c ↦ c.2 = r) := by
  -- The list at position r in the blocks is exactly the elements of `labels` where the row is r.
  have h_block_eq_filter :
    (Phi_blocks_list P)[r]! =
      (List.filter (fun x ↦ x.snd = r)
            (List.zip (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))
              (black_cell_locations P.upper |> List.map Prod.snd))).map
        Prod.fst := by
    unfold Phi_blocks_list
    aesop
  generalize_proofs at *
  rw [h_block_eq_filter, List.length_map]
  have h_count_eq :
    ∀ {l1 l2 : List ℕ},
      l1.length = l2.length →
        List.length (List.filter (fun x ↦ x.2 = r) (List.zip l1 l2)) =
          List.countP (fun c ↦ c = r) l2 := by
    intros l1 l2 h_len
    induction' l1 with l1_head l1_tail l1_ih generalizing l2 <;>
        rcases l2 with (_ | ⟨l2_head, l2_tail⟩) <;>
      simp_all +decide [List.countP_cons]
    grind
  generalize_proofs at *
  convert h_count_eq _ using 2
  generalize_proofs at *
  rw [List.countP_map]
  aesop
  convert compute_black_labels_length_eq P using 1
  generalize_proofs at *
  rw [List.length_map]

/-!
Finish the formalization of the equivalence between `Polyominoes m n` and
`NC N m`. You will need to complete the proofs of `Polyomino.Phi_Psi` and
`NC.Psi_Phi` in `Poly_NC_equiv`, to show that `Phi` and `Psi` are inverses of
each other. Look at the lemmas above, they might be useful.
-/

/-- Each block list in `Phi_blocks_list` has no duplicates, since the labels
    come from a permutation (hence nodup) and each block is a sublist.
-/
lemma Phi_blocks_list_each_nodup (P : Polyomino m n) (r : ℕ) (hr : r < n) :
    ((Phi_blocks_list P)[r]!).Nodup := by
  -- The list of labels is nodup, and filtering it by the row keeps it nodup.
  have h_labels_nodup :
    (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper)).Nodup := by
    apply compute_black_labels_nodup
  refine' List.Nodup.sublist _ h_labels_nodup
  unfold Phi_blocks_list
  simp +decide
  rw [List.getElem?_range]
  · convert List.Sublist.map _ _ using 1
    rotate_left
    exact List.zip (compute_black_labels (green_cells P.lower) (black_cell_locations P.upper))
        (List.map Prod.snd (black_cell_locations P.upper))
    · exact List.filter_sublist
    · refine' List.ext_get _ _ <;> simp +decide
      rw [compute_black_labels_length_eq P]
  · linarith

/-- `blocks_to_steps_main` after rewriting `sorted_blocks` via
    `Phi_blocks_list_is_sorted_blocks` gives the flatten of block-length–based
    groups.
-/
lemma blocks_to_steps_main_sorted_blocks_eq (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    blocks_to_steps_main (Phi P).sorted_blocks =
      ((Phi_blocks_list P).map (fun l ↦ true :: List.replicate (l.length - 1) false)).flatten := by
  -- By definition of `Phi`, we know that its steps are determined by the length of each block in `Phi P`.
  have h_blocks :
    blocks_to_steps_main (Phi P).sorted_blocks =
      (List.map (fun B ↦ true :: List.replicate (B.card - 1) false)
          (Phi_blocks_list P |>.map List.toFinset)).flatten :=
    by exact Phi_blocks_list_is_sorted_blocks P hn ▸ rfl
  convert h_blocks using 3
  simp +zetaDelta at *
  intro l hl
  rw [List.toFinset_card_of_nodup]
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_get.mp hl
  convert Phi_blocks_list_each_nodup P r (by simpa [Phi_blocks_list_length] using r.2) using 1
  grind

/-- Black cell count at row `r` equals step-endpoint count at height `r+1`. -/
lemma black_count_eq_step_height (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ) :
    (black_cell_locations P.upper).countP (fun c ↦ c.2 = r) =
      P.upper.stepEndpoints.countP (fun v ↦ v.2 = r + 1) := by
  unfold black_cell_locations
  simp only [List.countP_map]
  apply List.countP_congr
  intro x hx
  have hv_pos : x.2 ≥ 1 := (stepEndpoints_y_bounded P hn x.2 (List.mem_map.mpr ⟨x, hx, rfl⟩)).1
  simp only [Function.comp, decide_eq_true_eq]
  constructor
  · intro h
    exact (Nat.sub_eq_iff_eq_add hv_pos).mp h
  · intro h
    rw [h]
    simp

/-- The y-coordinate at position k in vertices.aux equals y + count of true in steps.take k.
-/
lemma vertices_aux_y_eq_count_true (x y : ℕ) (steps : List Bool) (k : ℕ) (hk : k ≤ steps.length) :
    (PolyominoPath.vertices.aux x y steps)[k]!.2 = y + (steps.take k).count true := by
  induction' steps with step steps ih generalizing x y k <;>
    simp +arith +decide [*, PolyominoPath.vertices.aux] at *
  · aesop
  · rcases k with (_ | k) <;> simp_all +arith +decide [List.count_cons]
    split_ifs <;> ring

/-- The y-coordinate of the i-th step endpoint equals (steps.take (i+1)).count true.
-/
lemma stepEndpoints_y_eq_count_true (p : PolyominoPath m n) (i : ℕ) (hi : i < N m n) :
    (p.stepEndpoints[i]!).2 = (p.steps.take (i + 1)).count true := by
  unfold PolyominoPath.stepEndpoints
  have h_vertices_aux : p.vertices = PolyominoPath.vertices.aux 0 0 p.steps := by
    exact List.toList_toArray
  convert vertices_aux_y_eq_count_true 0 0 p.steps (i + 1) _ using 1
  · grind
  · ring
  · have := p.count_east
    have := p.count_north
    simp_all +decide [N]
    grind

lemma count_true_take_append_right (l1 l2 : List Bool) (i : ℕ) (hi : l1.length ≤ i + 1) :
    ((l1 ++ l2).take (i + 1)).count true =
      l1.count true + (l2.take (i + 1 - l1.length)).count true := by
  rw [List.take_append]
  rw [List.take_of_length_le hi]
  rw [List.count_append]

set_option maxHeartbeats 400000 in
/-- For the canonical form, the number of indices i in [0, total-2] such that
    count_true(take(i+1)) = h equals a_{h-1}+1 if h < l.length, else a_{h-1}.
-/
lemma stepEndpoints_countP_canonical (l : List ℕ) (h : ℕ) (hh1 : 1 ≤ h) (hhn : h ≤ l.length)
    (hl : l ≠ []) :
    let steps := (l.map (fun a ↦ true :: List.replicate a false)).flatten
    (List.range (steps.length - 1)).countP (fun i ↦ (steps.take (i + 1)).count true = h) =
      if h < l.length then l[h - 1]! + 1 else l[h - 1]! := by
  induction' l with a l ih generalizing h <;> simp_all +decide
  rcases h with (_ | _ | h) <;> simp_all +decide [List.countP_eq_length_filter]
  · rcases l with (_ | ⟨b, l⟩) <;> simp_all +decide
    · simp_all +decide [List.count_replicate]
    · rw [show
          (List.range
              (a +
                (b + 1 +
                  (List.map (List.length ∘ fun a ↦ true :: List.replicate a false) l).sum))) =
            List.range (a + 1) ++
              List.map (fun i ↦ a + 1 + i)
                (List.range
                  (b + (List.map (List.length ∘ fun a ↦ true :: List.replicate a false) l).sum))
          from ?_, List.filter_append]
      · rw [List.filter_eq_self.mpr] <;> simp +arith +decide [List.count]
        · intro i hi
          rw [List.take_add]
          simp +arith +decide [List.take_append]
          rcases i with (_ | i) <;> simp +arith +decide [List.take]
        · intro i hi
          rw [List.take_append_of_le_length] <;> norm_num [hi]
      · rw [show
            a + (b + 1 + (List.map (List.length ∘ fun a ↦ true :: List.replicate a false) l).sum) =
              a + 1 + (b + (List.map (List.length ∘ fun a ↦ true :: List.replicate a false) l).sum)
            by ring,
          List.range_add]
  · convert ih (h + 1) (by linarith) (by linarith) (by aesop) using 1
    · rw [show
          List.range (a + (List.map (List.length ∘ fun a ↦ true :: List.replicate a false) l).sum) =
            List.range (a + 1) ++
              List.map (fun i ↦ a + 1 + i)
                (List.range
                  ((List.map (List.length ∘ fun a ↦ true :: List.replicate a false) l).sum - 1))
          from ?_, List.filter_append]
      · rw [List.filter_eq_nil_iff.mpr] <;> norm_num
        · rw [List.filter_map]
          rw [List.length_map]
          congr! 2
          funext i
          simp only [Function.comp]
          show decide _ = decide _
          congr 1
          rw [show a + 1 + i = a + (i + 1) from by omega, List.take_append, List.take_replicate,
            List.count_append, List.count_replicate]
          simp
        · intro i hi
          rw [List.take_append_of_le_length] <;> norm_num [List.count_replicate]
          lia
      · refine' List.ext_get _ _ <;> simp +arith +decide
        · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero _)]
          induction l <;> aesop
        · intro n hn h₂
          rw [List.getElem_append]
          simp +arith +decide [List.getElem_range]
          exact fun h ↦ by omega
    · aesop

/-- The step-endpoint count at height `h` (1 ≤ h ≤ n) in terms of `decompose_upper`.
-/
lemma step_endpoints_countP_at_height (P : Polyomino m n) [NeZero m] (hn : n > 0) (h : ℕ)
    (hh1 : 1 ≤ h) (hhn : h ≤ n) :
    P.upper.stepEndpoints.countP (fun v ↦ v.2 = h) =
      if h < n then (decompose_upper P)[h - 1]! + 1 else (decompose_upper P)[h - 1]! := by
  -- Apply the lemma stepEndpoints_countP_canonical with l = decompose_upper P.
  have h_apply_canonical :
    (List.range (N m n)).countP (fun i ↦ (P.upper.steps.take (i + 1)).count true = h) =
      if h < n then (decompose_upper P)[h - 1]! + 1 else (decompose_upper P)[h - 1]! := by
    convert stepEndpoints_countP_canonical (decompose_upper P) h hh1 (by
          rw [decompose_upper_length P hn]
          linarith) (by
          have := decompose_upper_length P hn
          aesop) using 1
    · rw [← reconstruct_upper P hn]
      have := P.upper.count_east
      have := P.upper.count_north
      simp_all +decide [N]
      grind +extAll
    · rw [decompose_upper_length P hn]
  rw [← h_apply_canonical]
  have h_stepEndpoints_count :
    (P.upper.stepEndpoints.countP (fun v ↦ v.2 = h)) =
      (List.range (N m n)).countP (fun i ↦ (P.upper.stepEndpoints[i]!).2 = h) := by
    have h_stepEndpoints_count :
      ∀ (l : List (ℕ × ℕ)),
        l.countP (fun v ↦ v.2 = h) = (List.range l.length).countP (fun i ↦ (l[i]!).2 = h) := by
      intro l
      induction l <;> simp_all +decide [List.range_succ_eq_map]
      simp_all +decide [List.countP_cons]
      expose_names
      exact Nat.add_zero
          (List.countP.go (fun i ↦ decide ((tail[i]?.getD default).2 = h)) (List.range tail.length)
            0)
    convert h_stepEndpoints_count _ using 2
    rw [show P.upper.stepEndpoints.length = N m n from ?_]
    unfold PolyominoPath.stepEndpoints
    simp +decide [vertices_length]
    exact Nat.sub_le _ _
  rw [h_stepEndpoints_count]
  apply List.countP_congr
  intro i hi
  rw [stepEndpoints_y_eq_count_true]
  aesop

/-- The `r`-th block length equals `(decompose_upper P)[r]! + 1` when `r < n - 1`,
    and equals `(decompose_upper P)[r]!` when `r = n - 1`. -/
lemma Phi_block_length_eq_decompose (P : Polyomino m n) [NeZero m] (hn : n > 0) (r : ℕ)
    (hr : r < n) :
    ((Phi_blocks_list P)[r]!).length =
      if r < n - 1 then (decompose_upper P)[r]! + 1 else (decompose_upper P)[r]! := by
  rw [Phi_blocks_list_length_eq_black_count P r hr, black_count_eq_step_height P hn r]
  have h := step_endpoints_countP_at_height P hn (r + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h
  convert h using 2
  omega

lemma block_group_last_eq_decompose_last (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    (true :: List.replicate (((Phi_blocks_list P)[n - 1]!).length - 1) false) ++ [false] =
      true :: List.replicate ((decompose_upper P)[n - 1]!) false := by
  rw [Phi_block_length_eq_decompose]
  · cases h : (decompose_upper P)[n - 1]! <;> simp_all +decide [List.replicate_add]
    have h_last_block_nonempty : (Phi_blocks_list P)[n - 1]!.length > 0 := by
      have h_last_block_nonempty : (Phi_blocks_list P)[n - 1]!.head? ≠ none := by
        have := Phi_blocks_head_eq_first_label P hn (n - 1) (Nat.sub_lt hn zero_lt_one)
        aesop
      cases h : (Phi_blocks_list P)[n - 1]! <;> aesop
    have := Phi_block_length_eq_decompose P hn (n - 1) (Nat.sub_lt hn zero_lt_one)
    simp_all +decide
  · assumption
  · omega

/-- The block-step lists (with trailing `[false]`) reconstruct
    exactly the upper path steps. Both sides equal `P.upper.steps`.
-/
lemma blocks_steps_flatten_eq_upper (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    ((Phi_blocks_list P).map (fun l ↦ true :: List.replicate (l.length - 1) false)).flatten ++
        [false] =
      P.upper.steps := by
  -- By Lemma 2, we know that `reconstruct_upper P` holds.
  rw [reconstruct_upper P hn]
  have h_dropLast :
    (List.map (fun l ↦ true :: List.replicate (l.length - 1) false) (Phi_blocks_list P)).dropLast =
      (List.map (fun k ↦ true :: List.replicate k false) (decompose_upper P)).dropLast := by
    refine' List.ext_get _ _ <;> simp_all +decide
    · rw [Phi_blocks_list_length, decompose_upper_length P hn]
    · intro k hk₁ hk₂
      have := Phi_block_length_eq_decompose P hn k
      have := decompose_upper_length P hn
      simp_all +decide
      grind
  have h_append :
    (List.map (fun l ↦ true :: List.replicate (l.length - 1) false) (Phi_blocks_list P)).getLast (by
            exact List.ne_nil_of_length_pos (by
                  rw [List.length_map]
                  exact List.length_pos_iff.mpr (by
                        exact ne_of_apply_ne List.length (by
                              simp +decide [Phi_blocks_list_length]
                              linarith)))) ++
        [false] =
      (List.map (fun k ↦ true :: List.replicate k false) (decompose_upper P)).getLast (by
          have := decompose_upper_length P hn
          aesop) := by
    all_goals generalize_proofs at *
    convert block_group_last_eq_decompose_last P hn using 1
    · rw [List.getLast_eq_getElem]
      simp +decide [Phi_blocks_list_length]
      grind +revert
    · rw [List.getLast_eq_getElem]
      simp +decide [decompose_upper_length P hn]
      rw [List.getElem?_eq_getElem]
      rw [Option.getD_some]
  generalize_proofs at *
  rw [←
    List.dropLast_append_getLast
      ‹List.map (fun l ↦ true :: List.replicate (l.length - 1) false) (Phi_blocks_list P) ≠ []›,
    ←
    List.dropLast_append_getLast
      ‹List.map (fun k ↦ true :: List.replicate k false) (decompose_upper P) ≠ []›]
  aesop

/-- The Psi_upper_steps applied to Phi P reconstructs the upper path. -/
lemma blocks_to_steps_main_eq_decompose (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    blocks_to_steps_main (Phi P).sorted_blocks ++ [false] =
      ((decompose_upper P).map (fun k ↦ true :: List.replicate k false)).flatten := by
  rw [blocks_to_steps_main_sorted_blocks_eq P hn, blocks_steps_flatten_eq_upper P hn,
    reconstruct_upper P hn]

/-- The upper path is preserved by the Phi-Psi round trip. -/
lemma Phi_Psi_upper_steps (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    Psi_upper_steps (Phi P) = P.upper.steps := by
  rw [Psi_upper_steps_eq, blocks_to_steps_main_eq_decompose P hn, ← reconstruct_upper P hn]

/-- The maxima of Phi's blocks are the green counts of the lower path.
-/
lemma Phi_maxima_eq_green_counts (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    Psi_maxima (Phi P) = (List.range n).map (fun r ↦ green_count P.lower r) := by
  refine' List.ext_get _ _ <;> simp_all +decide [Psi_maxima]
  · rw [Phi_blocks_list_is_sorted_blocks P hn]
    rw [List.length_map, Phi_blocks_list_length]
  · intro k hk₁ hk₂
    have := Phi_blocks_list_is_sorted_blocks P hn
    simp_all +decide
    convert max_block_eq_green_count P hn k hk₂ using 1
    grind

/-- green_count at height r equals the number of step endpoints with y ≤ r,
    which for a general path equals the count of indices i < N m n
    with (steps.take (i+1)).count true ≤ r.
-/
lemma green_count_eq_count_le (L : PolyominoPath m n) (r : ℕ) :
    green_count L r = (List.range (N m n)).countP (fun i ↦ (L.steps.take (i + 1)).count true ≤ r) := by
  have h_stepEndpoints_count :
    green_count L r = (List.range (N m n)).countP (fun i ↦ (L.stepEndpoints[i]!).2 ≤ r) := by
    convert green_count_eq_stepEndpoints_count L r using 1
    rw [show L.stepEndpoints = List.map (fun i ↦ (L.stepEndpoints[i]!)) (List.range (N m n)) from
        ?_]
    · rw [List.countP_map]
      exact List.countP_congr fun i hi ↦ by aesop
    · refine' List.ext_get _ _ <;> simp +decide
      · unfold PolyominoPath.stepEndpoints
        simp +decide [N]
        grind +suggestions
      · grind
  rw [h_stepEndpoints_count]
  exact
    List.countP_congr fun i hi ↦ by rw [stepEndpoints_y_eq_count_true L i (List.mem_range.mp hi)]

/-- The lower path of a Polyomino ends with a North step (true).
-/
lemma lower_ends_with_north (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.lower.steps.getLast! = true := by
  -- By contradiction, assume the last step of the lower path is false.
  by_contra h_last_false
  have h_penultimate_lower : (P.lower.vertices[P.lower.vertices.length - 2]!).2 = n := by
    -- The length of the vertices list is m + n + 1, so the second-to-last element is at index m + n - 1.
    have h_vertices_length : P.lower.vertices.length = m + n + 1 := by
      -- The length of the vertices list is the length of the steps list plus one.
      have h_vertices_length : P.lower.vertices.length = P.lower.steps.length + 1 := by
        -- The length of the vertices list is the length of the steps list plus one because each step adds a new vertex.
        have h_vertices_length :
          ∀ (x y : ℕ) (steps : List Bool),
            (PolyominoPath.vertices.aux x y steps).length = steps.length + 1 := by
          intro x y steps
          induction steps generalizing x y <;> simp +decide [*, PolyominoPath.vertices.aux]
        exact h_vertices_length _ _ _
      have h_steps_length : P.lower.steps.count true = n ∧ P.lower.steps.count false = m := by
        exact ⟨P.lower.count_north, P.lower.count_east⟩
      grind +splitImp
    have := vertex_y_step_eq P.lower (m + n - 1) ?_ <;>
      simp_all +decide [Nat.sub_add_cancel (by linarith : 1 ≤ m + n)]
    have h_last_vertex : P.lower.vertices[m + n]! = (m, n) := by
      convert vertices_last_eq_mn P.lower using 1
      grind
    have h_last_step : P.lower.steps.count true = n ∧ P.lower.steps.count false = m := by
      exact ⟨P.lower.count_north, P.lower.count_east⟩
    grind
      -- The penultimate vertex of the upper path is also (m-1, n).
  have h_penultimate_upper : (P.upper.vertices[P.upper.vertices.length - 2]!).2 = n := by
    have h_penultimate_upper :
      (P.upper.vertices[P.upper.vertices.length - 2]!).2 =
        (P.upper.vertices[P.upper.vertices.length - 1]!).2 := by
      have h_penultimate_upper :
        (P.upper.vertices[P.upper.vertices.length - 2]!).2 +
            (P.upper.steps[P.upper.vertices.length - 2]!).toNat =
          (P.upper.vertices[P.upper.vertices.length - 1]!).2 := by
        have h_penultimate_upper :
          ∀ (i : ℕ) (h : i < P.upper.vertices.length - 1),
            (P.upper.vertices[i]!).2 + (P.upper.steps[i]!).toNat = (P.upper.vertices[i + 1]!).2 := by
          intros i hi
          have h_vertex_y_step :
            (P.upper.vertices[i + 1]!).2 = (P.upper.vertices[i]!).2 + (P.upper.steps[i]!).toNat := by
            convert vertex_y_step_eq P.upper i (by
                  exact hi.trans_le
                      (Nat.sub_le_of_le_add <| by linarith [vertices_length P.upper])) using 1
            generalize_proofs at *
            simp_all +decide [PolyominoPath.vertices]
            cases h : P.upper.steps[i]? <;> aesop
          generalize_proofs at *
          exact h_vertex_y_step.symm ▸ rfl
        convert h_penultimate_upper (P.upper.vertices.length - 2) _ using 1
        · rw [tsub_add_eq_add_tsub]
          · rfl
          · rw [vertices_length]
            omega
        · rw [vertices_length]
          omega
      have h_last_step_upper : P.upper.steps.getLast! = false := by exact upper_ends_with_east P hn
      generalize_proofs at *
      simp_all +decide [PolyominoPath.vertices]
      have h_last_step_upper :
        (PolyominoPath.vertices.aux 0 0 P.upper.steps).length = P.upper.steps.length + 1 := by
        have h_last_step_upper :
          ∀ (x y : ℕ) (steps : List Bool),
            (PolyominoPath.vertices.aux x y steps).length = steps.length + 1 := by
          intros x y steps
          induction' steps with step steps ih generalizing x y <;>
            simp_all +decide [PolyominoPath.vertices.aux]
        generalize_proofs at *
        simp_all +decide
      generalize_proofs at *
      simp_all +decide
      grind
    have h_last_vertex : P.upper.vertices.getLast! = (m, n) := by
      convert vertices_last_eq_mn P.upper
    grind
  grind +suggestions

set_option maxHeartbeats 400000 in
/-- The lower path of a Polyomino starts with an East step.
-/
lemma lower_starts_with_east (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    P.lower.steps.head? = some false := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  by_contra h_contra
  have h_lower_vertex : P.lower.vertices[1]! = (0, 1) := by
    rcases h : P.lower.steps with (_ | ⟨_, _ | h⟩) <;> simp_all +decide [PolyominoPath.vertices]
    · have := P.lower.count_east
      aesop
    · unfold PolyominoPath.vertices.aux
      aesop
        -- Since the upper path also starts with North, the first vertex of the upper path is also (0, 1).
  have h_upper_vertex : P.upper.vertices[1]! = (0, 1) := by
    have h_upper_vertex : P.upper.steps.head? = some true := by exact upper_starts_with_north P hn
    rcases k : P.upper.steps with (_ | ⟨_, _ | k⟩) <;> simp_all +decide [PolyominoPath.vertices]
    simp +decide [PolyominoPath.vertices.aux]
  grind +suggestions

/-- A path starting with false has the form false^e ++ [true] ++ rest
    when it contains at least one true.
-/
lemma path_decompose_leading_false (steps : List Bool) (h_first : steps.head? = some false)
    (h_has_true : steps.count true > 0) :
    ∃ e rest,
      steps = List.replicate e false ++ [true] ++ rest ∧
        e = (steps.takeWhile (· == false)).length ∧
          e ≥ 1 ∧
            rest.count true = steps.count true - 1 ∧
              rest.count false = steps.count false - e ∧ rest.length = steps.length - e - 1 := by
  induction' n : steps.length using Nat.strong_induction_on with n ih generalizing steps
  rcases steps with (_ | ⟨_, _ | steps⟩) <;> simp_all +decide
  cases steps <;> simp_all +decide [List.takeWhile]
  · specialize ih (List.length ‹_› + 1) (by linarith) (false :: ‹_›)
    aesop
  · omega

/-- green_count at row 0 equals the number of leading East steps.
-/
lemma green_count_zero_eq_leading_false (steps : List Bool) (h_north : steps.count true = n)
    (h_east : steps.count false = m) (h_first : steps.head? = some false) (hn : n > 0) :
    let L : PolyominoPath m n := ⟨steps, h_north, h_east⟩
    green_count L 0 = (steps.takeWhile (· == false)).length := by
  have h_green_count_zero :
    green_count { steps := steps, count_north := h_north, count_east := h_east } 0 =
      (List.range (steps.length)).countP (fun i ↦ (steps.take (i + 1)).count true ≤ 0) := by
    convert green_count_eq_count_le _ 0 using 1
    unfold N
    simp +decide [*, List.count]
    rw [show m + n - 1 = steps.length - 1 from ?_]
    · rcases steps <;> simp_all +decide [List.range_succ]
      exact List.count_pos_iff.mp (by linarith)
    · grind
  convert h_green_count_zero using 1
  have h_green_count_zero :
    ∀ {l : List Bool},
      (List.takeWhile (fun x ↦ x == false) l).length =
        (List.range l.length).countP (fun i ↦ (l.take (i + 1)).count true ≤ 0) := by
    intros l
    induction' l with hd tl ih <;> simp +decide [List.range_succ_eq_map]
    cases hd <;> simp +decide
    convert ih using 1
    · grind
    · exact
        List.countP_congr fun x hx ↦ by cases h : List.count true (List.take (x + 1) tl) <;> aesop
  apply h_green_count_zero

lemma path_split_at_first_true (steps : List Bool) (h_has_true : steps.count true > 0) :
    ∃ e rest,
      steps = List.replicate e false ++ [true] ++ rest ∧
        e = (steps.takeWhile (· == false)).length ∧
          rest.count true = steps.count true - 1 ∧
            rest.count false = steps.count false - e ∧
              rest.length = steps.length - e - 1 ∧
                (steps.getLast! = true → rest = [] ∨ rest.getLast! = true) := by
  induction' steps with x xs ih
  · contradiction
  · cases x <;> simp_all +decide
    · induction' xs with x xs ih
      · contradiction
      · cases x <;> simp_all +decide
        · grind
        · cases xs <;> aesop
    · cases xs <;> aesop

set_option maxHeartbeats 400000 in
/-- green_count_shift without the e ≥ 1 constraint.
-/
lemma green_count_shift_general (steps rest : List Bool) (e : ℕ)
    (h_eq : steps = List.replicate e false ++ [true] ++ rest) (h_north : steps.count true = n)
    (h_east : steps.count false = m) (h_north' : rest.count true = n - 1)
    (h_east' : rest.count false = m - e) (r : ℕ) (hr : r < n - 1) (hn : n > 0) :
    let L : PolyominoPath m n := ⟨steps, h_north, h_east⟩
    let L' : PolyominoPath (m - e) (n - 1) := ⟨rest, h_north', h_east'⟩
    green_count L (r + 1) = e + 1 + green_count L' r := by
  -- Split the range [0, N-1] into [0, e] and [e+1, N-1].
  have h_split :
    ∀ i < N m n,
      (steps.take (i + 1)).count true ≤ r + 1 ↔
        i ≤ e ∨ ∃ j, i = e + 1 + j ∧ j < N (m - e) (n - 1) ∧ (rest.take (j + 1)).count true ≤ r := by
    intro i hi
    by_cases hi' : i ≤ e <;> simp_all +decide [N]
    · grind
    · rw [show i = e + 1 + (i - (e + 1)) by rw [Nat.add_sub_cancel' (by linarith)]]
      simp +decide [List.take_append, Nat.add_assoc]
      grind
  convert congr_arg Finset.card
      (show
        Finset.filter (fun i ↦ (steps.take (i + 1)).count true ≤ r + 1) (Finset.range (N m n)) =
          Finset.Icc 0 e ∪
            Finset.image (fun j ↦ e + 1 + j)
              (Finset.filter (fun j ↦ (rest.take (j + 1)).count true ≤ r)
                (Finset.range (N (m - e) (n - 1))))
        from ?_) using 1
  · convert green_count_eq_count_le _ _ using 1
    rw [List.countP_eq_length_filter]
    aesop
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective] <;>
      norm_num [Function.Injective]
    · convert green_count_eq_count_le _ _ using 1
      rw [List.countP_eq_length_filter]
      congr
    · norm_num [Finset.disjoint_right]
      grind
  · ext i
    by_cases hi : i < N m n <;> simp_all +decide
    · exact or_congr Iff.rfl
          ⟨fun ⟨j, hj₁, hj₂, hj₃⟩ ↦ ⟨j, ⟨hj₂, hj₃⟩, hj₁.symm⟩, fun ⟨j, ⟨hj₂, hj₃⟩, hj₁⟩ ↦
            ⟨j, hj₁.symm, hj₂, hj₃⟩⟩
    · constructor <;> intro h <;> contrapose! hi <;> simp_all +decide [N]
      lia

set_option maxHeartbeats 800000 in
/-- Generalized Psi reconstruction with prev > 0.
-/
lemma psi_from_green_counts_general (steps : List Bool) (prev : ℕ) (hp : prev > 0)
    (h_len : steps.length = m + n) (h_north : steps.count true = n) (h_east : steps.count false = m)
    (h_last : n > 0 → steps.getLast! = true) (hn : n > 0) :
    let L : PolyominoPath m n := ⟨steps, h_north, h_east⟩
    Psi_lower_steps_aux ((List.range n).map (fun r ↦ prev + 1 + green_count L r)) prev = steps := by
  rcases n with (_ | n) <;> simp_all +decide
  induction' n with n ih generalizing steps prev m
  · obtain ⟨e, rest, h₁, h₂, h₃, h₄, h₅⟩ := path_split_at_first_true steps (by linarith)
    have h_green_count_zero : green_count ⟨steps, h_north, h_east⟩ 0 = e := by
      rw [green_count_eq_count_le]
      unfold N
      simp +decide [h₁]
      rw [show m = e + rest.length by grind]
      rw [show
          List.range (e + rest.length) =
            List.range e ++ List.map (fun i ↦ e + i) (List.range rest.length)
          from ?_,
        List.countP_append]
      · rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
        rw [List.filter_eq_self.mpr] <;> norm_num
        · intro a ha
          rw [List.take_add]
          simp +decide [List.take_append]
          grind
        · intro a ha
          rw [List.take_append_of_le_length] <;> norm_num [ha]
          rw [List.count_replicate]
          norm_num
      · rw [List.range_add]
    rcases h : steps.getLast? with (_ | ⟨x, _ | ⟨y, l⟩⟩) <;> simp +decide [h] at h_last ⊢
    simp +decide [Psi_lower_steps_aux, h_green_count_zero]
    simp +decide [add_assoc, hp.ne']
    cases rest <;> simp +decide [h₁] at *
    grind +splitImp
  · obtain ⟨e, rest, h_eq, h_east', h_north', h_last'⟩ :
      ∃ e rest,
        steps = List.replicate e false ++ [true] ++ rest ∧
          e = (steps.takeWhile (· == false)).length ∧
            rest.count true = n + 1 ∧
              rest.count false = m - e ∧
                rest.length = steps.length - e - 1 ∧
                  (steps.getLast! = true → rest = [] ∨ rest.getLast! = true) := by
      have := path_split_at_first_true steps (by linarith)
      grind
    have h_green_count_shift :
      ∀ r < n + 1,
        green_count ⟨steps, h_north, h_east⟩ (r + 1) =
          e + 1 + green_count ⟨rest, h_north', h_last'.1⟩ r := by
      intros r hr
      apply
        green_count_shift_general steps rest e h_eq h_north h_east h_north' (by exact h_last'.1) r
          hr (by linarith)
    have h_green_count_zero : green_count ⟨steps, h_north, h_east⟩ 0 = e := by
      rw [green_count_eq_count_le]
      unfold N
      simp +decide [h_eq]
      rw [show
          List.range (m + (n + 1)) =
            List.range e ++ List.map (fun i ↦ e + i) (List.range (m + (n + 1) - e))
          from ?_,
        List.countP_append]
      · rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
        rw [List.filter_eq_self.mpr] <;> norm_num
        · intro a ha
          rw [List.take_add]
          simp +decide [List.count_append]
          rw [List.take_add]
          simp +decide [List.count_replicate]
          cases a <;> simp +decide [List.take] at ha ⊢
        · intro a ha
          rw [List.take_append_of_le_length] <;> norm_num [ha.le]
          · rw [List.count_replicate]
            norm_num
          · linarith
      · refine' List.ext_get _ _ <;> simp +decide
        · rw [Nat.add_sub_of_le]
          grind
        · intro i hi₁ hi₂
          rw [List.getElem_append]
          simp +decide
          exact fun h ↦ by rw [Nat.add_sub_cancel' h]
    have h_ind :
      Psi_lower_steps_aux
          (List.map (fun r ↦ prev + 1 + e + 1 + green_count ⟨rest, h_north', h_last'.1⟩ r)
            (List.range (n + 1)))
          (prev + 1 + e) =
        rest := by
      apply ih rest (prev + 1 + e) h_last'.1 h_north' (by linarith)
      · grind +splitImp
      · cases h_last' |>.2.2 (by simpa using h_last) <;> simp_all +singlePass
        grind
    convert congr_arg
        (fun x ↦
          List.replicate (if prev == 0 then prev + 1 + e else prev + 1 + e - prev - 1) false ++
              [true] ++
            x)
        h_ind using 1
    · rw [List.range_succ_eq_map]
      simp +decide [Psi_lower_steps_aux, h_green_count_zero]
      exact congr_arg₂ _
          (List.map_congr_left fun x hx ↦ by
            rw [Function.comp_apply, h_green_count_shift x (List.mem_range.mp hx)]
            ring)
          rfl
    · convert h_eq using 2
      simp +decide [hp.ne']
      omega

set_option maxHeartbeats 800000 in
/-- For a path starting with East and ending with North, the Psi reconstruction
    from green counts recovers the original path.
-/
lemma psi_from_green_counts_eq (steps : List Bool) (h_len : steps.length = m + n)
    (h_north : steps.count true = n) (h_east : steps.count false = m)
    (h_first : steps.head? = some false) (h_last : steps.getLast! = true) (hn : n > 0) :
    let L : PolyominoPath m n := ⟨steps, h_north, h_east⟩
    Psi_lower_steps_aux ((List.range n).map (fun r ↦ green_count L r)) 0 = steps := by
  obtain ⟨e, rest, h_eq, h_e, h_rest⟩ :
    ∃ e rest,
      steps = List.replicate e false ++ [true] ++ rest ∧
        e ≥ 1 ∧ rest.count true = n - 1 ∧ rest.count false = m - e := by
    have := path_decompose_leading_false steps h_first (by linarith)
    grind
  have h_green_count_zero : green_count ⟨steps, h_north, h_east⟩ 0 = e := by
    convert green_count_zero_eq_leading_false steps h_north h_east h_first hn using 1
    rw [h_eq]
    simp +decide
  rcases n with (_ | n) <;> simp_all +decide [List.range_succ_eq_map]
  have h_green_count_shift :
    ∀ r < n,
      green_count ⟨steps, h_north, h_east⟩ (r + 1) =
        e + 1 + green_count ⟨rest, h_rest.left, h_rest.right⟩ r := by
    intro r hr
    apply green_count_shift_general
    · exact h_eq.trans (by simp +decide)
    · exact hr
    · linarith
  have h_psi_lower_steps_aux :
    Psi_lower_steps_aux
        ((List.range n).map (fun r ↦ e + 1 + green_count ⟨rest, h_rest.left, h_rest.right⟩ r)) e =
      rest := by
    by_cases hn : n > 0
    · apply psi_from_green_counts_general
      · linarith
      · grind +splitImp
      · grind
      · linarith
    · simp_all +decide [Psi_lower_steps_aux]
      cases rest <;> simp_all +decide [List.count]
      grind
  convert congr_arg (fun x ↦ List.replicate e false ++ [true] ++ x) h_psi_lower_steps_aux using 1
  · rw [Psi_lower_steps_aux]
    congr! 2
    exact List.map_congr_left fun x hx ↦ by
        simpa [h_eq] using h_green_count_shift x (List.mem_range.mp hx)
  · simp +decide

/-- The lower path steps can be reconstructed from the green counts.
-/
lemma lower_steps_from_green_counts (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    Psi_lower_steps_aux ((List.range n).map (fun r ↦ green_count P.lower r)) 0 = P.lower.steps := by
  apply psi_from_green_counts_eq
  · -- The length of the steps in the lower path is the sum of the counts of true and false steps.
    have h_len : P.lower.steps.length = P.lower.steps.count true + P.lower.steps.count false := by
      grind
    linarith [P.lower.count_north, P.lower.count_east]
  · exact lower_starts_with_east P hn
  · exact lower_ends_with_north P hn
  · assumption

/-- The lower path is preserved by the Phi-Psi round trip. -/
lemma Phi_Psi_lower_steps (P : Polyomino m n) [NeZero m] (hn : n > 0) :
    Psi_lower_steps (Phi P) = P.lower.steps := by
  rw [Psi_lower_steps_eq_aux]
  rw [Phi_maxima_eq_green_counts P hn]
  exact lower_steps_from_green_counts P hn

/-- `Psi` is a left inverse of `Phi`.
    `Psi` is a left inverse of `Phi`. -/
lemma Polyomino.Phi_Psi (P : Polyomino m n) [NeZero m] : Psi (Phi P) = P := by
  by_cases hn : 0 < n
  · have h_upper := Phi_Psi_upper_steps P hn
    have h_lower := Phi_Psi_lower_steps P hn
    simp only [Psi, dif_pos hn, Phi, Psi_upper_path, Psi_lower_path] at *
    exact Polyomino.ext (PolyominoPath.ext h_upper) (PolyominoPath.ext h_lower)
  · have hn0 : n = 0 := by omega
    subst hn0
    have hm1 : m = 1 := Polyomino_m_eq_one_of_n_zero P
    subst hm1
    simp only [Phi, Psi, dif_neg (by omega : ¬(0 < 0))]
    exact (Polyomino_one_zero_unique P).symm

/-- Equal sorted_blocks implies equal NC partitions.
-/
lemma NC.eq_of_sorted_blocks_eq (P₁ P₂ : NC n k) (h : P₁.sorted_blocks = P₂.sorted_blocks) :
    P₁ = P₂ := by
  apply_fun (fun x ↦ x.toFinset) at h
  unfold NC.sorted_blocks at h
  aesop

/-- The flatten-of-block-steps encoding determines the list of block sizes.
-/
lemma flatten_block_steps_inj (l₁ l₂ : List ℕ) (hl₁ : ∀ x ∈ l₁, 1 ≤ x) (hl₂ : ∀ x ∈ l₂, 1 ≤ x)
    (h :
      (l₁.map (fun c ↦ true :: List.replicate (c - 1) false)).flatten =
        (l₂.map (fun c ↦ true :: List.replicate (c - 1) false)).flatten) :
    l₁ = l₂ := by
  induction' l₁ with d l₁ ih generalizing l₂ <;> induction' l₂ with d' l₂ ih' <;>
    simp +decide [*] at *
  rcases d with (_ | _ | d) <;> rcases d' with (_ | _ | d') <;> norm_num at *
  · exact ih l₂ hl₁ hl₂ h
  · rcases l₁ with (_ | ⟨_, _ | l₁⟩) <;> simp_all +decide [List.replicate]
  · induction l₂ <;> simp_all +decide [List.replicate]
  · have := congr_arg (fun x ↦ x.takeWhile (· = false)) h
    norm_num at this
    rw [List.takeWhile_eq_nil_iff.mpr, List.takeWhile_eq_nil_iff.mpr] at this <;> simp_all +decide
    · exact ih _ hl₂ rfl
    · cases l₂ <;> simp +decide [List.replicate] at *
    · cases l₁ <;> simp +arith +decide at *

/-- The Psi_lower_steps_aux encoding determines the list of maxima
    when the lists are strictly increasing.
-/
lemma lower_steps_aux_inj (l₁ l₂ : List ℕ) (hs₁ : l₁.Pairwise (· < ·)) (hs₂ : l₂.Pairwise (· < ·))
    (h : Psi_lower_steps_aux l₁ 0 = Psi_lower_steps_aux l₂ 0) : l₁ = l₂ := by
  revert h
  induction' l₁ with b₁ rest₁ ih generalizing l₂ <;> induction' l₂ with b₂ rest₂ ih <;>
    simp_all +decide
  · unfold Psi_lower_steps_aux
    aesop
  · unfold Psi_lower_steps_aux
    aesop
  · intro h_eq
    have h_b : b₁ = b₂ := by
      unfold Psi_lower_steps_aux at h_eq
      replace h_eq := congr_arg (fun l ↦ l.takeWhile (fun x ↦ x = false)) h_eq
      simp_all +decide
    have h_rest : Psi_lower_steps_aux rest₁ b₁ = Psi_lower_steps_aux rest₂ b₂ := by
      unfold Psi_lower_steps_aux at h_eq
      aesop
    have h_rest_eq : rest₁ = rest₂ := by
      have h_rest_eq :
        ∀ (l₁ l₂ : List ℕ) (prev : ℕ),
          List.Pairwise (· < ·) l₁ →
            List.Pairwise (· < ·) l₂ →
              (∀ x ∈ l₁, prev < x) →
                (∀ x ∈ l₂, prev < x) →
                  Psi_lower_steps_aux l₁ prev = Psi_lower_steps_aux l₂ prev → l₁ = l₂ := by
        intros l₁ l₂ prev hl₁ hl₂ hl₁_prev hl₂_prev h_eq
        induction' l₁ with b₁ rest₁ ih generalizing l₂ prev <;>
            induction' l₂ with b₂ rest₂ ih' generalizing prev <;>
          simp_all +decide [Psi_lower_steps_aux]
        have h_b : b₁ = b₂ := by
          replace h_eq :=
            congr_arg (fun l ↦ List.length (List.takeWhile (fun x ↦ x = false) l)) h_eq
          simp_all +decide
          split_ifs at h_eq <;> omega
        specialize ih rest₂ b₁
        aesop
      exact h_rest_eq _ _ _ hs₁.2 hs₂.2 (fun x hx ↦ by linarith [hs₁.1 x hx])
          (fun x hx ↦ by linarith [hs₂.1 x hx]) (by simpa [h_b] using h_rest)
    exact ⟨h_b, h_rest_eq⟩

/-- The maxima of sorted_blocks are strictly increasing.
-/
lemma sorted_blocks_maxima_sorted (P : NC n k) : (P.sorted_blocks.map block_max).Pairwise (· < ·) := by
  have h_distinct :
    ∀ A B : Finset ℕ, A ∈ P.parts → B ∈ P.parts → A ≠ B → block_max A ≠ block_max B := by
    intros A B hA hB hAB
    have h_disjoint : A ∩ B = ∅ := by
      have := P.disjoint
      exact Finset.disjoint_iff_inter_eq_empty.mp (this hA hB hAB)
    unfold block_max
    simp_all +decide [Finset.ext_iff]
    split_ifs <;> simp_all +decide [Finset.max']
    intro h
    have := Finset.max'_mem A ‹_›
    have := Finset.max'_mem B ‹_›
    simp_all +decide [Finset.max']
  have h_sorted : List.Pairwise (fun A B ↦ block_max A ≤ block_max B) (P.sorted_blocks) := by
    have h_sorted : List.Pairwise (fun A B ↦ block_key A ≤ block_key B) (P.sorted_blocks) := by
      convert P.parts.pairwise_sort (fun A B ↦ block_key A ≤ block_key B) using 1
    rw [List.pairwise_iff_get] at *
    intro i j hij
    specialize h_sorted i j hij
    simp_all +decide [block_key]
    contrapose! h_sorted
    exact Prod.Lex.left _ _ h_sorted
  have h_distinct : List.Nodup (List.map block_max P.sorted_blocks) := by
    rw [List.nodup_map_iff_inj_on]
    · exact fun x hx y hy hxy ↦
        not_not.1 fun h ↦
          h_distinct x y (Finset.mem_sort (α := Finset ℕ) blockRel |>.1 hx)
            (Finset.mem_sort (α := Finset ℕ) blockRel |>.1 hy) h hxy
    · exact Finset.sort_nodup _ _
  have h_sorted : List.Pairwise (fun x1 x2 ↦ x1 ≤ x2) (List.map block_max P.sorted_blocks) := by
    rw [List.pairwise_map]
    aesop
  rw [List.pairwise_iff_get] at *
  exact fun i j hij ↦
    lt_of_le_of_ne (h_sorted i j hij) fun h ↦ by
      have := List.nodup_iff_injective_get.mp h_distinct
      have := @this i j
      aesop

/-- In a noncrossing partition, if b ∈ B and a ∈ B' are elements of
    distinct blocks with b < a < max(B) < max(B'), this contradicts noncrossing.
-/
lemma nc_no_interleave (P : NC n k) {B B' : Finset ℕ} (hB : B ∈ P.parts) (hB' : B' ∈ P.parts)
    (hne : B ≠ B') {b a : ℕ} (hb : b ∈ B) (ha : a ∈ B') (hba : b < a) (ham : a < block_max B)
    (hmm : block_max B < block_max B') : False := by
  have :=
    P.isNoncrossing B hB B' hB' hne b hb (block_max B) (by
        unfold block_max at *
        split_ifs at * <;> simp_all +decide [Finset.max'_mem])
      a ha (block_max B') (by
        unfold block_max at *
        split_ifs at * <;> simp_all +decide [Finset.max'_mem])
      hba ham hmm
  contradiction

/-- Two subsets of S that contain m, have all elements ≤ m, have the same card,
    and have no "gaps" (no element of S below m that is outside the set but above
    some element inside the set) must be equal.
    In other words: both sets are the top c elements of S ∩ {1,...,m}.
-/
lemma finset_eq_of_no_gap (S B₁ B₂ : Finset ℕ) (m c : ℕ) (h₁S : B₁ ⊆ S) (h₂S : B₂ ⊆ S)
    (hle₁ : ∀ x ∈ B₁, x ≤ m) (hle₂ : ∀ x ∈ B₂, x ≤ m) (hc₁ : B₁.card = c) (hc₂ : B₂.card = c)
    (hgap₁ : ∀ a ∈ S, a ≤ m → a ∉ B₁ → ∀ b ∈ B₁, ¬(b < a))
    (hgap₂ : ∀ a ∈ S, a ≤ m → a ∉ B₂ → ∀ b ∈ B₂, ¬(b < a)) : B₁ = B₂ := by
  refine' Finset.eq_of_subset_of_card_le (fun x hx ↦ _) _
  · by_cases hB₂_subset_B₁ : B₂ ⊆ B₁
    · have := Finset.eq_of_subset_of_card_le hB₂_subset_B₁
      aesop
    · grind
  · rw [hc₁, hc₂]

/-- In a noncrossing partition, each block is determined by its card and max
    (given all other blocks also have the same cards and maxima in sorted order).
    More precisely: if two noncrossing partitions have sorted blocks with equal
    pointwise cards and maxima, then the sorted blocks are equal.
-/
lemma nc_sorted_blocks_determined (P₁ P₂ : NC n k)
    (hc : P₁.sorted_blocks.map Finset.card = P₂.sorted_blocks.map Finset.card)
    (hm : P₁.sorted_blocks.map block_max = P₂.sorted_blocks.map block_max) :
    P₁.sorted_blocks = P₂.sorted_blocks := by
  -- By definition of `sorted_blocks`, we know that the sorted blocks are determined by their cardinalities and maxima.
  have h_sorted_blocks_determined : ∀ (P : NC n k), P.sorted_blocks = (P.parts.sort blockRel) := by
    aesop
  have h_card_eq : List.length P₁.sorted_blocks = List.length P₂.sorted_blocks := by
    simpa using congr_arg List.length hc
  have h_card_eq :
    ∀ i < P₁.sorted_blocks.length,
      (P₁.sorted_blocks[i]!).card = (P₂.sorted_blocks[i]!).card ∧
        block_max (P₁.sorted_blocks[i]!) = block_max (P₂.sorted_blocks[i]!) := by
    intro i hi
    replace hc := congr_arg (fun l ↦ l[i]!) hc
    replace hm := congr_arg (fun l ↦ l[i]!) hm
    aesop
  have h_no_gap :
    ∀ (P : NC n k) (i : ℕ) (hi : i < P.sorted_blocks.length),
      let B := P.sorted_blocks[i]!
      let used := (P.sorted_blocks.take i).toFinset.biUnion id
      let S := Finset.Icc 1 n \ used
      B ⊆ S ∧
        block_max B ∈ B ∧
          (∀ x ∈ B, x ≤ block_max B) ∧ (∀ a ∈ S, a ≤ block_max B → a ∉ B → ∀ b ∈ B, ¬(b < a)) := by
    intros P i hi
    set B := P.sorted_blocks[i]!
    set used := (P.sorted_blocks.take i).toFinset.biUnion id
    set S := Finset.Icc 1 n \ used
    have hB_subset_S : B ⊆ S := by
      have hB_subset_S : B ⊆ Finset.Icc 1 n := by
        have hB_subset_S : ∀ B ∈ P.sorted_blocks, B ⊆ Finset.Icc 1 n := by
          simp [h_sorted_blocks_determined]
          intros B hB
          have hB_subset_S : B ⊆ Finset.Icc 1 n := by
            have hB_subset_S : B ∈ P.parts := hB
            have hB_subset_S : B ⊆ Finset.Icc 1 n := by
              have hB_subset_S : P.parts.biUnion id = Finset.Icc 1 n := by grind +suggestions
              exact fun x hx ↦ hB_subset_S ▸ Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
            exact hB_subset_S
          exact hB_subset_S
        grind
      have hB_disjoint_used : ∀ j < i, Disjoint B (P.sorted_blocks[j]!) := by
        intros j hj_lt_i
        have hB_disjoint_used : B ∈ P.parts ∧ P.sorted_blocks[j]! ∈ P.parts := by
          have hB_disjoint_used :
            ∀ (i : ℕ) (hi : i < P.sorted_blocks.length), P.sorted_blocks[i]! ∈ P.parts := by
            intros i hi
            have hB_disjoint_used : P.sorted_blocks[i]! ∈ P.parts.sort blockRel := by grind
            exact Finset.mem_sort (α := Finset ℕ) blockRel |>.1 hB_disjoint_used
          grind
        have := P.disjoint
        apply this hB_disjoint_used.left hB_disjoint_used.right
        have hB_ne_P_sorted_blocks_j : List.Nodup P.sorted_blocks := by exact Finset.sort_nodup _ _
        have := List.nodup_iff_injective_get.mp hB_ne_P_sorted_blocks_j
        simp +zetaDelta at *
        rw [List.getElem?_eq_getElem, List.getElem?_eq_getElem] <;> try linarith
        exact this.ne (by simpa [Fin.ext_iff] using by linarith)
      intro x hx
      simp_all +decide [Finset.subset_iff]
      simp +zetaDelta at *
      refine' ⟨hB_subset_S hx, _⟩
      intro y hy
      rw [List.mem_iff_get] at hy
      obtain ⟨j, hj⟩ := hy
      simp_all +decide [Finset.disjoint_left]
      grind
    have hB_max_in_B : block_max B ∈ B := by
      have hB_nonempty : B.Nonempty := by
        have hB_nonempty : ∀ B ∈ P.sorted_blocks, B.Nonempty := by
          simp +decide [h_sorted_blocks_determined]
          exact fun B hB ↦
            Finset.nonempty_of_ne_empty fun h ↦ by simpa [h] using P.nonempty_of_mem_parts hB
        grind
      have hB_max_in_B : block_max B = B.max' hB_nonempty := by exact dif_pos hB_nonempty
      exact hB_max_in_B.symm ▸ Finset.max'_mem _ hB_nonempty
    have hB_le_max : ∀ x ∈ B, x ≤ block_max B := by
      unfold block_max
      split_ifs <;> simp_all +decide [Finset.max']
      exact fun x hx ↦ ⟨x, hx, le_rfl⟩
    have hB_no_gap : ∀ a ∈ S, a ≤ block_max B → a ∉ B → ∀ b ∈ B, ¬(b < a) := by
      intros a ha ha_le ha_not_in_B b hb hb_lt_a
      have h_contradiction : ∃ B' ∈ P.parts, a ∈ B' ∧ block_max B' > block_max B := by
        obtain ⟨B', hB'_mem, hB'_a⟩ : ∃ B' ∈ P.parts, a ∈ B' := by
          have h_contradiction : a ∈ Finset.biUnion P.parts id := by
            have h_contradiction : Finset.biUnion P.parts id = Finset.Icc 1 n := by
              exact P.biUnion_parts.symm ▸ by simp +decide
            exact h_contradiction.symm ▸
                Finset.mem_Icc.mpr
                  ⟨Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha |>.1) |>.1,
                    Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha |>.1) |>.2⟩
          rw [Finset.mem_biUnion] at h_contradiction
          tauto
        by_cases hB'_max_le_B_max : block_max B' ≤ block_max B
        · have hB'_in_used : B' ∈ (P.sorted_blocks.take i).toFinset := by
            have hB'_in_used : block_max B' < block_max B := by
              cases lt_or_eq_of_le hB'_max_le_B_max <;> simp_all +decide
              have hB'_eq_B : B' = B := by
                have hB'_eq_B : B' ∈ P.sorted_blocks := by
                  simp [h_sorted_blocks_determined, hB'_mem]
                have hB'_eq_B : List.Nodup (P.sorted_blocks.map block_max) := by
                  exact List.Pairwise.nodup (sorted_blocks_maxima_sorted P)
                rw [List.nodup_iff_injective_get] at hB'_eq_B
                obtain ⟨j, hj⟩ := List.mem_iff_get.mp ‹B' ∈ P.sorted_blocks›
                have :=
                  @hB'_eq_B ⟨j, by simp +zetaDelta at *⟩
                    ⟨i, by
                      simp [h_sorted_blocks_determined]
                      exact hi⟩
                aesop
              grind +revert
            have hB'_in_used : B' ∈ P.sorted_blocks := by
              exact
                h_sorted_blocks_determined P ▸ Finset.mem_sort (α := Finset ℕ) blockRel |>.2 hB'_mem
            obtain ⟨j, hj⟩ := List.mem_iff_get.mp hB'_in_used
            have hB'_in_used : j.val < i := by
              have hB'_in_used :
                List.Pairwise (fun x y ↦ block_max x < block_max y) P.sorted_blocks := by
                convert sorted_blocks_maxima_sorted P using 1
                rw [List.pairwise_map]
              rw [List.pairwise_iff_get] at hB'_in_used
              contrapose! hB'_in_used
              use ⟨i, hi⟩, j
              grind
            simp +zetaDelta at *
            rw [List.mem_iff_get]
            use ⟨j, by grind⟩
            generalize_proofs at *
            grind
          exact False.elim <|
              Finset.mem_sdiff.mp ha |>.2 <| Finset.mem_biUnion.mpr ⟨B', hB'_in_used, hB'_a⟩
        · exact ⟨B', hB'_mem, hB'_a, not_le.mp hB'_max_le_B_max⟩
      obtain ⟨B', hB', ha', hb'⟩ := h_contradiction
      have h_contradiction :
        ∀ (B B' : Finset ℕ),
          B ∈ P.parts →
            B' ∈ P.parts →
              B ≠ B' →
                ∀ (b a : ℕ),
                  b ∈ B → a ∈ B' → b < a → a < block_max B → block_max B < block_max B' → False := by
        intros B B' hB hB' hne b a hb ha hb_lt_a ha_lt_block_max_B hb'_lt_block_max_B'
        apply nc_no_interleave P hB hB' hne hb ha hb_lt_a ha_lt_block_max_B hb'_lt_block_max_B'
      apply h_contradiction B B' (by
            have hB_in_parts : B ∈ P.parts.sort blockRel := by grind
            exact Finset.mem_sort (α := Finset ℕ) blockRel |>.1 hB_in_parts)
          hB' (by grind) b a hb ha' hb_lt_a (by
            exact lt_of_le_of_ne ha_le (by
                  rintro rfl
                  exact ha_not_in_B hB_max_in_B))
          hb'
    exact ⟨hB_subset_S, hB_max_in_B, hB_le_max, hB_no_gap⟩
  have h_no_gap_eq :
    ∀ (i : ℕ) (hi : i < P₁.sorted_blocks.length),
      let B₁ := P₁.sorted_blocks[i]!
      let B₂ := P₂.sorted_blocks[i]!
      let used₁ := (P₁.sorted_blocks.take i).toFinset.biUnion id
      let used₂ := (P₂.sorted_blocks.take i).toFinset.biUnion id
      used₁ = used₂ → B₁ = B₂ := by
    intros i hi used_eq
    intros B₂ used₁ used₂ used_eq
    apply finset_eq_of_no_gap
    exact h_no_gap P₁ i hi |>.1
    grind +revert
    exact h_no_gap P₁ i hi |>.2.2.1
    grind +qlia
    exact h_card_eq i hi |>.1
    · rfl
    · exact h_no_gap P₁ i hi |>.2.2.2
    · grind
  have h_used_eq :
    ∀ (i : ℕ) (hi : i ≤ P₁.sorted_blocks.length),
      (P₁.sorted_blocks.take i).toFinset.biUnion id =
        (P₂.sorted_blocks.take i).toFinset.biUnion id := by
    intro i hi
    induction' i with i ih
    · norm_num
    · simp +decide [List.take_add_one]
      rw [List.getElem?_eq_getElem (by linarith),
        List.getElem?_eq_getElem (by linarith [h_card_eq i (by linarith)])]
      simp +zetaDelta at *
      grind
  refine' List.ext_get _ _
  · grind
  · grind

/-- Psi is injective: different NC partitions produce different polyominoes.
-/
lemma Psi_injective [NeZero m] (hn : n > 0) : Function.Injective (fun P : NC (N m n) m ↦ Psi P) := by
  -- By definition of $\psi$, we know that $\psi(\pi)$ is the unique polyomino whose upper steps are $\text{Psi\_upper\_steps}(\pi)$ and whose lower steps are $\text{Psi\_lower\_steps}(\pi)$.
  intros P₁ P₂ h_eq
  have hPsi1 : Psi P₁ = ⟨Psi_upper_path P₁, Psi_lower_path P₁ hn, _, _⟩ := dif_pos hn
  have hPsi2 : Psi P₂ = ⟨Psi_upper_path P₂, Psi_lower_path P₂ hn, _, _⟩ := dif_pos hn
  have h_eq' : Psi P₁ = Psi P₂ := h_eq
  have h_upper_eq : Psi_upper_path P₁ = Psi_upper_path P₂ := by
    have := congr_arg Polyomino.upper h_eq'
    rw [hPsi1, hPsi2] at this
    exact this
  have h_lower_eq : Psi_lower_path P₁ hn = Psi_lower_path P₂ hn := by
    have := congr_arg Polyomino.lower h_eq'
    rw [hPsi1, hPsi2] at this
    exact this
  have h_upper : P₁.sorted_blocks.map Finset.card = P₂.sorted_blocks.map Finset.card := by
    unfold Psi_upper_path Psi_upper_steps at h_upper_eq
    apply flatten_block_steps_inj
    · simp +zetaDelta at *
      exact fun x hx ↦
        Finset.card_pos.mp (by
            have :=
              P₁.nonempty_of_mem_parts
                (show x ∈ P₁.parts from by exact (Finset.mem_sort blockRel).mp hx)
            aesop)
    · simp +zetaDelta at *
      exact fun x hx ↦
        Finset.card_pos.mp (by
            have :=
              P₂.nonempty_of_mem_parts
                (show x ∈ P₂.parts from by exact Finset.mem_sort (α := Finset ℕ) blockRel |>.1 hx)
            aesop)
    · simpa [Function.comp] using h_upper_eq
  have h_lower : P₁.sorted_blocks.map block_max = P₂.sorted_blocks.map block_max := by
    have h_lower : Psi_lower_steps P₁ = Psi_lower_steps P₂ := by
      exact congr_arg (fun P ↦ P.steps) h_lower_eq
    rw [Psi_lower_steps_eq_aux, Psi_lower_steps_eq_aux] at h_lower
    apply lower_steps_aux_inj
    · convert sorted_blocks_maxima_sorted P₁ using 1
    · exact sorted_blocks_maxima_sorted P₂
    · exact h_lower
  apply NC.eq_of_sorted_blocks_eq
  exact nc_sorted_blocks_determined P₁ P₂ h_upper h_lower

/-- The NC partition is preserved by the Psi-Phi round trip. -/
lemma Psi_Phi_parts (P : NC (N m n) m) [NeZero m] (hn : n > 0) :
    (Phi (Psi P)).FP.parts = P.FP.parts := by
  -- Since Psi is injective and Psi ∘ Phi = id, Phi is surjective.
    -- For any P : NC, there exists Q : Polyomino with Phi Q = P.
    -- Then Q = Psi P, so Phi(Psi P) = P.
  have h_inj_Psi : Function.Injective (fun P : NC (N m n) m ↦ Psi P) := Psi_injective hn
  have h_inj_Phi : Function.Injective (fun Q : Polyomino m n ↦ Phi Q) := by
    intro P1 P2 h
    have := Polyomino.Phi_Psi P1
    have := Polyomino.Phi_Psi P2
    simp_all
      -- Phi ∘ Psi : NC → NC. This is an injective self-map on a finite type.
  have h_inj_comp : Function.Injective (fun P : NC (N m n) m ↦ Phi (Psi P)) :=
    h_inj_Phi.comp h_inj_Psi
  have h_surj_comp : Function.Surjective (fun P : NC (N m n) m ↦ Phi (Psi P)) :=
    Finite.surjective_of_injective h_inj_comp
  have h_idemp : ∀ P : NC (N m n) m, Phi (Psi (Phi (Psi P))) = Phi (Psi P) := by
    intro P
    congr 1
    exact Polyomino.Phi_Psi
        (Psi P)
          -- A surjective idempotent function is the identity.
            -- For any P, there exists Q such that Phi(Psi(Q)) = P.
            -- Then Phi(Psi(P)) = Phi(Psi(Phi(Psi(Q)))) = Phi(Psi(Q)) = P.
  obtain ⟨Q, hQ⟩ := h_surj_comp P
  simp only [] at hQ
  have : Phi (Psi P) = P := by rw [← hQ, h_idemp Q]
  rw [this]

/-- `Phi` is a left inverse of `Psi`.
    `Phi` is a left inverse of `Psi`. -/
lemma NC.Psi_Phi (P : NC (N m n) m) [NeZero m] : Phi (Psi P) = P := by
  by_cases hn : 0 < n
  · have h := Psi_Phi_parts P hn
    have hPhi : ∀ (Q : Polyomino m n), (Phi Q).parts = Phi_blocks Q := fun Q ↦ Phi_parts_eq Q hn
    simp only [Phi, dif_pos hn] at h ⊢
    exact NC.ext h
  · have hn0 : n = 0 := by omega
    subst hn0
    have hm1 : m = 1 := NC_m_eq_one_of_n_zero P
    subst hm1
    simp only [Psi, Phi, dif_neg (by omega : ¬(0 < 0))]
    exact (NC_zero_one_unique P).symm


/-- **Equivalence** between `Polyomino m n` and `NC (N m n) m`.
    Requires only `[NeZero m]`; the `n = 0` edge case is handled
    internally by `Phi` and `Psi`. -/
noncomputable def Poly_NC_equiv (m n : ℕ) [NeZero m] : Polyomino m n ≃ NC (N m n) m :=
  { toFun := fun P ↦ Phi P
    invFun := fun Q ↦ Psi Q
    left_inv := fun P ↦ Polyomino.Phi_Psi P
    right_inv := fun Q ↦ NC.Psi_Phi Q }
#min_imports
