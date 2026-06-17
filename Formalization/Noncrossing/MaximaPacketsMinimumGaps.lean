import Mathlib
import Formalization.Noncrossing.basic

/-!
# Maxima-packets / minimum-gaps bijection on NC(n,k)

This file formalizes a bijection `F : NC n k → NC n k` and its inverse `G`.

## Main definitions

* `NC.maximaPacketsMinimumGapsForwardMap` – the forward bijection F
* `NC.maximaPacketsMinimumGapsInverseMap` – the inverse bijection G
* `NC.maximaPacketsMinimumGapsEquiv` – the packaged equivalence
-/

open Finset List

noncomputable section

/-! ## takeLargest -/

/-- The `t` largest elements of a finset of natural numbers:
    sort increasingly, then keep the last `t` entries. -/
def takeLargest (t : ℕ) (S : Finset ℕ) : Finset ℕ :=
  let sorted := S.sort (· ≤ ·)
  (sorted.drop (sorted.length - t)).toFinset

lemma takeLargest_subset (t : ℕ) (S : Finset ℕ) : takeLargest t S ⊆ S := by
  intro x hx
  exact mem_sort (α := ℕ) (· ≤ ·) |>.1 (List.mem_toFinset.mp hx |> mem_of_mem_drop)

lemma takeLargest_card (t : ℕ) (S : Finset ℕ) (ht : t ≤ S.card) : (takeLargest t S).card = t := by
  convert toFinset_card_of_nodup _
  · simp +arith +decide
    rw [Nat.sub_sub_self ht]
  · exact Nodup.sublist (drop_sublist _ _) (sort_nodup _ _)

lemma takeLargest_nonempty (t : ℕ) (S : Finset ℕ) (ht : 0 < t) (hS : S.Nonempty) :
    (takeLargest t S).Nonempty := by
  unfold takeLargest
  simp +zetaDelta at *
  exact ⟨hS, ht⟩

/-- Elements NOT selected by takeLargest are ≤ all elements selected by takeLargest.
    This is because takeLargest picks the t largest elements.
-/
lemma takeLargest_le_of_not_mem (t : ℕ) (S : Finset ℕ) (x y : ℕ) (hx : x ∈ S)
    (hxn : x ∉ takeLargest t S) (hy : y ∈ takeLargest t S) : x ≤ y := by
  contrapose! hxn
  simp_all +decide [takeLargest]
  rw [mem_iff_get] at *
  obtain ⟨n, hn⟩ := hy
  obtain ⟨m, hm⟩ := List.mem_iff_get.mp (show x ∈ S.sort (· ≤ ·) from by simpa using hx)
  have h_sorted :
    ∀ i j : Fin (S.sort (· ≤ ·)).length, i < j → (S.sort (· ≤ ·)).get i ≤ (S.sort (· ≤ ·)).get j :=
    by exact fun i j hij ↦ by simpa using List.pairwise_iff_get.mp (pairwise_sort _ _) i j hij
  by_cases hmn : m < ⟨#S - t, by grind⟩
  generalize_proofs at *
  all_goals generalize_proofs at *
  · exact absurd
        (h_sorted _ _
          (show m < ⟨#S - t + n, by grind⟩ from Nat.lt_of_lt_of_le hmn (Nat.le_add_right _ _)))
        (by aesop)
  · use ⟨m - (#S - t), by grind⟩
    generalize_proofs at *
    grind

/-- Elements NOT selected by takeLargest are < all elements selected by takeLargest
    when they are distinct. -/
lemma takeLargest_lt_of_not_mem (t : ℕ) (S : Finset ℕ) (x y : ℕ) (hx : x ∈ S)
    (hxn : x ∉ takeLargest t S) (hy : y ∈ takeLargest t S) (hne : x ≠ y) : x < y :=
  lt_of_le_of_ne (takeLargest_le_of_not_mem t S x y hx hxn hy) hne

/-! ## Extracting data from an NC partition -/

namespace NC

variable {n k : ℕ}

/-- Block minimum, returning 0 for an empty finset. -/
def blockMin (B : Finset ℕ) : ℕ :=
  if h : B.Nonempty then B.min' h else 0

private lemma pairwise_mergeSort_blockMin_le (l : List (Finset ℕ)) :
    List.Pairwise (fun A B ↦ blockMin A ≤ blockMin B)
      (l.mergeSort (fun A B ↦ blockMin A ≤ blockMin B)) := by
  simpa [decide_eq_true_eq] using
    pairwise_mergeSort (le := fun A B : Finset ℕ ↦ decide (blockMin A ≤ blockMin B))
      (fun _ _ _ hAB hBC ↦ by
        simp only [decide_eq_true_eq] at hAB hBC ⊢
        exact le_trans hAB hBC)
      (fun A B ↦ by
        by_cases h : blockMin A ≤ blockMin B
        · simp [h]
        · have h' : blockMin B ≤ blockMin A := by omega
          simp [h, h'])
      l

/-- The ordered maxima: for each block in `sorted_blocks` order, its maximum. -/
def blockMaxima (P : NC n k) : List ℕ :=
  P.sorted_blocks.map fun B ↦ block_max B

/-- Sort blocks by their minimum element using List.mergeSort. -/
def blocksByMin (P : NC n k) : List (Finset ℕ) :=
  P.parts.toList.mergeSort fun A B ↦ blockMin A ≤ blockMin B

/-- The ordered minima: for each block in `blocksByMin` order, its minimum. -/
def blockMinima (P : NC n k) : List ℕ :=
  P.blocksByMin.map blockMin

/-- The minimum-gap sequence: successive differences of the ordered minima,
    with a sentinel value of n+1 appended. -/
def minimumGaps (P : NC n k) : List ℕ :=
  let mins := P.blockMinima ++ [n + 1]
  (mins.zip mins.tail).map fun ⟨a, b⟩ ↦ b - a

/-! ## Forward map: packet-filling recursion -/

/-- Forward recursion with explicit previous maximum boundary.
    `prevMax` starts at 0.
    `maxima` = [c₁,…,cₕ], `gaps` = [g₁,…,gₕ].
    Returns (blocks_in_max_order, final_available_set). -/
def forwardAux : ℕ → List ℕ → List ℕ → Finset ℕ → List (Finset ℕ) × Finset ℕ
  | _, [], _, A => ([], A)
  | _, _, [], A => ([], A)
  | prevMax, c :: cs, g :: gs, A =>
    let I := Ioc prevMax c
    let Apre := A ∪ I
    let Q := takeLargest g Apre
    let (rest, Afinal) := forwardAux c cs gs (Apre \ Q)
    (Q :: rest, Afinal)

/-- The list of output blocks of the forward map, in increasing-max order. -/
def forwardBlocks (P : NC n k) : List (Finset ℕ) :=
  (forwardAux 0 P.blockMaxima P.minimumGaps ∅).1

/-! ## Inverse map: stack-scan reconstruction -/

/-- State of the stack-scan reconstruction. -/
structure ScanState where
  stack : List (Finset ℕ)
  finished : List (Finset ℕ)

/-- One step of the stack scan. -/
def scanStep (openers closers : Finset ℕ) (i : ℕ) (st : ScanState) : ScanState :=
  if i ∈ openers ∧ i ∈ closers then { st with finished := st.finished ++ [{i}] }
  else
    if i ∈ openers then { st with stack := {i} :: st.stack }
    else
      if i ∈ closers then
        match st.stack with
        | top :: rest => { stack := rest, finished := st.finished ++ [insert i top] }
        | [] => st
      else
        match st.stack with
        | top :: rest => { st with stack := (insert i top) :: rest }
        | [] => st

/-- Run the stack scan over labels 1,…,n. -/
def rebuildScan (nn : ℕ) (openers closers : Finset ℕ) : List (Finset ℕ) :=
  ((List.range nn).foldl (fun st idx ↦ scanStep openers closers (idx + 1) st) ⟨[], []⟩).finished

/-- Compute derived minima from block sizes: u₁=1, u_{r+1} = 1 + Σᵢ₌₁ʳ sᵢ. -/
def derivedMinima (sizes : List ℕ) : List ℕ :=
  (sizes.scanl (· + ·) 0).dropLast |>.map (· + 1)

/-- Block sizes of P in increasing-max order. -/
def blockSizes (P : NC n k) : List ℕ :=
  P.sorted_blocks.map card

/-- The blocks produced by the inverse map G. -/
def inverseBlocks (P : NC n k) : List (Finset ℕ) :=
  let sizes := P.blockSizes
  let maxima := P.blockMaxima
  let mins := derivedMinima sizes
  let openers := mins.toFinset
  let closers := maxima.toFinset
  rebuildScan n openers closers

/-! ## Properties of forwardAux -/

/-- The length of the output list of `forwardAux`. -/
lemma forwardAux_length (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ) :
    (forwardAux prev cs gs A).1.length = min cs.length gs.length := by
  induction' cs with c cs ih generalizing gs prev A
  · cases gs <;> rfl
  · cases gs <;> simp_all +decide [forwardAux]

/-- The key inductive invariant for `forwardAux`:
    the union of all output blocks with the final available set
    equals the initial available set union all exposed packets. -/
lemma forwardAux_covers (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ) (hlen : cs.length = gs.length)
    (hmono : cs.IsChain (· ≤ ·)) (hprev : prev ≤ cs.headD prev) :
    (forwardAux prev cs gs A).1.foldl (· ∪ ·) ∅ ∪ (forwardAux prev cs gs A).2 =
      A ∪ Ioc prev (cs.getLastD prev) := by
  revert hlen hmono hprev A
  induction' cs with c cs ih generalizing gs prev <;>
      induction' gs with g gs ih' generalizing prev <;>
    simp_all +decide [forwardAux]
  intro A hlen hmono hprev
  have h_union :
    foldl (fun x1 x2 ↦ x1 ∪ x2) ∅
          (forwardAux c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))).1 ∪
        (forwardAux c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))).2 =
      ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c)) ∪ Ioc c (cs.getLast?.getD c) :=
    by cases cs <;> simp_all +decide
  convert congr_arg (fun x ↦ takeLargest g (A ∪ Ioc prev c) ∪ x) h_union using 1
  · induction' (forwardAux c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))).1 using
        reverseRecOn with x xs ih <;> simp +decide [*]
    grind
  · cases cs with
    | nil =>
      simp_all +decide [getLast?]
      exact takeLargest_subset _ _
    | cons d ds =>
      simp_all +decide [getLast?]
      rw [← union_assoc, union_sdiff_of_subset]
      · have hmono' : (c :: d :: ds).IsChain (· ≤ ·) := by
          exact List.isChain_cons.mpr ⟨by simp [hmono.1], hmono.2⟩
        have := List.isChain_iff_pairwise.mp hmono'
        induction ds using reverseRecOn <;> aesop
      · exact takeLargest_subset _ _

/-- Helper: the final available set of `forwardAux` is a subset of the
    initial available set union all Ioc intervals. Equivalently, it's a subset
    of A ∪ Ioc prev (last cs). -/
lemma forwardAux_final_sub (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ) (hlen : cs.length = gs.length)
    (hmono : cs.IsChain (· ≤ ·)) (hprev : prev ≤ cs.headD prev) :
    (forwardAux prev cs gs A).2 ⊆ A ∪ Ioc prev (cs.getLastD prev) := by
  have h := forwardAux_covers prev cs gs A hlen hmono hprev
  intro x hx
  have : x ∈ (forwardAux prev cs gs A).1.foldl (· ∪ ·) ∅ ∪ (forwardAux prev cs gs A).2 :=
    Finset.mem_union_right _ hx
  rw [h] at this
  exact this

/-- Output blocks of forwardAux are pairwise disjoint when
    cs is monotone and A has elements ≤ prev.
-/
lemma forwardAux_pairwise_disjoint (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ≤ prev) (hlen : cs.length = gs.length) (hmono : cs.IsChain (· ≤ ·))
    (hprev : prev ≤ cs.headD prev) :
    (forwardAux prev cs gs A).1.Pairwise (fun a b ↦ _root_.Disjoint a b) := by
  induction' n : cs.length with n ih generalizing prev cs gs A <;> simp_all +decide
  · cases cs <;> cases gs <;> tauto
  · rcases cs with (_ | ⟨c, cs⟩) <;> rcases gs with (_ | ⟨g, gs⟩) <;> simp_all +decide
    specialize ih c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))
    simp_all +decide
    specialize ih (fun a ha ha' ↦ by grind) (by exact isChain_cons.1 hmono |>.2)
        (by cases cs <;> simp_all +decide)
    simp_all +decide [forwardAux]
    intro a' ha'
    have h_subset :
      a' ⊆ ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c)) ∪ Ioc c (cs.getLastD c) := by
      have :=
        forwardAux_covers c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c)) (by exact n)
          (by exact isChain_cons.1 hmono |>.2) (by cases cs <;> simp_all +decide)
      intro x hx
      replace this := Finset.ext_iff.mp this x
      simp_all +decide
      have h_subset :
        ∀ {l : List (Finset ℕ)}, a' ∈ l → x ∈ a' → x ∈ foldl (fun x1 x2 ↦ x1 ∪ x2) ∅ l := by
        intros l hl hx
        induction' l using reverseRecOn with l ih <;> aesop
      grind
    refine' Finset.disjoint_left.mpr _
    intro x hx hx'
    specialize h_subset hx'
    simp_all +decide
    have h_contra : x ∈ A ∪ Ioc prev c := by exact mem_of_subset (takeLargest_subset _ _) hx
    grind

/-- Each output block of forwardAux is disjoint from the final available set,
    when cs is monotone and A has elements ≤ prev.
-/
lemma forwardAux_disjoint_final (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a ≤ prev)
    (hmono : cs.IsChain (· ≤ ·)) (hprev : prev ≤ cs.headD prev) (B : Finset ℕ)
    (hB : B ∈ (forwardAux prev cs gs A).1) : _root_.Disjoint B (forwardAux prev cs gs A).2 := by
  have h_disjoint :
    ∀ (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ),
      (∀ a ∈ A, a ≤ prev) →
        cs.IsChain (· ≤ ·) →
          prev ≤ cs.headD prev →
            (cs.length = gs.length) →
              ∀ B ∈ (forwardAux prev cs gs A).1, Disjoint B (forwardAux prev cs gs A).2 := by
    intros prev cs gs A hA hmono hprev hlen
    induction' cs with c cs ih generalizing gs prev A
    · cases gs <;> tauto
    · induction' gs with g gs ih generalizing prev A
      · cases hlen
      · unfold forwardAux
        simp +decide [*]
        refine' ⟨_, _⟩
        · refine' Finset.disjoint_left.mpr _
          intro a ha hb
          have :=
            forwardAux_final_sub c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))
              (by simpa using hlen) (by exact List.isChain_cons.mp hmono |>.2)
              (by cases cs <;> simp_all +decide)
          have := takeLargest_subset g (A ∪ Ioc prev c) ha
          simp_all +decide [subset_iff]
          grind
        · apply_assumption
          · grind
          · exact isChain_cons.1 hmono |>.2
          · cases cs <;> simp_all +decide
          · simpa using hlen
  contrapose! h_disjoint
  use prev, cs.take (min cs.length gs.length), gs.take (min cs.length gs.length), A
  refine' ⟨hA, _, _, _, _⟩
  · -- Since `cs` is a chain, any prefix of `cs` is also a chain.
    apply IsChain.take
    assumption
  · cases cs <;> cases gs <;> simp_all +decide
  · simp +decide [length_take]
  · have h_eq :
      forwardAux prev cs gs A =
        forwardAux prev (cs.take (min cs.length gs.length)) (gs.take (min cs.length gs.length)) A := by
      have h_eq :
        ∀ (cs gs : List ℕ) (A : Finset ℕ) (prev : ℕ),
          forwardAux prev cs gs A =
            forwardAux prev (cs.take (min cs.length gs.length)) (gs.take (min cs.length gs.length))
              A := by
        intros cs gs A prev
        induction' cs with c cs ih generalizing gs A prev <;>
            induction' gs with g gs ih' generalizing A prev <;>
          simp_all +decide [forwardAux]
      exact h_eq cs gs A prev
    aesop

/-! ## Properties of rebuildScan -/

/-- The full scan state invariant: all blocks (stack ++ finished) are pairwise
    disjoint, and every element is ≤ j after processing 1..j.
-/
lemma scanState_invariant (openers closers : Finset ℕ) (j : ℕ) :
    let st := (List.range j).foldl (fun st idx ↦ scanStep openers closers (idx + 1) st) ⟨[], []⟩
    (st.stack ++ st.finished).Pairwise (fun a b ↦ _root_.Disjoint a b) ∧
      (∀ B ∈ st.stack ++ st.finished, ∀ x ∈ B, x ≤ j) := by
  induction' j with j ih
  · aesop
  · simp +decide [List.range_succ]
    rw [scanStep]
    split_ifs <;> simp_all +decide [pairwise_append, List.pairwise_cons]
    · constructor
      · constructor
        · grind
        · rintro a ha b (hb | rfl) <;> simp_all +decide [Finset.disjoint_left]
          · exact ih.1.2.2 a ha b hb
          · exact fun h ↦ by linarith [ih.2 a (Or.inl ha) _ h]
      · grind
    · grind
    · cases h :
          (foldl (fun st idx ↦ scanStep openers closers (idx + 1) st)
              { stack := [], finished := [] } (List.range j)).stack <;>
        simp_all +decide [pairwise_append, List.pairwise_cons]
      · exact fun B hB x hx ↦ Nat.le_succ_of_le (ih.2 B hB x hx)
      · grind +revert
    · cases h :
          (foldl (fun st idx ↦ scanStep openers closers (idx + 1) st)
              { stack := [], finished := [] } (List.range j)).stack <;>
        simp_all +decide [List.pairwise_cons]
      · exact fun B hB x hx ↦ Nat.le_succ_of_le (ih.2 B hB x hx)
      · grind

/-- The scan produces pairwise disjoint blocks (across stack and finished).
-/
lemma rebuildScan_pairwise_disjoint (nn : ℕ) (openers closers : Finset ℕ) :
    (rebuildScan nn openers closers).Pairwise (fun a b ↦ _root_.Disjoint a b) := by
  have := scanState_invariant openers closers nn
  simp_all +decide [pairwise_append]
  exact this.1.2.1

/-! ## NC partition structure lemmas -/

/-- The length of blockMaxima satisfies the additive block-count equation. -/
lemma blockMaxima_length_add (P : NC n k) : P.blockMaxima.length + k = n + 1 := by
  simp [blockMaxima, sorted_blocks_length_add]

/-- The length of blockMaxima equals `n + 1 - k`. -/
lemma blockMaxima_length (P : NC n k) : P.blockMaxima.length = n + 1 - k := by
  have := P.blockMaxima_length_add
  omega

/-- blockMaxima is monotone (sorted blocks are sorted by blockRel which orders by block_max).
-/
lemma blockMaxima_chain (P : NC n k) : P.blockMaxima.IsChain (· ≤ ·) := by
  -- By definition of `blockRel`, we know that `blockRel A B` implies `block_max A ≤ block_max B`.
  have h_blockRel_le : ∀ A B : Finset ℕ, blockRel A B → block_max A ≤ block_max B := by
    intro A B h
    contrapose! h
    exact not_le_of_gt (Prod.Lex.left _ _ h)
  have h_sorted_blocks : List.Pairwise blockRel P.sorted_blocks := by apply_rules [pairwise_sort]
  have h_blockMaxima_mono :
    ∀ {l : List (Finset ℕ)}, List.Pairwise blockRel l → List.Pairwise (· ≤ ·) (l.map block_max) := by
    intros l hl
    induction l <;> simp_all +decide
  exact List.isChain_iff_pairwise.mpr (h_blockMaxima_mono h_sorted_blocks)

/-- The last element of blockMaxima is n, when n ≥ 1.
-/
lemma blockMaxima_last (P : NC n k) [NeZero n] : P.blockMaxima.getLastD 0 = n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h_contra' : ∃ B ∈ P.parts, block_max B = n := by
    have h_max : n ∈ (P.parts.sup id) := by grind +suggestions
    obtain ⟨B, hB₁, hB₂⟩ := Finset.mem_sup.mp h_max
    have h_max_B : B.max' (by exact ⟨n, hB₂⟩) = n := by
      exact le_antisymm (Finset.mem_Icc.mp (P.FP.le hB₁ <| max'_mem _ _) |>.2) (le_max' _ _ hB₂)
    generalize_proofs at *
    unfold block_max
    aesop
  have h_b_eq_last : ∀ x ∈ P.blockMaxima, x ≤ n := by
    intros x hx
    exact (by
        have h_b_eq_last : ∀ B ∈ P.parts, block_max B ≤ n := by
          intros B hB
          have h_b_eq_last : ∀ x ∈ B, x ≤ n := by
            exact fun x hx ↦ Finset.mem_Icc.mp (P.FP.le hB hx) |>.2
          unfold block_max
          aesop
        have h_b_eq_last : ∀ x ∈ P.sorted_blocks, block_max x ≤ n := by
          exact fun x hx ↦ h_b_eq_last x <| mem_sort (α := Finset ℕ) blockRel |>.1 hx
        unfold NC.blockMaxima at hx
        aesop)
  have h_b_eq_last :
    ∀ {l : List ℕ}, l.IsChain (· ≤ ·) → (∀ x ∈ l, x ≤ n) → n ∈ l → l.getLastD 0 = n := by
    intro l hl_chain hl_le_n hl_n
    induction' l with hd tl ih
    · simp at hl_n
    · cases tl with
      | nil =>
        rw [List.mem_singleton] at hl_n
        exact hl_n.symm
      | cons hd' tl' =>
        have htail_chain : (hd' :: tl').IsChain (· ≤ ·) := (List.isChain_cons.mp hl_chain).2
        have htail_le : ∀ x ∈ hd' :: tl', x ≤ n := by
          intro x hx
          exact hl_le_n x (List.mem_cons_of_mem hd hx)
        have hn_tail : n ∈ hd' :: tl' := by
          rw [List.mem_cons] at hl_n
          rcases hl_n with hn_hd | hn_tail
          · rw [List.mem_cons]
            left
            have hrel : hd ≤ hd' := (List.isChain_cons_cons.mp hl_chain).1
            have hle : hd' ≤ n := htail_le hd' (by simp)
            omega
          · exact hn_tail
        simpa [getLastD] using ih htail_chain htail_le hn_tail
  exact h_b_eq_last (blockMaxima_chain P) ‹_› (by
        obtain ⟨B, hB₁, hB₂⟩ := h_contra'
        exact List.mem_map.mpr ⟨B, by exact mem_sort (α := Finset ℕ) blockRel |>.2 hB₁, hB₂⟩)

/-- The length of minimumGaps equals blockMaxima.length.
-/
lemma minimumGaps_length (P : NC n k) : P.minimumGaps.length = P.blockMaxima.length := by
  unfold NC.minimumGaps NC.blockMinima NC.blocksByMin NC.blockMaxima sorted_blocks
  aesop

/-- Every minimum gap is positive.
-/
lemma minimumGaps_pos (P : NC n k) (g : ℕ) (hg : g ∈ P.minimumGaps) : 0 < g := by
  unfold minimumGaps at hg
  have h_min_increasing : List.Pairwise (· < ·) P.blockMinima := by
    have h_sorted :
      List.Pairwise (fun A B ↦ blockMin A < blockMin B)
        (P.parts.toList.mergeSort fun A B ↦ blockMin A ≤ blockMin B) := by
      have h_sorted :
        List.Pairwise (fun A B ↦ blockMin A ≤ blockMin B)
          (P.parts.toList.mergeSort fun A B ↦ blockMin A ≤ blockMin B) :=
        by exact pairwise_mergeSort_blockMin_le P.parts.toList
      have h_distinct :
        ∀ A B : Finset ℕ,
          A ∈ P.parts.toList → B ∈ P.parts.toList → A ≠ B → blockMin A ≠ blockMin B := by
        intros A B hA hB hAB h_eq
        have h_disjoint : Disjoint A B := by
          have := P.FP.disjoint
          exact this (by aesop) (by aesop) hAB
        unfold blockMin at h_eq
        simp_all +decide [Finset.disjoint_left]
        split_ifs at h_eq <;> simp_all +decide [min']
        have := min'_mem A ‹_›
        have := min'_mem B ‹_›
        simp_all +decide [inf'_eq_csInf_image]
        have := Nat.sInf_mem (show (A : Set ℕ).Nonempty from by assumption)
        have := Nat.sInf_mem (show (B : Set ℕ).Nonempty from by assumption)
        simp_all +decide [Nat.sInf_def]
      rw [pairwise_iff_get] at *
      intros i j hij
      refine' lt_of_le_of_ne (h_sorted i j hij) _
      apply h_distinct
      · exact List.mem_mergeSort.mp (get_mem _ _)
      · exact List.mem_mergeSort.mp (get_mem _ _)
      · intro h_eq
        have :=
          List.nodup_iff_injective_get.mp
            (show Nodup (P.parts.toList.mergeSort fun A B ↦ decide (blockMin A ≤ blockMin B)) from
              ?_)
            h_eq
        aesop
        rw [nodup_mergeSort]
        exact nodup_toList _
    exact List.pairwise_map.mpr h_sorted
  have h_last_min_le_n : ∀ m ∈ P.blockMinima, m ≤ n := by
    intros m hm
    have h_block : ∃ B ∈ P.parts, blockMin B = m := by
      unfold NC.blockMinima NC.blocksByMin at hm
      simp_all +decide [List.mem_map]
    obtain ⟨B, hB₁, rfl⟩ := h_block
    unfold blockMin
    split_ifs <;> simp_all +decide [min']
    exact Exists.elim (nonempty_of_ne_empty (by aesop_cat : B ≠ ∅)) fun x hx ↦
        ⟨x, hx, Finset.mem_Icc.mp (P.FP.le hB₁ hx) |>.2⟩
  have h_diff_pos :
    ∀ {l : List ℕ}, List.Pairwise (· < ·) l → ∀ {a b : ℕ}, (a, b) ∈ zip l l.tail → 0 < b - a := by
    intro l hl a b hab
    induction l with
    | nil => simp at hab
    | cons x xs ih =>
      cases xs with
      | nil => simp at hab
      | cons y ys =>
        simp only [tail_cons, zip_cons_cons, List.mem_cons] at hab
        rcases hab with hab | hab
        · cases hab
          exact Nat.sub_pos_of_lt ((List.pairwise_cons.mp hl).1 _ List.mem_cons_self)
        · exact ih (Pairwise.tail hl) hab
  have h_diff_pos : List.Pairwise (· < ·) (P.blockMinima ++ [n + 1]) := by
    rw [pairwise_append]
    aesop
  aesop

/-- The sum of the minimum gaps is n.
-/
lemma minimumGaps_sum (P : NC n k) : P.minimumGaps.sum = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h_empty : P.parts = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hx
        have := P.le hx ha
        simp at this
    unfold minimumGaps
    simp [NC.blockMinima, NC.blocksByMin, h_empty]
  have h_sum_gaps :
    ∀ (mins : List ℕ),
      List.Pairwise (· < ·) mins →
        mins ≠ [] →
          (zip mins (tail mins) |>.map (fun ⟨a, b⟩ ↦ b - a)).sum = mins.getLast! - mins.head! := by
    have h_sum_gaps_cons :
      ∀ (x : ℕ) (xs : List ℕ),
        List.Pairwise (· < ·) (x :: xs) →
          (zip (x :: xs) (tail (x :: xs)) |>.map (fun ⟨a, b⟩ ↦ b - a)).sum =
            (x :: xs).getLast (by simp) - x := by
      intro x xs
      induction xs generalizing x with
      | nil =>
        intro h
        simp
      | cons y ys ih =>
        intro h
        have htail : List.Pairwise (· < ·) (y :: ys) := (List.pairwise_cons.mp h).2
        have ih_tail := ih y htail
        have hxy : x < y := (List.pairwise_cons.mp h).1 y List.mem_cons_self
        have hy_last : y ≤ (y :: ys).getLast (by simp) := by
          cases ys with
          | nil => simp
          | cons z zs =>
            exact le_of_lt
                ((List.pairwise_cons.mp htail).1 ((z :: zs).getLast (by simp))
                  (getLast_mem (by simp)))
        simp only [tail_cons, zip_cons_cons, List.map_cons, List.sum_cons]
        rw [show
            (List.map (fun x : ℕ × ℕ ↦ x.2 - x.1) ((y :: ys).zip ys)).sum =
              (y :: ys).getLast (by simp) - y
            by simpa [tail_cons] using ih_tail]
        rw [tsub_add_eq_add_tsub]
        · rw [Nat.add_sub_of_le hy_last]
          simp [getLast]
        · exact le_of_lt hxy
    intro mins hmins hne
    cases mins with
    | nil => contradiction
    | cons x xs => simpa [getLast!, head!] using h_sum_gaps_cons x xs hmins
  have h_minima_sorted : List.Pairwise (fun x y ↦ x < y) P.blockMinima := by
    have h_sorted :
      List.Pairwise (fun A B ↦ blockMin A < blockMin B)
        (P.parts.toList.mergeSort (fun A B ↦ blockMin A ≤ blockMin B)) := by
      have h_sorted :
        List.Pairwise (fun A B ↦ blockMin A ≠ blockMin B)
          (P.parts.toList.mergeSort fun A B ↦ blockMin A ≤ blockMin B) := by
        have h_sorted :
          ∀ (A B : Finset ℕ), A ∈ P.parts ∧ B ∈ P.parts → A ≠ B → blockMin A ≠ blockMin B := by
          intros A B hAB hne
          have h_disjoint : Disjoint A B := by exact P.FP.disjoint hAB.1 hAB.2 hne
          generalize_proofs at *
          unfold blockMin
          simp_all +decide [Finset.disjoint_left]
          split_ifs <;> simp_all +decide [min']
          exact fun h ↦
            h_disjoint (min'_mem _ ‹_›) (by simpa [min'_eq_inf'] using h.symm ▸ min'_mem _ ‹_›)
        have h_sorted :
          List.Pairwise (fun A B ↦ A ≠ B)
            (P.parts.toList.mergeSort fun A B ↦ decide (blockMin A ≤ blockMin B)) := by
          have h_sorted :
            Nodup (P.parts.toList.mergeSort fun A B ↦ decide (blockMin A ≤ blockMin B)) := by
            rw [nodup_mergeSort]
            exact nodup_toList _
          grind
        rw [pairwise_iff_get] at *
        intros i j hij
        apply_assumption
        · have h_sorted :
            ∀ (l : List (Finset ℕ)),
              Perm l (P.parts.toList) → ∀ (i : Fin l.length), l.get i ∈ P.parts := by
            intros l hl i
            exact (by exact Finset.mem_toList.mp (hl.subset <| by simp))
          exact ⟨h_sorted _ (mergeSort_perm _ _) _, h_sorted _ (mergeSort_perm _ _) _⟩
        · exact h_sorted i j hij
      have h_sorted :
        List.Pairwise (fun A B ↦ blockMin A ≤ blockMin B)
          (P.parts.toList.mergeSort fun A B ↦ blockMin A ≤ blockMin B) :=
        by exact pairwise_mergeSort_blockMin_le P.parts.toList
      rw [pairwise_iff_get] at *
      exact fun i j hij ↦ lt_of_le_of_ne (h_sorted i j hij) (by solve_by_elim)
    unfold NC.blockMinima
    simp +decide [pairwise_map]
    exact h_sorted
  have h_minima_nonempty : P.blockMinima ≠ [] := by
    have h_minima_nonempty : P.blockMinima.length + k = n + 1 := by
      unfold NC.blockMinima
      simp +decide
      have h_minima_length : P.blocksByMin.length = P.parts.card := by
        unfold NC.blocksByMin
        simp +decide [length_mergeSort]
      have := P.blocks_card
      omega
    have h_pos := P.parts_pos_iff.mpr hn_pos
    intro h
    simp [h] at h_minima_nonempty
    have := P.blocks_card
    omega
  have h_minima_head : P.blockMinima.head! = 1 := by
    obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, 1 ∈ B := by
      have := P.FP.exists_mem (show 1 ∈ Icc 1 n from Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩)
      aesop
    have h_minima_head : ∀ (B : Finset ℕ), B ∈ P.parts → 1 ∈ B → blockMin B = 1 := by
      intros B hB h1B
      have h_minima_head : blockMin B = B.min' (by exact ⟨_, h1B⟩) := by
        unfold blockMin
        aesop
      generalize_proofs at *
      exact h_minima_head.trans
          (le_antisymm (min'_le _ _ h1B)
            (Nat.succ_le_of_lt (min'_mem _ _ |> fun x ↦ Finset.mem_Icc.mp (P.le hB x) |>.1)))
    have h_minima_head : 1 ∈ P.blockMinima := by
      have h_minima_head : B ∈ P.blocksByMin := by
        simp [NC.blocksByMin]
        exact hB.1
      exact List.mem_map.mpr ⟨B, h_minima_head, by aesop⟩
    have h_minima_head :
      ∀ (mins : List ℕ),
        List.Pairwise (fun x y ↦ x < y) mins → mins ≠ [] → ∀ x ∈ mins, mins.head! ≤ x := by
      intros mins hmins hmins_nonempty x hx
      induction' mins with mins_hd mins_tl ih generalizing x <;>
        simp_all +decide [List.pairwise_cons]
      grind
    exact le_antisymm (h_minima_head _ h_minima_sorted h_minima_nonempty _ ‹_›)
        (Nat.pos_of_ne_zero (by
            have h_minima_head : ∀ (B : Finset ℕ), B ∈ P.parts → B.Nonempty → blockMin B ≠ 0 := by
              intros B hB hB_nonempty
              have h_minima_head : blockMin B = B.min' hB_nonempty := by exact dif_pos hB_nonempty
              generalize_proofs at *
              have h_minima_head : ∀ (B : Finset ℕ), B ∈ P.parts → B.Nonempty → ∀ x ∈ B, 1 ≤ x := by
                intros B hB hB_nonempty x hx
                have h_minima_head : x ∈ Icc 1 n := by exact P.FP.le hB hx
                generalize_proofs at *
                exact Finset.mem_Icc.mp h_minima_head |>.1
              generalize_proofs at *
              exact ne_of_gt
                  (‹blockMin B = B.min' hB_nonempty› ▸
                    h_minima_head B hB hB_nonempty _ (min'_mem _ hB_nonempty))
            have h_minima_head : ∀ (mins : List ℕ), mins = P.blockMinima → ∀ x ∈ mins, x ≠ 0 := by
              intros mins hmins x hx
              have h_minima_head : ∃ B ∈ P.parts, blockMin B = x := by
                simp_all +decide [NC.blockMinima]
                obtain ⟨B, hB₁, hB₂⟩ := hx
                use B
                simp_all +decide [NC.blocksByMin]
              obtain ⟨B, hB₁, rfl⟩ := h_minima_head
              exact ‹∀ B ∈ P.parts, B.Nonempty → blockMin B ≠ 0› B hB₁
                  (Finpartition.nonempty_of_mem_parts _ hB₁)
            exact h_minima_head _ rfl _ (head!_mem_self h_minima_nonempty)))
  have h_minima_last : P.blockMinima.getLast! ≤ n := by
    have h_minima_le_n : ∀ B ∈ P.blocksByMin, blockMin B ≤ n := by
      intro B hB
      have hB_subset : B ⊆ Icc 1 n := by
        have hB_subset : B ∈ P.parts := by
          unfold NC.blocksByMin at hB
          aesop
        generalize_proofs at *
        exact P.FP.le hB_subset
      generalize_proofs at *
      unfold blockMin
      by_cases h : B.Nonempty <;> simp_all +decide [min']
      exact ⟨_, h.choose_spec, Finset.mem_Icc.mp (hB_subset h.choose_spec) |>.2⟩
    generalize_proofs at *
    convert h_minima_le_n _ _
    rotate_left
    exact P.blocksByMin.getLast!
    · have h_last_in_list : ∀ {l : List (Finset ℕ)}, l ≠ [] → l.getLast! ∈ l := by
        intros l hl_nonempty
        induction l using reverseRecOn <;> aesop
      generalize_proofs at *
      apply h_last_in_list
      exact (by
          exact fun h ↦
            h_minima_nonempty <| by
              rw [show P.blockMinima = P.blocksByMin.map blockMin from rfl]
              simp +decide [h])
    · have h_last_min :
        ∀ {l : List (Finset ℕ)}, l ≠ [] → (l.map blockMin).getLast! = blockMin (l.getLast!) := by
        intros l hl_nonempty
        induction l using reverseRecOn <;> aesop
      generalize_proofs at *
      convert h_last_min _
      exact fun h ↦
        h_minima_nonempty <| by
          unfold NC.blockMinima
          aesop
  generalize_proofs at *
  have h_minima_last_plus_one : (P.blockMinima ++ [n + 1]).getLast! = n + 1 := by
    apply getLast!_of_getLast?
    simp
  generalize_proofs at *
  have h_minima_last_plus_one_sorted : List.Pairwise (fun x y ↦ x < y) (P.blockMinima ++ [n + 1]) := by
    have h_minima_last_plus_one : ∀ x ∈ P.blockMinima, x < n + 1 := by
      have h_minima_le_n : ∀ x ∈ P.blockMinima, x ≤ P.blockMinima.getLast! := by
        have h_minima_le_last : ∀ {l : List ℕ}, List.Pairwise (· < ·) l → ∀ x ∈ l, x ≤ l.getLast! := by
          intros l hl x hx
          induction l using reverseRecOn <;> simp_all +decide [pairwise_append]
          grind
        generalize_proofs at *
        (exact h_minima_le_last h_minima_sorted)
      generalize_proofs at *
      (exact fun x hx ↦ Nat.lt_succ_of_le (le_trans (h_minima_le_n x hx) h_minima_last))
    generalize_proofs at *
    ( rw [pairwise_append]
      aesop)
  have hsum := h_sum_gaps (P.blockMinima ++ [n + 1]) h_minima_last_plus_one_sorted (by simp)
  unfold NC.minimumGaps
  rw [hsum, h_minima_last_plus_one]
  have h_minima_head_append : (P.blockMinima ++ [n + 1]).head! = 1 := by
    rw [head!_append [n + 1] h_minima_nonempty, h_minima_head]
  rw [h_minima_head_append]
  omega

/-- Block maxima of an NC partition are strictly increasing.
-/
lemma blockMaxima_strict_chain (P : NC n k) : P.blockMaxima.IsChain (· < ·) := by
  -- Fix `P : NC n k` and let `maxs := P.blockMaxima`.
  set maxs := P.blockMaxima
  have h_maxs_len : maxs.length + k = n + 1 := P.blockMaxima_length_add
  have h_maxs_chain : maxs.IsChain (· ≤ ·) := P.blockMaxima_chain
  have h_maxs_distinct : maxs.Nodup := by
    have h_maxs_distinct :
      ∀ B₁ B₂ : Finset ℕ, B₁ ∈ P.parts → B₂ ∈ P.parts → B₁ ≠ B₂ → block_max B₁ ≠ block_max B₂ := by
      unfold block_max
      intro B₁ B₂ hB₁ hB₂ hne
      split_ifs <;> simp_all +decide
      have := P.FP.disjoint hB₁ hB₂ hne
      exact fun h ↦ Finset.disjoint_left.mp this (max'_mem _ ‹_›) (h.symm ▸ max'_mem _ ‹_›)
    have h_maxs_distinct : Nodup (P.sorted_blocks.map (fun B ↦ block_max B)) := by
      rw [nodup_map_iff_inj_on]
      · exact fun x hx y hy hxy ↦
          not_not.1 fun h ↦
            h_maxs_distinct x y (by simpa using mem_sort (α := Finset ℕ) blockRel |>.1 hx)
              (by simpa using mem_sort (α := Finset ℕ) blockRel |>.1 hy) h hxy
      · exact sort_nodup _ _
    exact h_maxs_distinct
  have h_maxs_strict : ∀ {l : List ℕ}, l.IsChain (· ≤ ·) → l.Nodup → l.IsChain (· < ·) := by
    intros l hl_chain hl_distinct
    induction' l with hd tl ih <;> simp_all +decide
    induction tl generalizing hd <;> simp_all +decide
    exact lt_of_le_of_ne hl_chain.1 hl_distinct.1.1
  exact h_maxs_strict h_maxs_chain h_maxs_distinct

/-- 0 < head of blockMaxima for a nontrivial partition.
-/
lemma blockMaxima_head_pos (P : NC n k) : 0 < P.blockMaxima.headD 1 := by
  have h_block_max_pos : ∀ B ∈ P.sorted_blocks, 0 < block_max B := by
    intro B hB
    have hB_subset : B ⊆ Icc 1 n := by
      exact P.FP.le (mem_sort (α := Finset ℕ) (fun x1 x2 ↦ blockRel x1 x2) |>.1 hB)
    unfold block_max
    split_ifs <;> simp_all +decide
    · exact Finset.mem_Icc.mp (hB_subset (max'_mem _ ‹_›)) |>.1
    · unfold sorted_blocks at hB
      simp_all +decide
  rcases h : P.sorted_blocks <;> simp_all +decide [NC.blockMaxima]

/-- Every block in the output of forwardAux is nonempty, given that
    maxima are strictly increasing and all gaps are positive.
-/
lemma forwardAux_blocks_nonempty (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ)
    (hmono : (prev :: cs).IsChain (· < ·)) (hlen : cs.length = gs.length) (hpos : ∀ g ∈ gs, 0 < g) :
    ∀ Q ∈ (forwardAux prev cs gs A).1, Q.Nonempty := by
  induction' cs with c cs ih generalizing gs prev A <;> rcases gs with (_ | ⟨g, gs⟩) <;>
    simp_all +decide
  · tauto
  · intro Q hQ
    cases hQ
    · refine' takeLargest_nonempty _ _ hpos.1 _
      exact ⟨c, Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨by linarith, by linarith⟩)⟩
    · exact ih _ _ _ hmono.2 rfl hpos.2 _ ‹_›

/-- For any list l of Finsets, l.toFinset.sup id = l.foldl (·∪·) ∅.
-/
lemma list_toFinset_sup_eq_foldl (l : List (Finset ℕ)) : l.toFinset.sup id = l.foldl (· ∪ ·) ∅ := by
  induction l using reverseRecOn <;> simp_all +decide [Finset.ext_iff]
  lia

/-! ## Well-definedness lemmas -/

/-- The forward blocks form a valid partition of Icc 1 n.
-/
lemma forwardBlocks_supIndep (P : NC n k) : P.forwardBlocks.toFinset.SupIndep id := by
  -- By definition of `forwardAux`, the blocks are pairwise disjoint.
  have h_disjoint : P.forwardBlocks.Pairwise (fun a b ↦ _root_.Disjoint a b) := by
    apply forwardAux_pairwise_disjoint
    · aesop
    · simp +decide [NC.blockMaxima, NC.minimumGaps, NC.blockMinima]
      simp +decide [sorted_blocks, NC.blocksByMin]
    · have h_sorted_maxima : List.Pairwise (· ≤ ·) (P.sorted_blocks.map (fun B ↦ block_max B)) := by
        have h_blocksByMax :
          List.Pairwise (fun x1 x2 ↦ block_key x1 ≤ block_key x2) P.sorted_blocks := by
          convert pairwise_sort _ _
        have h_blocksByMax :
          ∀ {x y : Finset ℕ}, block_key x ≤ block_key y → block_max x ≤ block_max y := by
          intros x y hxy
          contrapose! hxy
          exact Prod.Lex.left _ _ hxy
        exact List.pairwise_map.mpr (Pairwise.imp_of_mem (fun x y hxy ↦ h_blocksByMax hxy) ‹_›)
      exact h_sorted_maxima.isChain
    · grind
  rw [supIndep_iff_disjoint_erase]
  simp_all +decide [pairwise_iff_get]
  intro i hi
  rw [sup_eq_biUnion]
  simp_all +decide [Finset.disjoint_left]
  intro a ha x hx hx'
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx'
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hi
  cases lt_trichotomy j k <;> aesop

/-- The partial sum of the first (r+1) minimum gaps equals blockMinima[r+1] - 1
    when r+1 < h, and equals n when r+1 = h.
-/
lemma minimumGaps_partial_sum (P : NC n k) (r : ℕ) (hr : r + 1 ≤ P.blockMinima.length) :
    (P.minimumGaps.take (r + 1)).sum =
      (P.blockMinima ++ [n + 1])[r + 1]'(by
            simp [length_append]
            omega) -
        1 := by
  -- By definition of `blockMinima`, we know that `blockMinima` is strictly increasing.
  have h_blockMinima_strict_mono : List.Pairwise (· < ·) P.blockMinima := by
    have h_sorted_min :
      (P.parts.toList.mergeSort (fun A B ↦ blockMin A ≤ blockMin B)).Pairwise
        (fun A B ↦ blockMin A < blockMin B) := by
      have h_sorted_min :
        ∀ A B : Finset ℕ,
          A ∈ P.parts.toList → B ∈ P.parts.toList → A ≠ B → blockMin A ≠ blockMin B := by
        intros A B hA hB hAB h_eq_min
        have h_disjoint : Disjoint A B := by
          have := P.FP.disjoint
          aesop
        have h_nonempty : A.Nonempty ∧ B.Nonempty := by
          have := P.FP.nonempty_of_mem_parts (Finset.mem_toList.mp hA)
          have := P.FP.nonempty_of_mem_parts (Finset.mem_toList.mp hB)
          aesop
        have h_min_eq : A.min' h_nonempty.left = B.min' h_nonempty.right := by
          unfold blockMin at h_eq_min
          aesop
        have h_contradiction : ∃ x, x ∈ A ∧ x ∈ B := by
          exact ⟨_, min'_mem _ h_nonempty.1, h_min_eq ▸ min'_mem _ h_nonempty.2⟩
        exact absurd h_contradiction
            (by exact fun ⟨x, hx₁, hx₂⟩ ↦ Finset.disjoint_left.mp h_disjoint hx₁ hx₂)
      have h_sorted_min :
        List.Pairwise (fun A B ↦ blockMin A ≤ blockMin B)
          (P.parts.toList.mergeSort (fun A B ↦ blockMin A ≤ blockMin B)) :=
        by exact pairwise_mergeSort_blockMin_le P.parts.toList
      rw [pairwise_iff_get] at *
      intros i j hij
      refine' lt_of_le_of_ne (h_sorted_min i j hij) _
      apply_assumption
      · exact List.mem_mergeSort.mp (get_mem _ _)
      · exact List.mem_mergeSort.mp (get_mem _ _)
      · intro h_eq
        have :=
          List.nodup_iff_injective_get.mp
            (show Nodup (P.parts.toList.mergeSort fun A B ↦ decide (blockMin A ≤ blockMin B)) from
              ?_)
            h_eq
        aesop
        rw [nodup_mergeSort]
        exact nodup_toList _
    convert h_sorted_min.map _ using 1
    any_goals tauto
  have h_blockMinima_head : P.blockMinima.head! = 1 := by
    -- By definition of `blockMinima`, we know that `blockMinima` contains 1.
    have h_blockMinima_contains_one : 1 ∈ P.blockMinima := by
      have h_blockMinima_contains_one : ∃ B ∈ P.parts, blockMin B = 1 := by
        have h_blockMinima_contains_one : 1 ∈ Icc 1 n := by
          have := P.blocks_card
          have hbl : P.blockMinima.length = P.parts.card := by
            simp [NC.blockMinima, NC.blocksByMin, length_mergeSort]
          have : 0 < n := P.parts_pos_iff.mp (by omega)
          simp_all +arith +decide
        have := P.FP.exists_mem h_blockMinima_contains_one
        obtain ⟨B, hB₁, hB₂⟩ := this
        use B
        simp_all +decide [blockMin]
        split_ifs <;> simp_all +decide [min']
        exact le_antisymm (inf'_le _ hB₂)
            (le_inf' _ _ fun x hx ↦
              Nat.succ_le_of_lt
                (show x > 0 from
                  Nat.pos_of_ne_zero fun h ↦ by
                    have := P.FP.le hB₁ hx
                    aesop))
      obtain ⟨B, hB₁, hB₂⟩ := h_blockMinima_contains_one
      simp_all +decide [NC.blockMinima]
      have h_blockMinima_contains_one :
        B ∈ P.parts.toList.mergeSort (fun A B ↦ blockMin A ≤ blockMin B) := by aesop
      exact ⟨B, h_blockMinima_contains_one, hB₂⟩
    have h_blockMinima_head : ∀ x ∈ P.blockMinima, x ≥ 1 := by
      intro x hx
      obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, blockMin B = x := by
        unfold NC.blockMinima at hx
        simp +zetaDelta at *
        obtain ⟨B, hB₁, hB₂⟩ := hx
        use B
        simp_all +decide [NC.blocksByMin]
      have h_blockMin_ge_one : ∀ B ∈ P.parts, ∀ x ∈ B, 1 ≤ x := by
        exact fun B hB x hx ↦ Finset.mem_Icc.mp (P.FP.le hB hx) |>.1
      unfold blockMin at hB
      aesop
    rcases h : P.blockMinima <;> simp_all +decide [List.pairwise_cons]
    grind
  have h_telescope :
    ∀ {l : List ℕ},
      List.Pairwise (· < ·) l →
        l ≠ [] →
          ∀ r < l.length - 1,
            (take (r + 1) (List.map (fun (a, b) ↦ b - a) (zip l l.tail))).sum = l[r + 1]! - l[0]! := by
    intros l hl hl_nonempty r hr
    induction' r with r ih generalizing l
    · rcases l with (_ | ⟨a, _ | ⟨b, l⟩⟩) <;> simp_all +decide [zip]
    · rcases l with (_ | ⟨x, _ | ⟨y, l⟩⟩) <;> simp_all +decide
      specialize @ih (y :: l)
      simp_all +decide [List.pairwise_cons]
      rw [tsub_add_eq_add_tsub]
      · rw [Nat.add_sub_of_le (le_of_lt (hl.2.1 _ (by simp)))]
      · linarith
  specialize @h_telescope (P.blockMinima ++ [n + 1])
  simp_all +decide [pairwise_append]
  have h_blockMinima_le_n : ∀ a ∈ P.blockMinima, a ≤ n := by
    intro a ha
    have h_blockMin_le_n : ∀ B ∈ P.parts.toList, blockMin B ≤ n := by
      intro B hB
      have h_blockMin_le_n : ∀ x ∈ B, x ≤ n := by
        have := P.FP.le (Finset.mem_toList.mp hB)
        exact fun x hx ↦ Finset.mem_Icc.mp (this hx) |>.2
      by_cases hB_empty : B.Nonempty
      · exact h_blockMin_le_n _ (min'_mem _ hB_empty) |>
            le_trans (by
                unfold blockMin
                aesop)
      · unfold blockMin
        aesop
    have h_blockMin_le_n : ∀ B ∈ P.blocksByMin, blockMin B ≤ n := by
      intro B hB
      exact (by
          unfold NC.blocksByMin at hB
          simp_all +decide [mem_mergeSort])
    unfold NC.blockMinima at ha
    aesop
  unfold NC.minimumGaps
  simp_all +decide [zip]
  specialize h_telescope r (by linarith)
  simp_all +decide [take_add_one]
  convert h_telescope using 2
  · grind
  · cases h : P.blockMinima <;> aesop

/-- blockMinima and blockMaxima have the same length. -/
lemma blockMinima_length (P : NC n k) : P.blockMinima.length = P.blockMaxima.length := by
  simp [blockMinima, blocksByMin, blockMaxima, sorted_blocks_length, length_mergeSort]
  have := P.blocks_card
  omega

/-- For any block B of P with blockMin B ≥ m and block_max B ≤ c, we have m ≤ c. -/
lemma blockMin_le_blockMax_of_mem (P : NC n k) (B : Finset ℕ) (hB : B ∈ P.parts) :
    blockMin B ≤ block_max B := by
  have hne := P.FP.nonempty_of_mem_parts hB
  simp [blockMin, block_max, dif_pos hne]
  exact min'_le _ _ (max'_mem _ hne)

/-- The number of blocks with block_max ≤ c equals the position of c in the sorted maxima list.
-/
lemma count_blocks_max_le (P : NC n k) (r : ℕ) (hr : r < P.blockMaxima.length) :
    (P.parts.filter (fun B ↦ decide (block_max B ≤ P.blockMaxima[r]))).card = r + 1 := by
  -- Since `blockMaxima` is strictly increasing, the number of elements in `P.blockMaxima` that are less than or equal to `P.blockMaxima[r]` is exactly `r + 1`.
  have h_card_le :
    (P.sorted_blocks.filter (fun B ↦ block_max B ≤ P.blockMaxima[r])).length = r + 1 := by
    have h_filter :
      ∀ {l : List (Finset ℕ)},
        l.length > 0 →
          List.IsChain (· < ·) (l.map block_max) →
            ∀ r < l.length,
              (List.filter (fun B ↦ block_max B ≤ (l.map block_max)[r]!) l).length = r + 1 := by
      intros l hl hchain r hr
      induction' l with B l ih generalizing r <;> simp_all +decide [List.map]
      rcases r with (_ | r) <;> simp_all +decide [List.filter_cons]
      · intro a ha
        have := List.isChain_iff_pairwise.mp hchain
        simp_all +decide [List.pairwise_cons]
      · split_ifs <;> simp_all +arith +decide
        · exact ih (by linarith) (by exact List.isChain_cons.mp hchain |>.2) r hr
        · have := List.isChain_iff_pairwise.mp hchain
          simp_all +decide [List.pairwise_cons]
          exact absurd (this.1 _ (show l[r] ∈ l from by simp)) (by linarith)
    convert h_filter _ _ r _
    · simp +decide [NC.blockMaxima]
      grind +splitImp
    · have := P.blockMaxima_length_add
      have := P.sorted_blocks_length_add
      omega
    · convert P.blockMaxima_strict_chain using 1
    · convert hr using 1
      unfold NC.blockMaxima
      aesop
        -- Since `sorted_blocks` is a permutation of `P.parts.toList`, the number of elements in `P.parts` that are less than or equal to `P.blockMaxima[r]` is the same as the number of elements in `sorted_blocks` that are less than or equal to `P.blockMaxima[r]`.
  have h_perm :
    (P.parts.toList.filter (fun B ↦ block_max B ≤ P.blockMaxima[r])).length =
      (P.sorted_blocks.filter (fun B ↦ block_max B ≤ P.blockMaxima[r])).length := by
    have h_perm : Perm P.parts.toList P.sorted_blocks := by
      convert P.sorted_blocks_toList_Perm.symm using 1
    exact h_perm.filter _ |> Perm.length_eq
  convert h_perm.trans h_card_le using 1
  rw [← Multiset.coe_card]
  rw [← Multiset.toFinset_card_of_nodup] <;> norm_num [nodup_toList]
  exact Nodup.filter _ (nodup_toList _)

/-- The number of blocks with blockMin < m equals the position of m in the sorted minima list.
-/
lemma count_blocks_min_lt (P : NC n k) (r : ℕ) (hr : r < P.blockMinima.length) :
    (P.parts.filter (fun B ↦ decide (blockMin B < P.blockMinima[r]))).card = r := by
  have h_sorted_blocks : List.Pairwise (· < ·) P.blockMinima := by
    have h_sorted_blocks : List.Pairwise (fun x y ↦ blockMin x ≤ blockMin y) P.blocksByMin := by
      have h_sorted_blocks :
        List.Pairwise (fun x y ↦ blockMin x ≤ blockMin y)
          (P.parts.toList.mergeSort (fun x y ↦ blockMin x ≤ blockMin y)) :=
        by exact pairwise_mergeSort_blockMin_le P.parts.toList
      exact h_sorted_blocks
    have h_unique_minima :
      ∀ B₁ B₂ : Finset ℕ, B₁ ∈ P.parts → B₂ ∈ P.parts → B₁ ≠ B₂ → blockMin B₁ ≠ blockMin B₂ := by
      intros B₁ B₂ hB₁ hB₂ hne h_eq_min
      have h_inter : B₁ ∩ B₂ ≠ ∅ := by
        have h_inter : blockMin B₁ ∈ B₁ ∧ blockMin B₂ ∈ B₂ := by
          have := P.FP.nonempty_of_mem_parts hB₁
          have := P.FP.nonempty_of_mem_parts hB₂
          simp_all +decide [blockMin]
          exact ⟨h_eq_min ▸ min'_mem _ _, min'_mem _ _⟩
        exact
          Nonempty.ne_empty ⟨blockMin B₁, Finset.mem_inter.mpr ⟨h_inter.1, h_eq_min ▸ h_inter.2⟩⟩
      have := P.FP.disjoint hB₁ hB₂ hne
      simp_all +decide [disjoint_iff_inter_eq_empty]
    have h_unique_minima : Nodup (P.blocksByMin.map blockMin) := by
      have h_unique_minima : Nodup P.blocksByMin := by
        have h_unique_minima : Nodup (P.parts.toList) := by exact nodup_toList _
        convert Perm.nodup_iff (mergeSort_perm _ _) |>.2 h_unique_minima using 1
      rw [nodup_map_iff_inj_on]
      · have h_unique_minima : ∀ B : Finset ℕ, B ∈ P.blocksByMin → B ∈ P.parts := by
          unfold NC.blocksByMin
          aesop
        exact fun x hx y hy hxy ↦
          not_not.1 fun h ↦
            ‹∀ B₁ B₂ : Finset ℕ, B₁ ∈ P.parts → B₂ ∈ P.parts → B₁ ≠ B₂ → blockMin B₁ ≠ blockMin B₂›
              x y (h_unique_minima x hx) (h_unique_minima y hy) h hxy
      · assumption
    rw [pairwise_iff_get] at *
    intro i j hij
    have :=
      h_sorted_blocks ⟨i, by exact i.2.trans_le (by simp +decide [NC.blockMinima])⟩
        ⟨j, by exact j.2.trans_le (by simp +decide [NC.blockMinima])⟩ hij
    have := List.nodup_iff_injective_get.mp h_unique_minima
    all_goals generalize_proofs at *
    exact lt_of_le_of_ne
        (by simpa [NC.blockMinima] using ‹blockMin P.blocksByMin[↑i] ≤ blockMin P.blocksByMin[↑j]›)
        (by simpa [NC.blockMinima] using fun h ↦ hij.ne <| this h)
  have h_count :
    (P.parts.filter (fun B ↦ blockMin B < P.blockMinima[r])).card =
      (P.blocksByMin.filter (fun B ↦ blockMin B < P.blockMinima[r])).length := by
    have h_perm : Perm P.parts.toList P.blocksByMin := by exact Perm.symm (mergeSort_perm _ _)
    have h_count :
      (P.parts.filter (fun B ↦ blockMin B < P.blockMinima[r])).card =
        (P.parts.toList.filter (fun B ↦ blockMin B < P.blockMinima[r])).length := by
      rw [← Multiset.coe_card]
      rw [← Multiset.toFinset_card_of_nodup] <;> norm_num [nodup_toList]
      exact Nodup.filter _ (nodup_toList _)
    rw [h_count, h_perm.filter _ |> Perm.length_eq]
  have h_count :
    (P.blocksByMin.filter (fun B ↦ blockMin B < P.blockMinima[r])).length =
      (P.blockMinima.filter (fun x ↦ x < P.blockMinima[r])).length := by
    unfold NC.blockMinima
    rw [List.filter_map]
    rw [length_map]
    rfl
  have h_count :
    ∀ {l : List ℕ},
      List.Pairwise (· < ·) l →
        ∀ r, r < l.length → (List.filter (fun x ↦ x < l[r]!) l).length = r := by
    intros l hl r hr
    induction' r with r ih generalizing l
    · rcases l with (_ | ⟨x, _ | ⟨y, l⟩⟩) <;> simp_all +decide [List.pairwise_cons]
      exact ⟨le_of_lt hl.1.1, fun a ha ↦ le_of_lt (hl.1.2 a ha)⟩
    · rcases l with (_ | ⟨x, l⟩) <;> simp_all +decide [List.pairwise_cons]
  grind

/-- In any partition of {1,...,n} into h blocks, if c_0 < ⋯ < c_{h-1} are the
    sorted maxima and m_0 < ⋯ < m_{h-1} are the sorted minima, then for all
    r < h, the (r+1)-th entry of (blockMinima ++ [n+1]) is ≤ blockMaxima[r] + 1.
-/
lemma blockMin_le_blockMax_succ (P : NC n k) (r : ℕ) (hr : r < P.blockMaxima.length) :
    (P.blockMinima ++ [n + 1]).get
        ⟨r + 1, by
          rw [length_append, P.blockMinima_length]
          simp
          omega⟩ ≤
      P.blockMaxima[r] + 1 := by
  rcases eq_or_ne n 0 with rfl | hn <;> simp_all +decide
  · -- Since $n = 0$, the only possible block is the empty set, and thus the minimum and maximum elements are both 0.
    have h_empty : P.parts = ∅ := by
      exact eq_empty_of_forall_notMem fun x hx ↦ by
          have := P.le hx
          aesop
    have : P.sorted_blocks = [] := by simp [sorted_blocks, h_empty]
    have hbm : P.blockMaxima = [] := by simp [NC.blockMaxima, this]
    exact absurd hr (by simp [hbm])
  · by_cases hr' : r + 1 < P.blockMinima.length
    · -- Let S = {B ∈ P.parts | block_max B ≤ blockMaxima[r]} and T = {B ∈ P.parts | blockMin B < blockMinima[r+1]}.
      set S := P.parts.filter (fun B ↦ block_max B ≤ P.blockMaxima[r])
      set T :=
        P.parts.filter
          (fun B ↦ blockMin B < P.blockMinima[r + 1])
            -- If S ⊆ T, then every block with max ≤ blockMaxima[r] also has min < blockMinima[r+1].
      by_cases hST : S ⊆ T
      · -- Since S = T, all elements of {1,...,blockMinima[r+1]-1} are in blocks of T.
        have h_all_in_T : ∀ x ∈ Icc 1 (P.blockMinima[r + 1] - 1), ∃ B ∈ T, x ∈ B := by
          intro x hx
          obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, x ∈ B := by
            have :=
              P.FP.exists_mem
                (show x ∈ Icc 1 n from
                  Finset.mem_Icc.mpr
                    ⟨Finset.mem_Icc.mp hx |>.1,
                      Nat.le_trans (Finset.mem_Icc.mp hx |>.2)
                        (Nat.sub_le_of_le_add <| by
                          linarith [show P.blockMinima[r + 1] ≤ n from by
                              have h_blockMin_le_n : ∀ B ∈ P.parts, blockMin B ≤ n := by
                                intros B hB
                                have hB_subset : B ⊆ Icc 1 n := by exact P.FP.le hB
                                unfold blockMin
                                by_cases h : B.Nonempty <;> simp_all +decide [subset_iff]
                                exact hB_subset (min'_mem _ h) |>.2
                              have h_blockMin_le_n : ∀ B ∈ P.blocksByMin, blockMin B ≤ n := by
                                intro B hB
                                exact h_blockMin_le_n B (by
                                      unfold NC.blocksByMin at hB
                                      aesop)
                              unfold NC.blockMinima
                              aesop])⟩)
            aesop
          have hB_T : B ∈ T := by
            have hB_T : blockMin B ≤ x := by
              unfold blockMin
              split_ifs <;> [exact min'_le _ _ hB.2;
                exact absurd (nonempty_of_ne_empty (by aesop_cat : B ≠ ∅)) (by aesop_cat)]
            grind
          use B, hB_T, hB.right
        have h_all_in_S : ∀ x ∈ Icc 1 (P.blockMinima[r + 1] - 1), ∃ B ∈ S, x ∈ B := by
          have h_card_eq : S.card = T.card := by
            have h_card_eq : S.card = r + 1 ∧ T.card = r + 1 := by
              exact ⟨by simpa using count_blocks_max_le P r hr, by
                  simpa using count_blocks_min_lt P (r + 1) hr'⟩
            grind +qlia
          have := eq_of_subset_of_card_le hST
          aesop
            -- Since S = T, all elements of {1,...,blockMinima[r+1]-1} are in blocks of S, and thus ≤ blockMaxima[r].
        have h_all_le_blockMaxima : ∀ x ∈ Icc 1 (P.blockMinima[r + 1] - 1), x ≤ P.blockMaxima[r] := by
          intros x hx
          obtain ⟨B, hB_S, hxB⟩ := h_all_in_S x hx
          have hB_max : block_max B ≤ P.blockMaxima[r] := by aesop
          exact le_trans (le_max' _ _ hxB) (by
                unfold block_max at hB_max
                aesop)
        contrapose! h_all_le_blockMaxima
        simp +zetaDelta at *
        exact ⟨P.blockMaxima[r] + 1,
            ⟨Nat.succ_pos _,
              Nat.le_sub_one_of_lt <| by
                rw [getElem_append] at h_all_le_blockMaxima
                aesop⟩,
            Nat.lt_succ_self _⟩
      · obtain ⟨B, hB⟩ : ∃ B ∈ S, B ∉ T := by exact Finset.not_subset.mp hST
        simp +zetaDelta at *
        rw [getElem_append]
        norm_num
        split_ifs
        linarith [hB.2 hB.1.1, blockMin_le_blockMax_of_mem P B hB.1.1]
    · rw [getElem_append_right] <;> simp_all +decide
      have h_last : P.blockMaxima.getLastD 0 = n := by
        haveI : NeZero n := ⟨hn⟩
        exact blockMaxima_last P
      grind +suggestions

/-- For any partition of {1,...,n}, the r-th largest maximum c_r is at least
    as large as the partial sum g_1 + ... + g_r of the minimum-gap sequence. -/
lemma blockMaxima_ge_partial_gaps (P : NC n k) (r : ℕ) (hr : r < P.blockMaxima.length) :
    (P.minimumGaps.take (r + 1)).sum ≤ P.blockMaxima[r] := by
  have hlen : r + 1 ≤ P.blockMinima.length := by
    rw [P.blockMinima_length]
    omega
  have h1 := P.minimumGaps_partial_sum r hlen
  have h2 := P.blockMin_le_blockMax_succ r hr
  simp [get_eq_getElem] at h2
  omega

set_option maxHeartbeats 400000 in
/-- The final available set of forwardAux for an NC partition is empty.
-/
lemma forwardAux_final_empty_NC (P : NC n k) : (forwardAux 0 P.blockMaxima P.minimumGaps ∅).2 = ∅ := by
  by_contra h_nonempty
  have h_union_eq :
    (P.forwardBlocks.foldl (· ∪ ·) ∅) ∪ (forwardAux 0 P.blockMaxima P.minimumGaps ∅).2 = Icc 1 n := by
    convert forwardAux_covers 0 P.blockMaxima P.minimumGaps ∅ _ _ _ using 1
    · by_cases hn : 1 ≤ n <;> simp_all +decide
      · rw [show P.blockMaxima.getLast?.getD 0 = n from ?_]
        · grind +splitIndPred
        · haveI : NeZero n := ⟨by omega⟩
          convert blockMaxima_last P using 1
          cases h : P.blockMaxima <;> aesop
      · -- n = 0 case: parts might be empty
        have h_empty : P.parts = ∅ := by
          exact eq_empty_of_forall_notMem fun x hx ↦ by
              have := P.le hx
              simp_all
        simp_all +decide [NC.blockMaxima, sorted_blocks, minimumGaps, NC.blockMinima,
          NC.blocksByMin]
    · rw [minimumGaps_length]
    · exact P.blockMaxima_chain
    · exact Nat.zero_le _
  have h_card_eq :
    (P.forwardBlocks.foldl (· ∪ ·) ∅).card + (forwardAux 0 P.blockMaxima P.minimumGaps ∅).2.card =
      n := by
    rw [← card_union_of_disjoint, h_union_eq]
    · norm_num
    · have h_disjoint :
        ∀ B ∈ P.forwardBlocks, Disjoint B (forwardAux 0 P.blockMaxima P.minimumGaps ∅).2 := by
        apply forwardAux_disjoint_final
        · norm_num
        · exact P.blockMaxima_chain
        · exact Nat.zero_le _
      have h_disjoint :
        ∀ {l : List (Finset ℕ)},
          (∀ B ∈ l, Disjoint B (forwardAux 0 P.blockMaxima P.minimumGaps ∅).2) →
            Disjoint (l.foldl (· ∪ ·) ∅) (forwardAux 0 P.blockMaxima P.minimumGaps ∅).2 := by
        intros l hl
        induction' l using reverseRecOn with l ih <;> aesop
      exact h_disjoint
          ‹_›
            -- Since the blocks are pairwise disjoint, the cardinality of their union is the sum of their cardinalities.
  have h_card_union : (P.forwardBlocks.foldl (· ∪ ·) ∅).card = (P.forwardBlocks.map card).sum := by
    have h_card_union :
      ∀ (l : List (Finset ℕ)),
        l.Pairwise (fun a b ↦ _root_.Disjoint a b) → (l.foldl (· ∪ ·) ∅).card = (l.map card).sum := by
      intro l hl
      induction' l using reverseRecOn with l ih <;> simp_all +decide [Finset.disjoint_left]
      rw [card_union_of_disjoint]
      · rw [pairwise_append] at hl
        aesop
      · simp_all +decide [pairwise_append, _root_.Disjoint]
        intro x hx₁ hx₂
        ext y
        simp_all +decide [subset_iff]
        contrapose! hx₂
        have h_exists :
          ∀ {l : List (Finset ℕ)},
            (∀ a ∈ l, ∀ ⦃a_2 : ℕ⦄, a_2 ∈ a → a_2 ∉ ih) →
              ∀ x ∈ foldl (fun x1 x2 ↦ x1 ∪ x2) ∅ l, x ∉ ih := by
          intros l hl x hx
          induction' l using reverseRecOn with l ih <;> simp_all +decide
          grind
        exact ⟨y, hx₂, h_exists hl.2 y (hx₁ hx₂)⟩
    apply h_card_union
    apply forwardAux_pairwise_disjoint
    · norm_num
    · rw [minimumGaps_length]
    · exact P.blockMaxima_chain
    · exact Nat.zero_le _
  have h_card_ge :
    (P.forwardBlocks.map card).sum ≥ (P.minimumGaps.take (P.forwardBlocks.length)).sum := by
    have h_card_ge :
      ∀ (cs gs : List ℕ) (A : Finset ℕ) (prev : ℕ),
        (prev :: cs).IsChain (· < ·) →
          cs.length = gs.length →
            (∀ a ∈ A, a ≤ prev) →
              (∀ r < cs.length, (A.card + (cs[r]! - prev) ≥ (gs.take (r + 1)).sum)) →
                (forwardAux prev cs gs A).1.map card = gs.take (forwardAux prev cs gs A).1.length := by
      intros cs gs A prev h_mono h_len h_le h_ge
      induction' cs with c cs ih generalizing gs A prev <;> simp_all +decide
      · cases gs <;> trivial
      · rcases gs with (_ | ⟨g, gs⟩) <;> simp_all +decide
        have h_card_ge : (takeLargest g (A ∪ Ioc prev c)).card = g := by
          apply takeLargest_card
          specialize h_ge 0
          simp_all +decide [take]
          rw [card_union_of_disjoint]
          · simp +zetaDelta at *
            exact h_ge
          · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
                not_lt_of_ge (h_le x hx₁) (Finset.mem_Ioc.mp hx₂ |>.1)
        specialize
          ih gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c)) c (by exact h_mono.2) rfl (by
              simp +zetaDelta at *
              rintro a (ha | ha) ha' <;> [exact le_trans (h_le a ha) (le_of_lt h_mono.1);
                exact ha.2]) (by
              intro r hr
              specialize h_ge (r + 1) (by linarith)
              simp_all +decide [take]
              rw [card_sdiff]
              rw [show
                  takeLargest g (A ∪ Ioc prev c) ∩ (A ∪ Ioc prev c) = takeLargest g (A ∪ Ioc prev c)
                  from Finset.inter_eq_left.mpr <| takeLargest_subset _ _]
              simp_all +decide
              rw [show #(A ∪ Ioc prev c) = #A + (c - prev) from ?_]
              · bv_omega
              · rw [card_union_of_disjoint] <;> norm_num [Finset.disjoint_left, h_le]
                grind)
        simp_all +decide
        simp_all +decide [forwardAux]
    specialize h_card_ge P.blockMaxima P.minimumGaps ∅ 0
    simp_all +decide [NC.forwardBlocks]
    rw [h_card_ge]
    any_goals rw [minimumGaps_length]
    · exact List.isChain_cons.mpr
          ⟨by
            cases h : P.blockMaxima <;> simp_all +decide [isChain_cons_cons]
            exact Nat.pos_of_ne_zero (by
                  rintro rfl
                  exact absurd (blockMaxima_head_pos P) (by aesop_cat)),
            P.blockMaxima_strict_chain⟩
    · intro r hr
      have := blockMaxima_ge_partial_gaps P r (by linarith [minimumGaps_length P])
      rw [take_add_one] at this
      aesop
  have h_card_ge : (P.minimumGaps.take (P.forwardBlocks.length)).sum = (P.minimumGaps).sum := by
    have h_card_ge : P.forwardBlocks.length = P.minimumGaps.length := by
      convert forwardAux_length 0 P.blockMaxima P.minimumGaps ∅ using 1
      grind +suggestions
    rw [h_card_ge, take_length]
  linarith [minimumGaps_sum P, Finset.card_pos.mpr (nonempty_of_ne_empty h_nonempty)]

/-- The forward blocks cover Icc 1 n.
-/
lemma forwardBlocks_sup (P : NC n k) : P.forwardBlocks.toFinset.sup id = Icc 1 n := by
  by_cases hn : 1 ≤ n
  · convert forwardAux_covers 0 P.blockMaxima P.minimumGaps ∅ _ _ _ using 1
    · rw [list_toFinset_sup_eq_foldl]
      rw [forwardAux_final_empty_NC]
      aesop
    · haveI : NeZero n := ⟨by omega⟩
      rw [blockMaxima_last P]
      aesop
    · rw [minimumGaps_length]
    · exact P.blockMaxima_chain
    · exact Nat.zero_le _
  · have hn0 : n = 0 := by omega
    subst hn0
    have h_empty : P.parts = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        have := P.nonempty_of_mem_parts hx
        obtain ⟨a, ha⟩ := this
        exact absurd (P.le hx ha) (by simp)
    have h1 : P.sorted_blocks = [] := by simp [sorted_blocks, h_empty]
    have h2 : P.blockMaxima = [] := by simp [NC.blockMaxima, h1]
    have h3 : P.blocksByMin = [] := by simp [NC.blocksByMin, h_empty]
    have h4 : P.blockMinima = [] := by simp [NC.blockMinima, h3]
    have h5 : P.minimumGaps = [] := by simp [NC.minimumGaps, h4]
    simp_all [forwardBlocks, forwardAux]

/-- No forward block is empty.
-/
lemma forwardBlocks_bot_notMem (P : NC n k) : ∅ ∉ P.forwardBlocks.toFinset := by
  have h_forward_blocks_nonempty : ∀ Q ∈ P.forwardBlocks, Q.Nonempty := by
    by_cases hn : 1 ≤ n
    · apply forwardAux_blocks_nonempty
      · have h_blockMaxima_strict_chain : P.blockMaxima.IsChain (· < ·) := by
          -- Apply the lemma that states the blockMaxima is strictly increasing.
          apply blockMaxima_strict_chain
        exact List.isChain_cons.mpr
            ⟨by
              have := blockMaxima_head_pos P
              cases h : P.blockMaxima <;> aesop, h_blockMaxima_strict_chain⟩
      · rw [minimumGaps_length, blockMaxima_length]
      · -- Apply the lemma that states every element in the minimumGaps list is positive.
        apply minimumGaps_pos
    · have hn0 : n = 0 := by omega
      subst hn0
      have h_empty : P.parts = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ by
          have := P.nonempty_of_mem_parts hx
          obtain ⟨a, ha⟩ := this
          exact absurd (P.le hx ha) (by simp)
      have : P.sorted_blocks = [] := by simp [sorted_blocks, h_empty]
      have : P.blockMaxima = [] := by simp [NC.blockMaxima, this]
      have : P.blocksByMin = [] := by simp [NC.blocksByMin, h_empty]
      have : P.blockMinima = [] := by simp [NC.blockMinima, this]
      have : P.minimumGaps = [] := by simp [NC.minimumGaps, this]
      simp_all [forwardBlocks, forwardAux]
  exact fun h ↦ by
    obtain ⟨x, hx⟩ := h_forward_blocks_nonempty ∅ (by simpa using h)
    contradiction

/-- Elements of the r-th output block of forwardAux are ≤ cs[r].
-/
lemma forwardAux_elem_le_nth (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a ≤ prev)
    (hmono : cs.IsChain (· ≤ ·)) (hprev : prev ≤ cs.headD prev) (r : ℕ)
    (hr : r < (forwardAux prev cs gs A).1.length) (x : ℕ)
    (hx : x ∈ (forwardAux prev cs gs A).1[r]) :
    x ≤
      cs[r]'(by
          rw [forwardAux_length] at hr
          omega) := by
  revert x
  induction' r with r ih generalizing prev cs gs A
  · rcases cs with (_ | ⟨c, cs⟩) <;> rcases gs with (_ | ⟨g, gs⟩) <;> simp_all +decide
    · contradiction
    · cases hr
    · cases hr
    · exact fun x hx ↦ by
        have := takeLargest_subset g (A ∪ Ioc prev c) hx
        exact this |> fun h ↦ by
            cases Finset.mem_union.mp h <;> [exact le_trans (hA _ ‹_›) hprev;
              exact Finset.mem_Ioc.mp ‹_› |>.2]
  · rcases cs with (_ | ⟨c, cs⟩) <;> rcases gs with (_ | ⟨g, gs⟩) <;> simp_all +decide [forwardAux]
    · tauto
    · tauto
    · tauto
    · apply ih
      · grind
      · exact List.isChain_cons.mp hmono |>.2
      · cases cs <;> simp_all +decide

/-- In forwardAux, if b appears in a later block Q_s (s > r) and b ≤ cs[r],
    then b ≤ every element of the earlier block Q_r.
    This is because b was in the pool at step r but not selected.
-/
lemma forwardAux_crossing_impossible (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a ≤ prev) (hmono : (prev :: cs).IsChain (· < ·)) (hlen : cs.length = gs.length)
    (hpos : ∀ g ∈ gs, 0 < g) (r s : ℕ) (hrs : r < s) (hr : r < (forwardAux prev cs gs A).1.length)
    (hs : s < (forwardAux prev cs gs A).1.length) (b : ℕ) (hb : b ∈ (forwardAux prev cs gs A).1[s])
    (hb_le :
      b ≤
        cs[r]'(by
            rw [forwardAux_length] at hr
            omega))
    (a : ℕ) (ha : a ∈ (forwardAux prev cs gs A).1[r]) : b ≤ a := by
  induction' cs with c cs ih generalizing gs prev A r s
  · cases gs <;> trivial
  · rcases gs with (_ | ⟨g, gs⟩) <;> simp_all +decide [forwardAux]
    · cases hlen
    · rcases r with (_ | r) <;> rcases s with (_ | s) <;> simp_all +decide
      · have hb_in_pool : b ∈ (A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c) := by
          have hb_in_pool :
            b ∈
              (forwardAux c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))).1.foldl
                (· ∪ ·) ∅ := by
            have hb_in_pool :
              ∀ {l : List (Finset ℕ)} {x : Finset ℕ}, x ∈ l → ∀ b ∈ x, b ∈ l.foldl (· ∪ ·) ∅ := by
              intros l x hx b hb
              induction' l using reverseRecOn with l IH <;> aesop
            exact hb_in_pool (getElem_mem _) _ hb
          have hb_in_pool :
            b ∈
              (forwardAux c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))).1.foldl
                  (· ∪ ·) ∅ ∪
                (forwardAux c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))).2 :=
            by exact Finset.mem_union_left _ hb_in_pool
          rw [forwardAux_covers] at hb_in_pool
          · grind +splitImp
          · simpa using hlen
          · exact hmono.2.tail.imp fun _ _ hxy ↦ le_of_lt hxy
          · cases cs with
            | nil => simp
            | cons d ds => exact le_of_lt hmono.2.rel_head
        exact takeLargest_le_of_not_mem _ _ _ _ (Finset.mem_sdiff.mp hb_in_pool |>.1)
            (Finset.mem_sdiff.mp hb_in_pool |>.2) ha
      · contrapose! ih
        refine'
            ⟨c, gs, (A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c), _, _, _, _, r, s, hrs, _⟩ <;>
          try simp_all +decide
        · grind
        · grind
        · grind +locals

/-- The forward map produces a noncrossing partition.
-/
lemma forwardBlocks_noncrossing (P : NC n k) :
    IsNoncrossing
      ⟨P.forwardBlocks.toFinset, P.forwardBlocks_supIndep, P.forwardBlocks_sup,
        P.forwardBlocks_bot_notMem⟩ := by
  unfold IsNoncrossing
  simp +zetaDelta at *
  intros B₁ hB₁ B₂ hB₂ hne a ha c hc b hb d hd hab hbc
  have h_cross : b ≤ a ∨ d ≤ c := by
    have h_cross :
      ∀ (r s : ℕ) (hr : r < s) (hr' : r < (P.forwardBlocks).length)
        (hs' : s < (P.forwardBlocks).length),
        ∀ (b : ℕ) (hb : b ∈ (P.forwardBlocks)[s]!),
          ∀ (a : ℕ) (ha : a ∈ (P.forwardBlocks)[r]!), b ≤ (P.blockMaxima)[r]! → b ≤ a := by
      intros r s hrs hr hs b hb a ha hb_le
      apply forwardAux_crossing_impossible
      rotate_left
      rotate_left
      exact fun g hg ↦ minimumGaps_pos P g hg
      exact hrs
      rotate_left
      rotate_left
      rotate_left
      exact 0
      exact P.blockMaxima
      exact ∅
      grind +suggestions
      all_goals norm_cast
      · have := blockMaxima_strict_chain P
        exact List.isChain_cons.mpr
            ⟨by
              rcases n with (_ | _ | n) <;> simp_all +decide
              · have := P.blocks_card
                simp_all +decide [NC.forwardBlocks]
                grind +suggestions
              · have := blockMaxima_head_pos P
                aesop
              · have := blockMaxima_head_pos P
                aesop, this⟩
      · grind +locals
      · grind
      · grind +locals
    obtain ⟨r, hr⟩ : ∃ r, r < (P.forwardBlocks).length ∧ B₁ = (P.forwardBlocks)[r]! := by
      obtain ⟨r, hr⟩ := List.mem_iff_get.mp hB₁
      use r
      aesop
    obtain ⟨s, hs⟩ : ∃ s, s < (P.forwardBlocks).length ∧ B₂ = (P.forwardBlocks)[s]! := by
      obtain ⟨s, hs⟩ := List.mem_iff_get.mp hB₂
      use s
      aesop
    by_cases hrs : r < s
    · have h_cross : c ≤ (P.blockMaxima)[r]! := by
        convert forwardAux_elem_le_nth 0 P.blockMaxima P.minimumGaps ∅ _ _ _ r hr.1 c _
        grind
        · norm_num
        · exact P.blockMaxima_chain
        · exact Nat.zero_le _
        · aesop
      grind
    · have h_cross : d ≤ (P.blockMaxima)[s]! := by
        have h_cross :
          ∀ (r : ℕ) (hr : r < (P.forwardBlocks).length),
            ∀ (x : ℕ) (hx : x ∈ (P.forwardBlocks)[r]!), x ≤ (P.blockMaxima)[r]! := by
          intros r hr x hx
          convert forwardAux_elem_le_nth 0 P.blockMaxima P.minimumGaps ∅ _ _ _ r hr x _
          all_goals norm_num
          grind
          · exact P.blockMaxima_chain
          · grind +locals
        exact h_cross s hs.1 d (hs.2 ▸ hd)
      grind
  exact h_cross.resolve_left (not_le_of_gt hab)

/-- The forward map produces the right number of blocks.
-/
lemma forwardBlocks_card (P : NC n k) : P.forwardBlocks.toFinset.card + k = n + 1 := by
  rw [toFinset_card_of_nodup]
  · have : P.forwardBlocks.length = P.blockMaxima.length := by
      rw [forwardBlocks, forwardAux_length, minimumGaps_length, min_self]
    rw [this]
    exact P.blockMaxima_length_add
  · have h_forward_blocks_disjoint :
      List.Pairwise (fun a b ↦ _root_.Disjoint a b) P.forwardBlocks := by
      convert forwardAux_pairwise_disjoint 0 P.blockMaxima P.minimumGaps ∅ _ _ _ _ using 1 <;>
        norm_num [minimumGaps_length, blockMaxima_length]
      exact blockMaxima_chain P
    have h_forward_blocks_nonempty : ∀ B ∈ P.forwardBlocks, B.Nonempty := by
      intro B hB
      by_contra hB_empty
      exact absurd (forwardBlocks_bot_notMem P) (by aesop)
    refine' List.nodup_iff_sublist.mpr _
    grind +suggestions

/-! ## Scan state helper lemmas for the inverse map -/

/-- After one scanStep, the union of all blocks (stack ++ finished) gains exactly {i},
    provided i is an opener or the stack is non-empty.
-/
lemma scanStep_union_insert (openers closers : Finset ℕ) (i : ℕ) (st : ScanState)
    (h : i ∈ openers ∨ st.stack ≠ []) :
    ((scanStep openers closers i st).stack ++ (scanStep openers closers i st).finished).foldl
        (fun acc B ↦ acc ∪ B) ∅ =
      (st.stack ++ st.finished).foldl (fun acc B ↦ acc ∪ B) ∅ ∪ {i} := by
  unfold scanStep
  split_ifs <;> simp_all +decide [Finset.ext_iff]
  · induction' st.finished using reverseRecOn with st finished ih <;> simp_all +decide
    · induction' st.stack using reverseRecOn with st stack ih <;> simp_all +decide
      tauto
    · grind
  · rcases st with ⟨_ | ⟨top, rest⟩, finished⟩ <;> simp_all +decide
    induction' finished using reverseRecOn with finished ih <;> simp_all +decide
    · induction' rest using reverseRecOn with rest ih <;> simp_all +decide
      grind
    · grind
  · rcases st with ⟨_ | ⟨top, rest⟩, finished⟩ <;> simp_all +decide
    induction' finished using reverseRecOn with finished ih <;> simp_all +decide
    · induction' rest using reverseRecOn with rest ih <;> simp_all +decide
      tauto
    · tauto

/-- After processing 1..j, the union of all blocks (stack ++ finished) equals Icc 1 j,
    provided that whenever a non-opener label arrives, the stack is non-empty.
-/
lemma scanState_covers_Icc (openers closers : Finset ℕ) (j : ℕ)
    (hcover :
      ∀ i < j,
        i + 1 ∉ openers →
          ((List.range i).foldl (fun st idx ↦ scanStep openers closers (idx + 1) st)
                ⟨[], []⟩).stack ≠
            []) :
    let st := (List.range j).foldl (fun st idx ↦ scanStep openers closers (idx + 1) st) ⟨[], []⟩
    (st.stack ++ st.finished).foldl (fun acc B ↦ acc ∪ B) ∅ = Icc 1 j := by
  -- We proceed by induction on $j$.
  induction' j with j ih
  · rfl
  · rw [List.range_succ]
    convert congr_arg (fun s ↦ s ∪ {j + 1}) (ih fun i hi ↦ hcover i (Nat.lt_succ_of_lt hi)) using 1
    · convert scanStep_union_insert openers closers (j + 1) _ _ using 1
      · simp +decide [foldl_append]
      · grind +ring
    · grind

/-- The finished list length increases by 1 when processing a closer, 0 otherwise,
    provided the stack is non-empty when a closer-only arrives.
-/
lemma scanStep_finished_length (openers closers : Finset ℕ) (i : ℕ) (st : ScanState)
    (h : i ∈ closers → i ∉ openers → st.stack ≠ []) :
    (scanStep openers closers i st).finished.length =
      st.finished.length + (if i ∈ closers then 1 else 0) := by
  unfold scanStep
  grind

/-- The length of rebuildScan output equals the number of closers in {1..nn},
    provided the stack is non-empty whenever a closer-only label arrives.
-/
lemma rebuildScan_length (nn : ℕ) (openers closers : Finset ℕ)
    (h :
      ∀ i,
        1 ≤ i →
          i ≤ nn →
            i ∈ closers →
              i ∉ openers →
                ((List.range (i - 1)).foldl (fun st idx ↦ scanStep openers closers (idx + 1) st)
                      ⟨[], []⟩).stack ≠
                  []) :
    (rebuildScan nn openers closers).length = ((Icc 1 nn).filter (· ∈ closers)).card := by
  induction' nn with nn ih
  · rfl
  · convert congr_arg (fun x : ℕ ↦ x + (if nn + 1 ∈ closers then 1 else 0))
        (ih fun i hi₁ hi₂ hi₃ hi₄ ↦ h i hi₁ (by linarith) hi₃ hi₄) using 1
    · unfold rebuildScan
      grind +suggestions
    · rw [show Icc 1 (nn + 1) = Icc 1 nn ∪ {(nn + 1)} from ?_, filter_union] <;> norm_num
      · rw [Finset.filter_singleton]
        aesop
      · grind

/-- derivedMinima[r] ≤ blockMaxima[r] for the NC partition P.
-/
lemma derivedMinima_le_blockMaxima (P : NC n k) (r : ℕ) (hr : r < P.blockMaxima.length) :
    (derivedMinima
          P.blockSizes)[r]'(by
          simp [derivedMinima, blockSizes, blockMaxima, sorted_blocks_length] at *
          omega) ≤
      P.blockMaxima[r]'hr := by
  rcases r with (_ | r)
  · -- Since the blockMaxima is strictly increasing, the first element is the smallest. Therefore, m ≤ n.
    have h_first_max : (P.blockMaxima[0]'hr) ≥ 1 := by
      have h_first_max : ∀ B ∈ P.parts, block_max B ≥ 1 := by
        intro B hB
        have hB_nonempty : B.Nonempty := by exact P.nonempty_of_mem_parts hB
        have hB_min : 1 ≤ B.min' hB_nonempty := by
          have := P.FP.le hB
          exact Finset.mem_Icc.mp (this (min'_mem _ hB_nonempty)) |>.1
        have hB_max : B.min' hB_nonempty ≤ block_max B := by
          exact min'_le _ _ (max'_mem _ hB_nonempty) |> le_trans <| by
              unfold block_max
              aesop
        linarith
      have h_first_max : ∀ B ∈ P.sorted_blocks, block_max B ≥ 1 := by
        exact fun B hB ↦ h_first_max B <| mem_sort (α := Finset ℕ) (blockRel) |>.1 hB
      unfold NC.blockMaxima
      aesop
    unfold derivedMinima
    grind
  · -- By definition of `blockSizes`, we know that the sum of the first `r + 1` sizes is at most the maximum element of the block up to `r + 1`.
    have h_sum_le_max : (P.blockSizes.take (r + 1)).sum ≤ P.blockMaxima[r] := by
      have h_sum_le_max : (P.blockSizes.take (r + 1)).sum ≤ card (Icc 1 (P.blockMaxima[r])) := by
        -- By definition of `blockSizes`, we know that the sum of the first `r + 1` sizes is at most the number of elements in the set $\{1, 2, \ldots, \text{blockMaxima}[r]\}$.
        have h_sum_le_card :
          (P.blockSizes.take (r + 1)).sum ≤
            card
              (Finset.biUnion
                (Finset.filter (fun B ↦ decide (block_max B ≤ P.blockMaxima[r])) P.parts) id) := by
          have h_sum_le_card :
            (P.blockSizes.take (r + 1)).sum ≤
              Finset.sum (Finset.filter (fun B ↦ decide (block_max B ≤ P.blockMaxima[r])) P.parts)
                (fun B ↦ B.card) := by
            have h_sum_le_card :
              (P.blockSizes.take (r + 1)).sum ≤
                Finset.sum (image (fun i ↦ P.sorted_blocks[i]!) (Finset.range (r + 1)))
                  (fun B ↦ B.card) := by
              rw [sum_image]
              · unfold blockSizes
                simp +decide [sum_range]
                rw [← sum_ofFn]
                rw [ofFn_eq_map]
                congr! 1
                refine' ext_get _ _ <;> simp +decide
                · exact Nat.lt_of_succ_lt (by simpa [blockMaxima] using hr)
                · aesop
              · intro i hi j hj hij
                simp_all +decide
                have h_unique : Nodup (P.sorted_blocks.map (fun B ↦ block_max B)) := by
                  have h_unique :
                    List.IsChain (· < ·) (P.sorted_blocks.map (fun B ↦ block_max B)) := by
                    convert P.blockMaxima_strict_chain using 1
                  exact List.isChain_iff_pairwise.mp h_unique |> fun h ↦ h.nodup
                grind +suggestions
            refine le_trans h_sum_le_card <| sum_le_sum_of_subset ?_
            intro B hB
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
            have h_block_max : block_max (P.sorted_blocks[i]!) ≤ P.blockMaxima[r] := by
              have h_block_max :
                ∀ i j : ℕ,
                  i ≤ j → j < P.blockMaxima.length → P.blockMaxima[i]! ≤ P.blockMaxima[j]! := by
                intros i j hij hj
                have := List.isChain_iff_getElem.mp (blockMaxima_strict_chain P)
                induction hij <;> simp_all +decide
                exact le_trans (by solve_by_elim [Nat.lt_of_succ_lt]) (le_of_lt (this _ hj))
              simp_all +decide [blockMaxima]
              grind
            exact Finset.mem_filter.mpr
                ⟨by
                  have h_block_mem : P.sorted_blocks[i]! ∈ P.sorted_blocks := by grind +suggestions
                  exact mem_sort (α := Finset ℕ) (blockRel) |>.1 h_block_mem, by aesop⟩
          rw [card_biUnion]
          · exact h_sum_le_card
          · exact fun x hx y hy hxy ↦ P.FP.disjoint (by aesop) (by aesop) hxy
        refine le_trans h_sum_le_card <| card_le_card ?_
        simp +decide [subset_iff]
        intros x B hB hB_le hx
        have hB_subset : B ⊆ Icc 1 n := by exact P.FP.le hB
        have hB_max : x ≤ block_max B := by
          unfold block_max
          split_ifs <;> simp_all +decide [le_max']
        exact ⟨Finset.mem_Icc.mp (hB_subset hx) |>.1, hB_max.trans hB_le⟩
      aesop
    have h_max_le_max : P.blockMaxima[r] + 1 ≤ P.blockMaxima[r + 1] := by
      have := List.isChain_iff_getElem.mp (blockMaxima_strict_chain P)
      exact this r hr
    unfold derivedMinima
    simp_all +decide
    convert lt_of_le_of_lt h_sum_le_max h_max_le_max using 1
    rw [sum_eq_foldl]

/-- How scanStep changes the stack length.
-/
lemma scanStep_stack_length_cases (openers closers : Finset ℕ) (i : ℕ) (st : ScanState) :
    (scanStep openers closers i st).stack.length =
      if i ∈ openers ∧ i ∈ closers then st.stack.length
      else
        if i ∈ openers then st.stack.length + 1
        else
          if i ∈ closers then
            match st.stack with
            | _ :: _ => st.stack.length - 1
            | [] => st.stack.length
          else
            match st.stack with
            | _ :: _ => st.stack.length
            | [] => st.stack.length := by
  unfold scanStep
  grind

/-- For the NC partition, the number of openers in {1..j} ≥ closers in {1..j}.
-/
lemma openers_ge_closers (P : NC n k) (j : ℕ) :
    ((P.blockMaxima.toFinset) ∩ Icc 1 j).card ≤
      ((derivedMinima P.blockSizes).toFinset ∩ Icc 1 j).card := by
  refine' le_trans _ (card_mono _)
  convert Set.ncard_coe_finset
        (image (fun r ↦ (derivedMinima P.blockSizes)[r]!)
          (Finset.filter (fun r ↦ (P.blockMaxima)[r]! ≤ j)
            (Finset.range (P.blockMaxima.length)))) |>
      le_of_eq using 1
  · rw [Set.ncard_coe_finset, card_image_of_injOn]
    · refine' card_bij (fun x hx ↦ idxOf x P.blockMaxima) _ _ _ <;> simp_all +decide
      · exact fun a ha _ _ ↦ idxOf_lt_length_iff.mpr ha
      · grind +suggestions
      · intro b hb hb'
        use P.blockMaxima[b]
        simp_all +decide [idxOf]
        refine' ⟨_, _⟩
        · have h_blockMax_ge_one : ∀ B ∈ P.parts, 1 ≤ block_max B := by
            intros B hB
            have hB_nonempty : B.Nonempty := by exact P.nonempty_of_mem_parts hB
            have hB_min : 1 ≤ B.min' hB_nonempty := by
              have := P.FP.le hB (min'_mem _ hB_nonempty)
              aesop
            have hB_max : B.min' hB_nonempty ≤ block_max B := by
              exact min'_le _ _ (max'_mem _ hB_nonempty) |> le_trans <| by
                  unfold block_max
                  aesop
            linarith [hB_min, hB_max]
          have h_blockMax_ge_one : ∀ B ∈ P.sorted_blocks, 1 ≤ block_max B := by
            exact fun B hB ↦ h_blockMax_ge_one B <| mem_sort (α := Finset ℕ) blockRel |>.1 hB
          unfold NC.blockMaxima
          aesop
        · have h_unique : Nodup P.blockMaxima := by
            exact List.isChain_iff_pairwise.mp (blockMaxima_strict_chain P) |> fun h ↦ h.nodup
          have h_unique :
            ∀ {l : List ℕ}, Nodup l → ∀ {x : ℕ}, x ∈ l → findIdx (fun y ↦ y == x) l = idxOf x l := by
            intros l hl x hx
            induction l <;> aesop
          rw [h_unique ‹_› (getElem_mem _), Nodup.idxOf_getElem]
          aesop
    · intro r hr s hs hrs
      simp_all +decide [derivedMinima]
      have h_scanl_inj :
        List.Pairwise (· < ·)
          (List.map (fun x ↦ x + 1) (scanl (fun x1 x2 ↦ x1 + x2) 0 P.blockSizes)) := by
        have h_scanl_inj :
          ∀ {l : List ℕ},
            (∀ x ∈ l, 0 < x) →
              List.Pairwise (· < ·) (List.map (fun x ↦ x + 1) (scanl (fun x1 x2 ↦ x1 + x2) 0 l)) := by
          intros l hl
          induction' l using reverseRecOn with l ih <;> simp_all +decide
          simp_all +decide [pairwise_append, scanl_append]
          intro a ha
          induction l using reverseRecOn <;> simp_all +decide [scanl_append]
          grind
        apply h_scanl_inj
        intro x hx
        exact (by
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
            exact Finset.card_pos.mpr
                (nonempty_of_ne_empty (by
                    intro h
                    simp_all +decide [sorted_blocks])))
      rw [pairwise_iff_getElem] at h_scanl_inj
      grind +locals
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hr_le : (derivedMinima P.blockSizes)[r]! ≤ j := by
      have hr_le : (derivedMinima P.blockSizes)[r]! ≤ (P.blockMaxima)[r]! := by
        convert derivedMinima_le_blockMaxima P r _
        grind
        grind
        exact Finset.mem_range.mp (Finset.mem_filter.mp hr |>.1)
      exact le_trans hr_le (Finset.mem_filter.mp hr |>.2)
    have hr_ge : 1 ≤ (derivedMinima P.blockSizes)[r]! := by
      unfold derivedMinima
      simp +decide
      rw [getElem?_dropLast]
      split_ifs <;> simp_all +decide
      · grind
      · exact absurd ‹_› (not_le_of_gt (by simpa [blockSizes, blockMaxima] using hr.1))
    exact Finset.mem_inter.mpr
        ⟨by
          simp +zetaDelta at *
          grind, by exact Finset.mem_Icc.mpr ⟨hr_ge, hr_le⟩⟩

/-- Combined scan state invariant: the stack length tracks the opener-closer difference.
-/
lemma inverseBlocks_scan_stack_length (P : NC n k) (j : ℕ) (hj : j ≤ n) :
    let openers := (derivedMinima P.blockSizes).toFinset
    let closers := P.blockMaxima.toFinset
    let st := (List.range j).foldl (fun st idx ↦ scanStep openers closers (idx + 1) st) ⟨[], []⟩
    st.stack.length = (openers ∩ Icc 1 j).card - (closers ∩ Icc 1 j).card := by
  induction' j with j ih
  · aesop
  · simp_all +decide [List.range_succ]
    rw [show (Icc 1 (j + 1)) = Icc 1 j ∪ {j + 1} from ?_, inter_union_distrib_left,
      inter_union_distrib_left]
    · by_cases h : j + 1 ∈ (derivedMinima P.blockSizes).toFinset <;>
          by_cases h' : j + 1 ∈ P.blockMaxima.toFinset <;> simp_all +decide
      · rw [← ih (Nat.le_of_lt hj)]
        unfold scanStep
        aesop
      · rw [scanStep_stack_length_cases]
        split_ifs <;> simp_all +decide
        rw [ih hj.le, Nat.sub_add_comm]
        convert openers_ge_closers P j using 1
      · rw [scanStep_stack_length_cases]
        simp_all +decide
        cases h :
            (foldl
                (fun st idx ↦
                  scanStep (derivedMinima P.blockSizes).toFinset P.blockMaxima.toFinset (idx + 1)
                    st)
                { stack := [], finished := [] } (List.range j)).stack <;>
          simp_all +decide
        · grind
        · grind
      · rw [← ih hj.le, scanStep]
        cases h :
            (foldl
                (fun st idx ↦
                  scanStep (derivedMinima P.blockSizes).toFinset P.blockMaxima.toFinset (idx + 1)
                    st)
                { stack := [], finished := [] } (List.range j)).stack <;>
          aesop
    · grind

/-- The cumulative sum of the first R block sizes is ≤ blockMaxima[R-1] (the max of the last
    included block). This is because all elements of B_0,...,B_{R-1} are ≤ max(B_{R-1}).
-/
lemma blockSizes_cumsum_le_prev_max (P : NC n k) (R : ℕ) (hR : 0 < R)
    (hR' : R ≤ P.blockMaxima.length) :
    (P.blockSizes.take R).sum ≤ P.blockMaxima[R - 1]'(by omega) := by
  have h_union_subset :
    (Finset.biUnion (Finset.filter (fun B ↦ B ∈ P.sorted_blocks.take R) P.parts) id) ⊆
      Icc 1 (P.blockMaxima[R - 1]'(by exact lt_of_lt_of_le (Nat.pred_lt hR.ne') hR')) := by
    all_goals generalize_proofs at *
    intro x hx
    obtain ⟨B, hB⟩ := Finset.mem_biUnion.mp hx
    have hB_max : block_max B ≤ P.blockMaxima[R - 1]'(by assumption) := by
      have hB_max : B ∈ P.sorted_blocks.take R := by grind
      have hB_max : ∃ i < P.blockMaxima.length, B = P.sorted_blocks[i]! ∧ i < R := by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp ‹B ∈ take R P.sorted_blocks›
        generalize_proofs at *
        use i.val
        grind
      generalize_proofs at *
      obtain ⟨i, hi, rfl, hi'⟩ := hB_max
      simp_all +decide [blockMaxima]
      have hB_max : P.blockMaxima.IsChain (· ≤ ·) := by exact P.blockMaxima_chain
      generalize_proofs at *
      have := List.isChain_iff_getElem.mp hB_max
      simp_all +decide
      have hB_max : ∀ j, i ≤ j → j < P.blockMaxima.length → P.blockMaxima[i]! ≤ P.blockMaxima[j]! := by
        intro j hj₁ hj₂
        induction hj₁ <;> simp_all +decide
        exact le_trans (by solve_by_elim [Nat.lt_of_succ_lt]) (this _ hj₂)
      generalize_proofs at *
      grind +locals
    generalize_proofs at *
    have hB_min : 1 ≤ x := by
      have := P.FP.le (Finset.mem_filter.mp hB.1 |>.1) hB.2
      aesop
    exact Finset.mem_Icc.mpr
        ⟨hB_min,
          le_trans
            (show x ≤ block_max B from by
              unfold block_max
              split_ifs <;> simp_all +decide [le_max'])
            hB_max⟩
  generalize_proofs at *
  convert card_mono h_union_subset using 1
  · rw [card_biUnion]
    · have h_sum_eq :
        sum (take R (List.map card P.sorted_blocks)) =
          Finset.sum (toFinset (take R P.sorted_blocks)) (fun B ↦ B.card) := by
        rw [sum_toFinset]
        · rw [map_take]
        · exact Nodup.sublist (take_sublist _ _) (sort_nodup _ _)
      convert h_sum_eq using 1
      refine' sum_subset _ _ <;> simp +contextual [subset_iff]
      intro x hx hx'
      have := mem_of_mem_take hx
      simp_all +decide [sorted_blocks]
    · exact fun x hx y hy hxy ↦ P.FP.disjoint (by aesop) (by aesop) hxy
  · norm_num

lemma derivedMinima_length (P : NC n k) :
    (derivedMinima P.blockSizes).length = P.blockMaxima.length := by
  simp [derivedMinima, blockSizes, blockMaxima, sorted_blocks_length]

lemma derivedMinima_pos (P : NC n k) (r : ℕ) (hr : r < (derivedMinima P.blockSizes).length) :
    1 ≤ (derivedMinima P.blockSizes)[r]'hr := by
  unfold derivedMinima
  simp +decide

lemma derivedMinima_strict_mono (P : NC n k) : (derivedMinima P.blockSizes).IsChain (· < ·) := by
  convert List.isChain_iff_getElem.mpr _ using 1
  unfold derivedMinima
  simp +decide
  intro i hi
  simp +decide [take_add_one]
  have h_pos : ∀ B ∈ P.sorted_blocks, 0 < B.card := by
    intro B hB
    have :=
      P.FP.nonempty_of_mem_parts
        (show B ∈ P.parts from by
          exact mem_sort (α := Finset ℕ) (fun x1 x2 ↦ blockRel x1 x2) |>.1 hB)
    aesop
  have h_pos : ∀ i : Fin (P.blockSizes.length), 0 < P.blockSizes[i] := by
    unfold NC.blockSizes
    aesop
  have :=
    h_pos
      ⟨i, by
        refine' lt_of_lt_of_le (Nat.lt_of_succ_lt hi) _
        simp +arith +decide⟩
  generalize_proofs at *
  grind

/-- For i not a derived minimum with 1 ≤ i ≤ n, there exists r with
    derivedMinima[r] ≤ i-1 and blockMaxima[r] ≥ i.
-/
lemma exists_unmatched_opener (P : NC n k) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hno : i ∉ (derivedMinima P.blockSizes).toFinset) :
    ∃ r,
      ∃ hr : r < P.blockMaxima.length,
        (derivedMinima P.blockSizes)[r]'(P.derivedMinima_length ▸ hr) ≤ i - 1 ∧
          i ≤ P.blockMaxima[r]'hr := by
  -- Since $i$ is not a derived minimum, there exists a largest $r$ such that $(derivedMinima P.blockSizes)[r] < i$.
  obtain ⟨r, hr⟩ :
    ∃ r,
      r < (derivedMinima P.blockSizes).length ∧
        (derivedMinima P.blockSizes)[r]! < i ∧
          ∀ j,
            j < (derivedMinima P.blockSizes).length →
              (derivedMinima P.blockSizes)[j]! < i → j ≤ r := by
    obtain ⟨r, hr⟩ :
      ∃ r, r < (derivedMinima P.blockSizes).length ∧ (derivedMinima P.blockSizes)[r]! < i := by
      use 0
      simp [derivedMinima]
      rcases x : P.blockSizes with (_ | ⟨a, _ | ⟨b, l⟩⟩) <;> simp_all +arith +decide [scanl]
      · have := P.sorted_blocks_length_add
        simp_all +decide [blockSizes]
        have : P.parts = ∅ := by
          have : P.parts.card = 0 := by
            have := P.blocks_card
            omega
          exact Finset.card_eq_zero.mp this
        have := P.FP.sup_parts
        simp_all
      · contrapose! hno
        interval_cases i
        simp_all +decide [derivedMinima]
      · contrapose! hno
        interval_cases i
        simp_all +decide [derivedMinima]
    exact ⟨max'
          (Finset.filter (fun j ↦ (derivedMinima P.blockSizes)[j]! < i)
            (Finset.range (derivedMinima P.blockSizes |> length)))
          ⟨r, by aesop⟩,
        Finset.mem_range.mp
          (Finset.mem_filter.mp
              (max'_mem
                (Finset.filter (fun j ↦ (derivedMinima P.blockSizes)[j]! < i)
                  (Finset.range (derivedMinima P.blockSizes |> length)))
                ⟨r, by aesop⟩) |>.1),
        Finset.mem_filter.mp
            (max'_mem
              (Finset.filter (fun j ↦ (derivedMinima P.blockSizes)[j]! < i)
                (Finset.range (derivedMinima P.blockSizes |> length)))
              ⟨r, by aesop⟩) |>.2,
        fun j hj hj' ↦ le_max' _ _ (by aesop)⟩
  by_cases hr_last : r + 1 < P.blockMaxima.length <;> simp_all +decide [derivedMinima_length]
  · refine' ⟨r, hr.1, _, _⟩
    · grind
    · -- By definition of `derivedMinima`, we know that `(derivedMinima P.blockSizes)[r+1]! = 1 + (P.blockSizes.take (r + 1)).sum`.
      have h_derivedMinima_succ :
        (derivedMinima P.blockSizes)[r + 1]! = 1 + (P.blockSizes.take (r + 1)).sum := by
        have h_cumsum :
          ∀ j < (derivedMinima P.blockSizes).length,
            (derivedMinima P.blockSizes)[j]! = 1 + (P.blockSizes.take j).sum := by
          unfold derivedMinima
          simp +decide
          intro j hj
          rw [getElem?_dropLast]
          simp +decide [getElem?_map, getElem?_scanl]
          rw [if_pos hj, if_pos (Nat.le_of_lt hj)]
          simp +decide [add_comm, sum_eq_foldl]
        exact h_cumsum _
            (by simpa [derivedMinima_length] using hr_last)
              -- By definition of `blockSizes`, we know that `(P.blockSizes.take (r + 1)).sum ≤ P.blockMaxima[r]`.
      have h_blockSizes_sum : (P.blockSizes.take (r + 1)).sum ≤ P.blockMaxima[r] := by
        apply blockSizes_cumsum_le_prev_max P (r + 1) (by linarith) (by linarith)
      grind
  · refine' ⟨r, hr.1, _, _⟩
    · grind
    · have h_last : P.blockMaxima.getLastD 0 = n := by
        haveI : NeZero n := ⟨by omega⟩
        apply blockMaxima_last P
      grind

/-- When i is not an opener, there are strictly more openers than closers in {1..i-1}.
-/
lemma openers_strict_gt_closers (P : NC n k) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hno : i ∉ (derivedMinima P.blockSizes).toFinset) :
    ((P.blockMaxima.toFinset) ∩ Icc 1 (i - 1)).card <
      ((derivedMinima P.blockSizes).toFinset ∩ Icc 1 (i - 1)).card := by
  -- Let's obtain the index r from the hypothesis.
  obtain ⟨r, hr⟩ := exists_unmatched_opener P i hi1 hin hno
  refine' lt_of_le_of_lt (card_le_card _) _
  exact image (fun j ↦ P.blockMaxima[j]!) (Finset.range r)
  · intro x hx
    simp_all +decide
    have h_exists_a : ∃ a < P.blockMaxima.length, P.blockMaxima[a]! = x := by
      obtain ⟨a, ha⟩ := List.mem_iff_get.mp hx.1
      use a
      aesop
    have h_monotone :
      ∀ {a b : ℕ}, a ≤ b → b < P.blockMaxima.length → P.blockMaxima[a]! ≤ P.blockMaxima[b]! := by
      intros a b hab hb
      exact (by
          have h_monotone :
            ∀ {a b : ℕ}, a ≤ b → b < P.blockMaxima.length → P.blockMaxima[a]! ≤ P.blockMaxima[b]! := by
            intros a b hab hb
            have h_chain : P.blockMaxima.IsChain (· ≤ ·) := by exact P.blockMaxima_chain
            have := List.isChain_iff_getElem.mp h_chain
            induction hab <;> simp_all +decide
            exact le_trans (by solve_by_elim [Nat.le_of_succ_le]) (this _ hb)
          exact h_monotone hab hb)
    grind
  · refine' lt_of_le_of_lt (card_image_le) _
    refine'
      lt_of_lt_of_le _
        (card_mono <|
          show
            image (fun j ↦ (derivedMinima P.blockSizes)[j]!) (Finset.range (r + 1)) ⊆
              (derivedMinima P.blockSizes).toFinset ∩ Icc 1 (i - 1)
            from _)
    · rw [card_image_of_injOn]
      · norm_num
      · intro x hx y hy
        have := derivedMinima_strict_mono P
        simp_all +decide
        have := List.isChain_iff_pairwise.mp this
        simp_all +decide [pairwise_iff_get]
        by_cases hx' : x < (derivedMinima P.blockSizes).length <;>
            by_cases hy' : y < (derivedMinima P.blockSizes).length <;>
          simp_all +decide
        · exact fun h ↦
            le_antisymm
              (le_of_not_gt fun hxy ↦ by
                have := this ⟨y, hy'⟩ ⟨x, hx'⟩ hxy
                aesop)
              (le_of_not_gt fun hyx ↦ by
                have := this ⟨x, hx'⟩ ⟨y, hy'⟩ hyx
                aesop)
        · linarith [hr.1, derivedMinima_length P]
        · lia
        · linarith [hr.1,
            show P.blockMaxima.length = (derivedMinima P.blockSizes).length from by
              rw [derivedMinima_length]]
    · intro x hx
      obtain ⟨j, hj⟩ := Finset.mem_image.mp hx
      have hj_range : j < r + 1 := by exact Finset.mem_range.mp hj.1
      have hj_le : (derivedMinima P.blockSizes)[j]! ≤ i - 1 := by
        have hj_le : (derivedMinima P.blockSizes)[j]! ≤ (derivedMinima P.blockSizes)[r]! := by
          have hj_le :
            ∀ j k,
              j ≤ k →
                k < (derivedMinima P.blockSizes).length →
                  (derivedMinima P.blockSizes)[j]! ≤ (derivedMinima P.blockSizes)[k]! := by
            intros j k hjk hk_lt_length
            have h_chain : (derivedMinima P.blockSizes).IsChain (· ≤ ·) := by
              exact IsChain.imp (fun x y h ↦ le_of_lt h) (derivedMinima_strict_mono P)
            have := List.isChain_iff_getElem.mp h_chain
            induction hjk <;> simp_all +decide
            exact le_trans (by solve_by_elim [Nat.lt_of_succ_lt]) (this _ hk_lt_length)
          exact hj_le _ _ (Nat.le_of_lt_succ hj_range) (by simpa [derivedMinima_length] using hr.1)
        grind
      have hj_ge : 1 ≤ (derivedMinima P.blockSizes)[j]! := by
        convert derivedMinima_pos P j _
        grind
        grind
      exact Finset.mem_inter.mpr
          ⟨by
            simp +zetaDelta at *
            grind, by aesop⟩

/-- During the inverse scan, the stack is non-empty whenever
    a non-opener label arrives.
-/
lemma inverseBlocks_stack_nonempty (P : NC n k) (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hno : i ∉ (derivedMinima P.blockSizes).toFinset) :
    ((List.range (i - 1)).foldl
          (fun st idx ↦
            scanStep (derivedMinima P.blockSizes).toFinset P.blockMaxima.toFinset (idx + 1) st)
          ⟨[], []⟩).stack ≠
      [] := by
  have := inverseBlocks_scan_stack_length P (i - 1) (by omega)
  have := openers_strict_gt_closers P i hi1 hin hno
  simp_all +decide
  grind

/-- The stack is empty after the full scan for inverseBlocks.
-/
lemma inverseBlocks_stack_empty (P : NC n k) :
    ((List.range n).foldl
          (fun st idx ↦
            scanStep (derivedMinima P.blockSizes).toFinset P.blockMaxima.toFinset (idx + 1) st)
          ⟨[], []⟩).stack =
      [] := by
  have h_stack_empty :
    ((derivedMinima P.blockSizes).toFinset ∩ Icc 1 n).card =
      (P.blockMaxima.toFinset ∩ Icc 1 n).card := by
    rw [Finset.inter_eq_left.mpr, Finset.inter_eq_left.mpr]
    · rw [toFinset_card_of_nodup, toFinset_card_of_nodup]
      · unfold derivedMinima blockSizes blockMaxima
        simp +arith +decide
      · exact List.isChain_iff_pairwise.mp (blockMaxima_strict_chain P) |> fun h ↦ h.nodup
      · have h_derived_minima_nodup : Nodup (scanl (fun x1 x2 ↦ x1 + x2) 0 P.blockSizes) := by
          have h_scanl_nodup :
            ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → Nodup (scanl (fun x1 x2 ↦ x1 + x2) 0 l) := by
            intro l hl
            induction l <;> simp_all +decide [scanl]
            rename_i k hk ih
            have h_scanl_nodup :
              ∀ (l : List ℕ),
                (∀ x ∈ l, 0 < x) →
                  ∀ (k : ℕ),
                    0 < k →
                      0 ∉ (scanl (fun x1 x2 ↦ x1 + x2) k l) ∧
                        Nodup (scanl (fun x1 x2 ↦ x1 + x2) k l) := by
              intros l hl k hk
              induction l generalizing k <;> simp_all +decide [scanl]
              · linarith
              · rename_i m hm ih
                have h_scanl_nodup :
                  ∀ (l : List ℕ),
                    (∀ x ∈ l, 0 < x) →
                      ∀ (k : ℕ), 0 < k → ∀ x ∈ (scanl (fun x1 x2 ↦ x1 + x2) k l), k ≤ x := by
                  intros l hl k hk x hx
                  induction l generalizing k <;> simp_all +decide [scanl]
                  grind +splitImp
                exact ⟨ne_of_lt hk, fun h ↦ by
                    have := h_scanl_nodup hm hl.2 (k + m) (by linarith) _ h
                    linarith⟩
            exact h_scanl_nodup hk hl.2 k hl.1
          apply h_scanl_nodup
          simp +decide [NC.blockSizes]
          intro a ha
          have :=
            P.FP.nonempty_of_mem_parts
              (show a ∈ P.parts from by
                exact mem_sort (α := Finset ℕ) (fun x1 x2 ↦ blockRel x1 x2) |>.1 ha)
          aesop
        exact Nodup.sublist (dropLast_sublist _) h_derived_minima_nodup |>
            Nodup.map fun x y hxy ↦ by simpa using hxy
    · intro x hx
      simp +zetaDelta at *
      have h_bounds : ∀ B ∈ P.parts, 1 ≤ block_max B ∧ block_max B ≤ n := by
        intro B hB
        have h_bounds : ∀ x ∈ B, 1 ≤ x ∧ x ≤ n := by exact fun x hx ↦ Finset.mem_Icc.mp (P.le hB hx)
        unfold block_max
        split_ifs <;> simp_all +decide [max']
        exact ⟨_, Classical.choose_spec ‹_›, h_bounds _ (Classical.choose_spec ‹_›) |>.1⟩
      unfold NC.blockMaxima sorted_blocks at hx
      aesop
    · intro x hx
      simp +zetaDelta at *
      obtain ⟨r, hr⟩ := List.mem_iff_get.mp hx
      have h_le :
        x ≤
          P.blockMaxima[r]'(by
              exact r.2.trans_le (by
                    simp +decide [derivedMinima, blockSizes, blockMaxima, sorted_blocks_length])) := by
        all_goals generalize_proofs at *
        exact hr ▸ derivedMinima_le_blockMaxima P r ‹_›
      generalize_proofs at *
      have h_le_n : P.blockMaxima[r] ≤ n := by
        have h_le_n : ∀ B ∈ P.parts, block_max B ≤ n := by
          intros B hB
          have h_le_n : ∀ x ∈ B, x ≤ n := by exact fun x hx ↦ Finset.mem_Icc.mp (P.le hB hx) |>.2
          unfold block_max
          aesop
        have h_le_n : ∀ B ∈ P.sorted_blocks, block_max B ≤ n := by
          exact fun B hB ↦ h_le_n B <| mem_sort (α := Finset ℕ) (fun x1 x2 ↦ blockRel x1 x2) |>.1 hB
        unfold NC.blockMaxima
        aesop
      exact ⟨Nat.pos_of_ne_zero (by
              intro h
              simp_all +decide [derivedMinima]),
          h_le.trans h_le_n⟩
  convert inverseBlocks_scan_stack_length P n (by linarith) using 1
  aesop

/-- The inverse blocks form a valid partition of Icc 1 n.
-/
lemma inverseBlocks_supIndep (P : NC n k) : P.inverseBlocks.toFinset.SupIndep id := by
  rw [supIndep_iff_disjoint_erase]
  intro i hi
  simp_all +decide [Finset.disjoint_left]
  intro a ha x hx hx'
  have h_disjoint :
    ∀ (l : List (Finset ℕ)),
      List.Pairwise (fun a b ↦ _root_.Disjoint a b) l →
        ∀ (i j : Finset ℕ), i ∈ l → j ∈ l → i ≠ j → Disjoint i j := by
    intros l hl i j hi hj hij
    induction l <;> simp_all +decide [List.pairwise_cons]
    grind +splitImp
  exact fun h ↦
    Finset.disjoint_left.mp (h_disjoint _ (rebuildScan_pairwise_disjoint _ _ _) _ _ hx' hi hx) h ha

/-- The inverse blocks cover Icc 1 n.
-/
lemma inverseBlocks_sup (P : NC n k) : P.inverseBlocks.toFinset.sup id = Icc 1 n := by
  rw [list_toFinset_sup_eq_foldl]
  convert
    scanState_covers_Icc (derivedMinima P.blockSizes |> toFinset) (P.blockMaxima |> toFinset) n
      _ using 1
  · rw [inverseBlocks_stack_empty]
    rfl
  · intro i hi hno
    apply inverseBlocks_stack_nonempty P (i + 1) (by linarith) (by linarith) hno

/-- No inverse block is empty. -/
lemma inverseBlocks_bot_notMem (P : NC n k) : ∅ ∉ P.inverseBlocks.toFinset := by
  simp +zetaDelta at *
  intro h
  have : ∅ ∈ (rebuildScan n (derivedMinima P.blockSizes).toFinset (P.blockMaxima.toFinset)) := by
    convert h using 1
  have hstep :
    ∀ (idx : ℕ) (openers closers : Finset ℕ) (st : ScanState),
      ∅ ∉ st.finished → ∅ ∉ (scanStep openers closers (idx + 1) st).finished := by
    intros idx openers closers st hne
    simp [scanStep]
    cases st.stack <;> simp_all +decide
    · split_ifs <;> simp_all +decide
    · split_ifs <;> simp_all +decide
      exact Ne.symm (Nonempty.ne_empty ⟨_, Finset.mem_insert_self _ _⟩)
  have hfoldl :
    ∀ (nn : ℕ) (openers closers : Finset ℕ),
      ∅ ∉
        (foldl (fun st idx ↦ scanStep openers closers (idx + 1) st) ⟨[], []⟩
            (List.range nn)).finished := by
    intro nn openers closers
    induction' nn with nn ih <;> simp_all +decide [List.range_succ]
  exact hfoldl n _ _ ‹_›

/-- The full scan invariant for noncrossing.
    (1) All elements bounded by j
    (2) Stack blocks ordered: top has strictly larger elements than deeper blocks
    (3) Blocks pairwise disjoint
    (4) Noncrossing across all blocks -/
def ScanNC (st : ScanState) (j : ℕ) : Prop :=
  -- (1) All elements bounded by j
  (∀ B ∈ st.stack ++ st.finished, ∀ x ∈ B, x ≤ j) ∧
    -- (2) Stack blocks ordered: top has strictly larger elements than deeper blocks
    (∀ (a b : ℕ) (ha : a < st.stack.length) (hb : b < st.stack.length),
        a < b → ∀ x ∈ st.stack[a], ∀ y ∈ st.stack[b], y < x) ∧
      -- (3) Blocks pairwise disjoint
      (st.stack ++ st.finished).Pairwise (fun a b ↦ _root_.Disjoint a b) ∧
        -- (4) No stack element sits inside a finished block's interval:
          --     for any S on stack and F in finished, no s ∈ S has f₁ < s < f₂ for f₁,f₂ ∈ F
        (∀ S ∈ st.stack, ∀ F ∈ st.finished, ∀ s ∈ S, ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ < s → s < f₂ → False) ∧
          -- (5) Noncrossing across all blocks
          (∀ B₁ ∈ st.stack ++ st.finished,
            ∀ B₂ ∈ st.stack ++ st.finished,
              B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ c ∈ B₁, ∀ b ∈ B₂, ∀ d ∈ B₂, a < b → b < c → c < d → False)

lemma scanNC_init : ScanNC ⟨[], []⟩ 0 := by simp [ScanNC]

/-- j+1 is fresh: not in any existing block -/
lemma scanNC_fresh (st : ScanState) (j : ℕ) (h : ScanNC st j) :
    ∀ B ∈ st.stack ++ st.finished, j + 1 ∉ B := by
  intro B hB hmem
  exact absurd (h.1 B hB (j + 1) hmem) (by omega)

/-- Key helper: closing the top block preserves noncrossing.
    When we pop `top` from the stack and add `j+1` to get `insert (j+1) top`,
    no crossing is created with any existing block.
-/
lemma scanNC_close_noncrossing (top : Finset ℕ) (rest : List (Finset ℕ))
    (finished : List (Finset ℕ)) (j : ℕ) (h : ScanNC ⟨top :: rest, finished⟩ j) :
    ∀ B₁ ∈ rest ++ (finished ++ [insert (j + 1) top]),
      ∀ B₂ ∈ rest ++ (finished ++ [insert (j + 1) top]),
        B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ c ∈ B₁, ∀ b ∈ B₂, ∀ d ∈ B₂, a < b → b < c → c < d → False := by
  intro B₁ hB₁ B₂ hB₂ hne a ha c hc b hb d hd hab hbc hcd
  by_cases hB₁_top : B₁ = insert (j + 1) top
  · by_cases hB₂_rest : B₂ ∈ rest
    · have := h.2.1 0 (idxOf B₂ rest + 1)
      simp_all +decide
      grind
    · simp_all +decide [ScanNC]
      grind +revert
  · by_cases hB₂_top : B₂ = insert (j + 1) top
    · by_cases hB₁_rest : B₁ ∈ rest
      · have := h.2.1 0 (idxOf B₁ rest + 1) ?_ ?_ ?_ <;> simp_all +decide
        any_goals exact List.idxOf_lt_length_iff.mpr hB₁_rest
        grind +locals
      · simp_all +decide [ScanNC]
        grind
    · have := h.2.2.2.2 B₁ (by aesop) B₂ (by aesop) hne a ha c hc b hb d hd hab hbc hcd
      aesop

/-- Adding j+1 to the top stack block preserves noncrossing.
-/
lemma scanNC_add_noncrossing (top : Finset ℕ) (rest : List (Finset ℕ)) (finished : List (Finset ℕ))
    (j : ℕ) (h : ScanNC ⟨top :: rest, finished⟩ j) :
    ∀ B₁ ∈ (insert (j + 1) top) :: rest ++ finished,
      ∀ B₂ ∈ (insert (j + 1) top) :: rest ++ finished,
        B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ c ∈ B₁, ∀ b ∈ B₂, ∀ d ∈ B₂, a < b → b < c → c < d → False := by
  convert scanNC_close_noncrossing top rest finished j h using 1
  grind

/-- In the closer case: condition (4) for S ∈ rest and B' = insert (j+1) top
-/
lemma scanNC_close_nointerleave (top : Finset ℕ) (rest : List (Finset ℕ))
    (finished : List (Finset ℕ)) (j : ℕ) (h : ScanNC ⟨top :: rest, finished⟩ j) :
    ∀ S ∈ rest,
      ∀ F ∈ finished ++ [insert (j + 1) top],
        ∀ s ∈ S, ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ < s → s < f₂ → False := by
  -- Case 1: S ∈ rest, F ∈ finished
  simp [ScanNC] at h
  intro S hS F hF s hs f₁ hf₁ f₂ hf₂ hlt1 hlt2
  contrapose! hlt2
  simp_all +decide [mem_append, List.mem_cons]
  rcases hF with (hF | rfl)
  · exact h.2.2.2.1.2 _ hS _ hF _ hs _ hf₁ _ hf₂ hlt1
  · simp_all +decide [mem_insert]
    rcases hf₁ with (rfl | hf₁) <;> rcases hf₂ with (rfl | hf₂) <;>
      try linarith [h.1.2 _ (Or.inl hS) _ hs]
    · have := h.2.1 0 (idxOf S rest + 1)
      simp_all +decide [getElem_cons]
      exact absurd (this (List.idxOf_lt_length_iff.mpr hS) _ hf₁ _ hs) (by linarith)
    · exact absurd
          (h.2.1 0 (idxOf S rest + 1) (by norm_num) (by linarith [List.idxOf_lt_length_iff.mpr hS])
            (Nat.zero_lt_succ _) _ (by aesop) _ (by aesop))
          (by linarith [h.1.1 _ hf₁, h.1.1 _ hf₂, h.1.2 _ (Or.inl hS) _ hs])

/-- In the neither case: condition (4) for insert (j+1) top and F
-/
lemma scanNC_add_nointerleave (top : Finset ℕ) (rest : List (Finset ℕ)) (finished : List (Finset ℕ))
    (j : ℕ) (h : ScanNC ⟨top :: rest, finished⟩ j) :
    ∀ S ∈ (insert (j + 1) top) :: rest,
      ∀ F ∈ finished, ∀ s ∈ S, ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ < s → s < f₂ → False := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  grind +splitImp

set_option maxHeartbeats 800000 in
lemma scanNC_step (openers closers : Finset ℕ) (j : ℕ) (st : ScanState) (h : ScanNC st j) :
    ScanNC (scanStep openers closers (j + 1) st) (j + 1) := by
  revert h
  rcases st with ⟨stack, finished⟩
  unfold scanStep
  rcases stack with (_ | ⟨top, rest⟩) <;> simp_all +decide
  · split_ifs
    · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
      refine' ⟨_, _, _, _, _⟩ <;> simp_all +decide
      · rintro B (hB | rfl) x hx <;> [exact le_trans (h₁ _ hB _ hx) (Nat.le_succ _);
          exact Finset.mem_singleton.mp hx ▸ le_rfl]
      · simp_all +decide [pairwise_append]
        exact fun B hB ↦ fun h ↦ by linarith [h₁ B hB _ h]
      · rintro B₁ (hB₁ | rfl) B₂ (hB₂ | rfl) hne a ha c hc b hb d hd hab hcd <;>
          simp_all +decide [Finset.disjoint_left]
        · exact h₅ _ hB₁ _ hB₂ hne _ ha _ hc _ hb _ hd hab hcd
        · grind
        · linarith
    · unfold ScanNC
      simp +decide [*]
      grind
    · unfold ScanNC at *
      grind +revert
  · intro h
    split_ifs
    · unfold ScanNC at *
      simp_all +decide [pairwise_append, List.pairwise_cons]
      refine' ⟨_, _, _, _, _⟩
      · grind
      · exact h.2.1
      · refine' ⟨_, _, _⟩
        · rintro a' (ha' | ha' | rfl) <;> simp_all +decide [Finset.disjoint_left]
          grind
        · grind
        · intro a ha b hb
          cases hb <;> simp_all +decide [_root_.Disjoint]
          · grind
          · grind
      · grind +revert
      · constructor
        · grind
        · intro a ha
          constructor
          · grind
          · rintro b (hb | hb | rfl) hab
            · grind
            · rcases ha with (ha | ha | rfl)
              · grind
              · grind
              · grind +locals
            · grind
    · refine' ⟨_, _, _, _, _⟩
      · simp_all +decide [ScanNC]
        exact ⟨fun x hx ↦ Nat.le_succ_of_le (h.1.1 x hx), fun a ha x hx ↦
            Nat.le_succ_of_le (h.1.2 a ha x hx)⟩
      · rintro (_ | a) (_ | b) <;> simp_all +arith +decide
        · intro hb y hy
          have := h.1
          simp_all +decide [ScanNC]
          grind
        · intro ha hb hab x hx y hy
          have := h.2.1
          simp_all +decide [getElem_cons]
          exact this _ _ ha hb hab _ hx _ hy
      · simp_all +decide [ScanNC]
        grind
      · simp_all +decide [ScanNC]
        grind
      · intro B₁ hB₁ B₂ hB₂ hne a ha c hc b hb d hd hab hbc hcd
        have := h.2.2.2.2
        by_cases hB₁' : B₁ = {j + 1} <;> by_cases hB₂' : B₂ = {j + 1} <;> simp_all +decide
        · bv_omega
        · linarith
        · grind
    · refine' ⟨_, _, _, _, _⟩
      · have := h.1
        grind
      · intro a b ha hb hab x hx y hy
        have := h.2.1 (a + 1) (b + 1)
        aesop
      · have := h.2.2.1
        simp_all +decide [pairwise_append, List.pairwise_cons]
        constructor
        · intro a ha
          have := h.1 a (by aesop)
          simp_all +decide [_root_.Disjoint]
          grind
        · intro x hx
          have := h.1
          simp_all +decide [ScanNC]
          grind
      · have := scanNC_close_nointerleave top rest finished j h
        exact this
      · convert scanNC_close_noncrossing top rest finished j h using 1
    · constructor
      · intro B hB x hx
        have := h.1 B
        simp_all +decide [ScanNC]
        grind
      · refine' ⟨_, _, _, _⟩
        · intro a b ha hb hab x hx y hy
          rcases a with (_ | a) <;> rcases b with (_ | b) <;> simp_all +decide
          · have := h.2.1 0 (b + 1)
            simp_all +decide [getElem_cons]
            cases hx <;> simp_all +decide [ScanNC]
            · grind
            · exact this (by simpa using hb) _ ‹_› _ hy
          · have := h.2.1 (a + 1) (b + 1)
            simp_all +decide
            exact this (by simpa using ha) (by simpa using hb) x hx y hy
        · have := h.2.2.1
          simp_all +decide [pairwise_append, List.pairwise_cons]
          grind +suggestions
        · exact scanNC_add_nointerleave top rest finished j h
        · convert scanNC_add_noncrossing top rest finished j h using 1

/-- The stack-scan always produces noncrossing blocks.
-/
lemma rebuildScan_noncrossing (nn : ℕ) (openers closers : Finset ℕ) :
    ∀ B₁ ∈ rebuildScan nn openers closers,
      ∀ B₂ ∈ rebuildScan nn openers closers,
        B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ c ∈ B₁, ∀ b ∈ B₂, ∀ d ∈ B₂, a < b → b < c → c < d → False := by
  -- By induction on the number of steps, we can show that the stack-scan process maintains the noncrossing property.
  have h_ind :
    ∀ j ≤ nn,
      ScanNC ((List.range j).foldl (fun st idx ↦ scanStep openers closers (idx + 1) st) ⟨[], []⟩)
        j := by
    intro j hj
    induction' j with j ih <;> simp_all +decide [List.range_succ]
    · exact scanNC_init
    · exact scanNC_step openers closers j _ (ih hj.le)
  specialize h_ind nn le_rfl
  exact fun B₁ hB₁ B₂ hB₂ hne a ha c hc b hb d hd hab hbc hcd ↦
    h_ind.2.2.2.2 B₁ (by aesop) B₂ (by aesop) hne a ha c hc b hb d hd hab hbc hcd

/-- The inverse map produces a noncrossing partition.
-/
lemma inverseBlocks_noncrossing (P : NC n k) :
    IsNoncrossing
      ⟨P.inverseBlocks.toFinset, P.inverseBlocks_supIndep, P.inverseBlocks_sup,
        P.inverseBlocks_bot_notMem⟩ := by
  intro B₁ hB₁ B₂ hB₂ hne a ha c hc b hb d hd hab hbc hcd
  generalize_proofs at *
  exact absurd
      (rebuildScan_noncrossing n (derivedMinima P.blockSizes).toFinset P.blockMaxima.toFinset B₁
        (by simpa using hB₁) B₂ (by simpa using hB₂) hne a ha c hc b hb d hd hab hbc hcd)
      (by simp +decide [*])

/-- The inverse map produces the right number of blocks.
-/
lemma inverseBlocks_card (P : NC n k) : P.inverseBlocks.toFinset.card + k = n + 1 := by
  have h_card : (P.inverseBlocks.toFinset).card = (P.inverseBlocks).length := by
    rw [toFinset_card_of_nodup]
    refine' Pairwise.imp_of_mem _ (rebuildScan_pairwise_disjoint n _ _)
    intro a b ha hb hab h
    simp_all +decide
    exact absurd hb (by simpa using P.inverseBlocks_bot_notMem)
  rw [h_card,
    show
      P.inverseBlocks =
        rebuildScan n (derivedMinima P.blockSizes |> toFinset) P.blockMaxima.toFinset
      from rfl,
    rebuildScan_length]
  · have h_card : (P.blockMaxima.toFinset).card + k = n + 1 := by
      rw [toFinset_card_of_nodup]
      · exact P.blockMaxima_length_add
      · exact List.isChain_iff_pairwise.mp (blockMaxima_strict_chain P) |> fun h ↦ h.nodup
    suffices h_eq : {x ∈ Icc 1 n | x ∈ P.blockMaxima.toFinset} = P.blockMaxima.toFinset by
      rw [h_eq]
      exact h_card
    ext x
    simp [Finset.mem_filter, mem_Icc]
    intro h
    have h_bounds : ∀ B ∈ P.parts, 1 ≤ block_max B ∧ block_max B ≤ n := by
      intro B hB
      have h_bounds : ∀ x ∈ B, 1 ≤ x ∧ x ≤ n := by
        intro x hx
        have := P.le hB hx
        aesop
      unfold block_max
      split_ifs <;> simp_all +decide [max']
      exact ⟨_, Classical.choose_spec ‹_›, h_bounds _ (Classical.choose_spec ‹_›) |>.1⟩
    have h_bounds : ∀ B ∈ P.sorted_blocks, 1 ≤ block_max B ∧ block_max B ≤ n := by
      exact fun B hB ↦ h_bounds B <| mem_sort (α := Finset ℕ) (fun x1 x2 ↦ blockRel x1 x2) |>.1 hB
    unfold NC.blockMaxima at h
    aesop
  · exact fun i a a_1 a_2 a_3 ↦ inverseBlocks_stack_nonempty P i a a_1 a_3

/-! ## The forward and inverse maps -/

/-- The forward map `F : NC n k → NC n k`. -/
def maximaPacketsMinimumGapsForwardMap (P : NC n k) : NC n k where
  FP :=
    ⟨P.forwardBlocks.toFinset, P.forwardBlocks_supIndep, P.forwardBlocks_sup,
      P.forwardBlocks_bot_notMem⟩
  isNoncrossing := P.forwardBlocks_noncrossing
  blocks_card := P.forwardBlocks_card

/-- The inverse map `G : NC n k → NC n k`. -/
def maximaPacketsMinimumGapsInverseMap (P : NC n k) : NC n k where
  FP :=
    ⟨P.inverseBlocks.toFinset, P.inverseBlocks_supIndep, P.inverseBlocks_sup,
      P.inverseBlocks_bot_notMem⟩
  isNoncrossing := P.inverseBlocks_noncrossing
  blocks_card := P.inverseBlocks_card

/-! ## Helper lemmas for the inverse identity -/

set_option maxHeartbeats 800000 in
/-- The maxima of the forward blocks (in order) equal blockMaxima(P).
-/
lemma forwardAux_map_block_max (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ)
    (h_chain : (prev :: cs).IsChain (· < ·)) (h_len : cs.length = gs.length)
    (h_le : ∀ a ∈ A, a ≤ prev) (h_pos : ∀ g ∈ gs, 0 < g)
    (h_card : ∀ r < cs.length, A.card + (cs[r]! - prev) ≥ (gs.take (r + 1)).sum) :
    (forwardAux prev cs gs A).1.map block_max = cs := by
  induction' cs with c cs ih generalizing gs prev A
  · cases gs <;> trivial
  · rcases gs with (_ | ⟨g, gs⟩) <;> norm_num at *
    have h_block_max_Q : block_max (takeLargest g (A ∪ Ioc prev c)) = c := by
      have h_block_max_Q : c ∈ takeLargest g (A ∪ Ioc prev c) := by
        have h_c_in_takeLargest : c ∈ A ∪ Ioc prev c := by
          cases h_chain
          aesop
        have h_c_in_takeLargest :
          ∀ x ∈ A ∪ Ioc prev c, x ∉ takeLargest g (A ∪ Ioc prev c) → x < c := by
          intros x hx hx_not_in_takeLargest
          have h_x_lt_c : x < c := by
            have h_x_lt_c : ∀ y ∈ takeLargest g (A ∪ Ioc prev c), x < y := by
              intros y hy
              apply takeLargest_lt_of_not_mem g (A ∪ Ioc prev c) x y hx hx_not_in_takeLargest hy
                  (by exact fun h ↦ hx_not_in_takeLargest <| h ▸ hy)
            have h_takeLargest_nonempty : (takeLargest g (A ∪ Ioc prev c)).Nonempty := by
              apply takeLargest_nonempty
              · linarith
              · exact ⟨_, h_c_in_takeLargest⟩
            obtain ⟨y, hy⟩ := h_takeLargest_nonempty
            have h_y_le_c : y ≤ c := by
              have h_y_le_c : y ∈ A ∪ Ioc prev c := by exact takeLargest_subset _ _ hy
              simp +zetaDelta at *
              nontriviality
              cases h_y_le_c <;> simp_all +decide
              linarith [h_le y ‹_›]
            linarith [h_x_lt_c y hy]
          exact h_x_lt_c
        exact not_not.1 fun h ↦ lt_irrefl c <| h_c_in_takeLargest c ‹_› h
      have h_block_max_Q : ∀ x ∈ takeLargest g (A ∪ Ioc prev c), x ≤ c := by
        intros x hx
        have h_x_le_c : x ∈ A ∪ Ioc prev c := by exact takeLargest_subset _ _ hx
        simp +zetaDelta at *
        cases h_x_le_c <;> [exact le_trans (h_le x ‹_›) (le_of_lt h_chain.1); exact by linarith]
      unfold block_max
      grind +suggestions
    rw [show
        forwardAux prev (c :: cs) (g :: gs) A =
          (takeLargest g (A ∪ Ioc prev c) ::
              (forwardAux c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))).1,
            (forwardAux c cs gs ((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c))).2)
        from ?_]
    · rw [List.map_cons, h_block_max_Q, ih]
      · exact h_chain.2
      · exact h_len
      · simp +zetaDelta at *
        rintro a (ha | ha) ha' <;> [exact le_trans (h_le a ha) (le_of_lt h_chain.1); exact ha.2]
      · exact h_pos.2
      · intro r hr
        have h_card_r : g + (take (r + 1) gs).sum ≤ #A + (cs[r]?.getD 0 - prev) := by grind
        have h_card_r :
          #((A ∪ Ioc prev c) \ takeLargest g (A ∪ Ioc prev c)) = #A + (c - prev) - g := by
          rw [card_sdiff]
          rw [Finset.inter_eq_left.mpr (takeLargest_subset _ _)]
          rw [card_union_of_disjoint]
          · rw [takeLargest_card]
            · simp +arith +decide
            · rw [card_union_of_disjoint]
              · specialize h_card 0
                aesop
              · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                    linarith [h_le x hx₁, Finset.mem_Ioc.mp hx₂]
          · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
                linarith [h_le x hx₁, Finset.mem_Ioc.mp hx₂]
        grind
    · grind +locals

lemma forwardBlocks_map_block_max (P : NC n k) : P.forwardBlocks.map block_max = P.blockMaxima := by
  apply forwardAux_map_block_max
  · apply List.isChain_cons.mpr
    refine' ⟨_, blockMaxima_strict_chain P⟩
    intro y hy
    cases n with
    | zero =>
      have h_empty : P.parts = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ by
          have := P.nonempty_of_mem_parts hx
          obtain ⟨a, ha⟩ := this
          exact absurd (P.le hx ha) (by simp)
      simp [NC.blockMaxima, sorted_blocks, h_empty] at hy
    | succ n =>
      have := blockMaxima_head_pos P
      aesop
  · exact minimumGaps_length P ▸ rfl
  · aesop
  · exact fun g a ↦ minimumGaps_pos P g a
  · intro r hr
    specialize hr
    have := blockMaxima_ge_partial_gaps P r hr
    aesop

/-- The sizes of the forward blocks equal minimumGaps(P).
-/
lemma forwardBlocks_map_card (P : NC n k) : P.forwardBlocks.map card = P.minimumGaps := by
  have h_forward_aux : (P.forwardBlocks.map card) = P.minimumGaps := by
    have h_chain : (0 :: P.blockMaxima).IsChain (· < ·) := by
      have h_chain : (P.blockMaxima).IsChain (· < ·) := by
        -- Apply the lemma that states the blockMaxima is a strict chain.
        apply blockMaxima_strict_chain
      rcases n with (_ | n)
      · have h_empty : P.parts = ∅ :=
          eq_empty_of_forall_notMem fun x hx ↦ by
            have := P.nonempty_of_mem_parts hx
            obtain ⟨a, ha⟩ := this
            exact absurd (P.le hx ha) (by simp)
        simp [NC.blockMaxima, sorted_blocks, h_empty]
      · cases h : P.blockMaxima <;> simp_all +decide [isChain_cons_cons]
        have := P.blockMaxima_head_pos
        aesop
    have h_len : P.minimumGaps.length = P.blockMaxima.length := by
      -- The length of the minimum gaps is equal to the length of the block maxima because each step in the minimum gaps corresponds to a step in the block maxima.
      apply minimumGaps_length
    have h_pos : ∀ g ∈ P.minimumGaps, 0 < g := by
      -- By definition of minimumGaps, each element is a positive integer.
      intros g hg
      apply minimumGaps_pos P g hg
    have h_card :
      ∀ r < P.blockMaxima.length, (P.minimumGaps.take (r + 1)).sum ≤ P.blockMaxima[r]! := by
      intro r hr
      have := blockMaxima_ge_partial_gaps P r hr
      aesop
    have h_forward_aux :
      ∀ (prev : ℕ) (cs gs : List ℕ) (A : Finset ℕ),
        (prev :: cs).IsChain (· < ·) →
          cs.length = gs.length →
            (∀ a ∈ A, a ≤ prev) →
              (∀ g ∈ gs, 0 < g) →
                (∀ r < cs.length, A.card + (cs[r]! - prev) ≥ (gs.take (r + 1)).sum) →
                  (forwardAux prev cs gs A).1.map card = gs := by
      intros prev cs gs A h_chain h_len h_le h_pos h_card
      induction' cs with c cs ih generalizing gs A prev <;> simp_all +decide [forwardAux]
      · exact eq_nil_of_length_eq_zero h_len.symm
      · rcases gs with (_ | ⟨g, gs⟩) <;> simp_all +decide [forwardAux]
        refine' ⟨_, ih _ _ _ _ rfl _ _ _⟩
        · apply takeLargest_card
          specialize h_card 0
          simp_all +decide
          refine' le_trans h_card _
          rw [card_union_of_disjoint]
          · simp +arith +decide [Nat.card_Ioc]
          · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
                not_lt_of_ge (h_le x hx₁) (Finset.mem_Ioc.mp hx₂ |>.1)
        · exact h_chain.2
        · simp +contextual
          rintro a (ha | ha) ha' <;> [exact le_trans (h_le a ha) (le_of_lt h_chain.1); exact ha.2]
        · exact h_pos.2
        · intro r hr
          have := h_card (r + 1) (by linarith)
          simp_all +decide [take]
          have h_card_union : (A ∪ Ioc prev c).card = A.card + (c - prev) := by
            rw [card_union_of_disjoint]
            · simp +decide [Nat.card_Ioc]
            · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
                  not_lt_of_ge (h_le x hx₁) (Finset.mem_Ioc.mp hx₂ |>.1)
          have h_card_union : (takeLargest g (A ∪ Ioc prev c)).card = g := by
            apply takeLargest_card
            specialize h_card 0
            simp_all +decide [take]
          grind +qlia
    grind +locals
  exact h_forward_aux

/-- Forward blocks are sorted by blockRel (since maxima c₁ < ⋯ < cₕ
    and blockRel sorts primarily by block_max).
-/
lemma forwardBlocks_pairwise_blockRel (P : NC n k) :
    P.forwardBlocks.Pairwise (fun A B ↦ blockRel A B ∧ A ≠ B) := by
  have h_sorted : List.Pairwise (fun A B ↦ block_max A < block_max B) P.forwardBlocks := by
    have h_chain : (P.forwardBlocks.map block_max).IsChain (· < ·) := by
      simpa [forwardBlocks_map_block_max] using P.blockMaxima_strict_chain
    simpa [pairwise_map] using (List.isChain_iff_pairwise.mp h_chain)
  refine' Pairwise.imp_of_mem _ h_sorted
  intro a b ha hb hab
  refine' ⟨_, _⟩
  · exact Prod.Lex.left _ _ hab
  · grind

/-- sorted_blocks of F(P) equals forwardBlocks of P.
-/
lemma forwardMap_sorted_blocks (P : NC n k) :
    (maximaPacketsMinimumGapsForwardMap P).sorted_blocks = P.forwardBlocks := by
  convert toFinset_sort _ _
  rotate_left
  exact Finset ℕ
  exact fun A B ↦ blockRel A B
  all_goals try infer_instance
  exact P.forwardBlocks
  · convert P.forwardBlocks_pairwise_blockRel.nodup using 1
    constructor
    aesop
  · constructor <;> intro h
    · convert toFinset_sort _ _
      exact Pairwise.imp_of_mem (fun x y h ↦ h.2) (forwardBlocks_pairwise_blockRel P)
    · convert h.mpr _
      exact Pairwise.imp_of_mem (fun x y h ↦ h.1) (forwardBlocks_pairwise_blockRel P)

/-- blockMaxima is preserved by the forward map.
-/
lemma forwardMap_blockMaxima (P : NC n k) :
    (maximaPacketsMinimumGapsForwardMap P).blockMaxima = P.blockMaxima := by
  unfold NC.blockMaxima
  convert forwardBlocks_map_block_max P using 1
  rw [forwardMap_sorted_blocks]

/-- blockSizes of F(P) equals minimumGaps of P.
-/
lemma forwardMap_blockSizes (P : NC n k) :
    (maximaPacketsMinimumGapsForwardMap P).blockSizes = P.minimumGaps := by
  convert P.forwardBlocks_map_card
  exact congr_arg _ (forwardMap_sorted_blocks _)

/-- derivedMinima of minimumGaps gives blockMinima.
-/
lemma derivedMinima_minimumGaps (P : NC n k) : derivedMinima P.minimumGaps = P.blockMinima := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h_empty : P.parts = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        have := P.nonempty_of_mem_parts hx
        obtain ⟨a, ha⟩ := this
        exact absurd (P.le hx ha) (by simp)
    simp [NC.blockMinima, NC.blocksByMin, NC.minimumGaps, h_empty, derivedMinima]
  have h_first_min : (P.blockMinima ++ [n + 1])[0]! = 1 := by
    -- The minimum of the blockMinima is 1 because the partition includes all numbers from 1 to n.
    have h_min : 1 ∈ P.blockMinima := by
      -- Since P is a partition of {1, ..., n}, every element in {1, ..., n} must be in exactly one block. The minimum of a block is the smallest element in that block.
      have h_min_one : ∃ B ∈ P.parts, 1 ∈ B := by
        have h_one_in_partition : 1 ∈ Icc 1 n := by
          simp
          omega
        have := P.FP.sup_parts
        replace this := Finset.ext_iff.mp this 1
        aesop
      obtain ⟨B, hB₁, hB₂⟩ := h_min_one
      simp_all +decide [blockMinima, blocksByMin]
      use B
      simp_all +decide [blockMin]
      split_ifs <;> simp_all +decide [min']
      exact le_antisymm (inf'_le _ hB₂)
          (le_inf' _ _ fun x hx ↦ Nat.one_le_of_lt <| Finset.mem_Icc.mp (P.FP.le hB₁ hx) |>.1)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp h_min
    have h_sorted : List.Pairwise (· ≤ ·) P.blockMinima := by
      have h_sorted : List.Pairwise (fun x1 x2 ↦ blockMin x1 ≤ blockMin x2) P.blocksByMin := by
        have h_sorted :
          List.Pairwise (fun x1 x2 ↦ blockMin x1 ≤ blockMin x2)
            (P.parts.toList.mergeSort (fun A B ↦ blockMin A ≤ blockMin B)) := by
          have h_mergeSort :
            ∀ (l : List (Finset ℕ)),
              List.Pairwise (fun x1 x2 ↦ blockMin x1 ≤ blockMin x2)
                (l.mergeSort (fun A B ↦ blockMin A ≤ blockMin B)) :=
            by grind +suggestions
          exact h_mergeSort P.parts.toList
        exact h_sorted
      grind +locals
    rcases i with ⟨_ | i, hi⟩ <;> simp_all +decide [pairwise_iff_get]
    have h_first_min : P.blockMinima[0] ≤ P.blockMinima[i + 1] := by
      exact h_sorted ⟨0, by linarith⟩ ⟨i + 1, by linarith⟩ (Nat.succ_pos _)
    have h_first_min : 1 ≤ P.blockMinima[0] := by
      have h_first_min : ∀ x ∈ P.blockMinima, 1 ≤ x := by
        intros x hx
        have h_min : ∀ B ∈ P.parts, 1 ≤ blockMin B := by
          intros B hB
          have h_min : ∀ x ∈ B, 1 ≤ x := by exact fun x hx ↦ Finset.mem_Icc.mp (P.FP.le hB hx) |>.1
          unfold blockMin
          aesop
        have h_min : ∀ x ∈ P.blocksByMin, 1 ≤ blockMin x := by
          intros x hx
          have h_min : x ∈ P.parts := by exact Finset.mem_toList.mp (List.mem_mergeSort.mp hx)
          exact h_min |> fun h ↦ h_min |> fun h ↦ by grind
        unfold NC.blockMinima at hx
        aesop
      exact h_first_min _ (by simp)
    grind
  refine' ext_get _ _ <;> simp_all +decide [derivedMinima]
  · convert minimumGaps_length P using 1
    rw [blockMinima_length, blockMaxima_length]
  · have := minimumGaps_partial_sum P
    intro r hr₁ hr₂
    have := this (r - 1)
    rcases r <;> simp_all +decide [take_add_one]
    have := this _ (Nat.lt_of_succ_lt hr₂)
    simp_all +decide
    cases h : P.minimumGaps[‹_›]? <;> simp_all +decide [add_comm]
    · linarith
    · rw [eq_tsub_iff_add_eq_of_le] at this
      · convert this using 1
        norm_num [add_assoc, sum_eq_foldl]
      · have h_min_ge_one : ∀ B ∈ P.parts, 1 ≤ blockMin B := by
          intros B hB
          have h_min_ge_one : ∀ x ∈ B, 1 ≤ x := by
            exact fun x hx ↦ Finset.mem_Icc.mp (P.FP.le hB hx) |>.1
          unfold blockMin
          aesop
        have h_min_ge_one : ∀ B ∈ P.blocksByMin, 1 ≤ blockMin B := by
          unfold NC.blocksByMin
          aesop
        unfold NC.blockMinima
        aesop

/-- In a noncrossing partition, if x ∈ B and min(C) < x < max(C) with B ≠ C,
    then B is nested inside C: min(C) ≤ min(B) and max(B) ≤ max(C). -/
lemma nc_nested_of_element_in_interval (P : NC n k) (B C : Finset ℕ) (hB : B ∈ P.parts)
    (hC : C ∈ P.parts) (hBC : B ≠ C) (x : ℕ) (hx : x ∈ B) (hxC_lo : blockMin C < x)
    (hxC_hi : x < block_max C) : blockMin C < blockMin B ∧ block_max B < block_max C := by
  constructor
  · contrapose! hBC
    by_cases hBC_eq : blockMin B = blockMin C
    · have hBC_eq_parts : blockMin B ∈ B ∧ blockMin B ∈ C := by
        unfold blockMin at *
        split_ifs at * <;> simp_all +decide [min']
        exact ⟨hBC_eq ▸ min'_mem _ _, min'_mem _ _⟩
      exact not_not.1 fun h ↦
          Finset.disjoint_left.mp (P.FP.disjoint hB hC h) hBC_eq_parts.1 hBC_eq_parts.2
    · have h_crossing : blockMin B < blockMin C := by exact lt_of_le_of_ne hBC hBC_eq
      have h_crossing : ∃ a ∈ B, ∃ c ∈ B, ∃ b ∈ C, ∃ d ∈ C, a < b ∧ b < c ∧ c < d := by
        unfold blockMin block_max at *
        split_ifs at * <;> simp_all +decide [min', max']
        grind
      exact False.elim <|
          P.isNoncrossing B hB C hC (by aesop) _ h_crossing.choose_spec.1 _
            h_crossing.choose_spec.2.choose_spec.1 _
            h_crossing.choose_spec.2.choose_spec.2.choose_spec.1 _
            h_crossing.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.1
            h_crossing.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.1
            h_crossing.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.2.1
            h_crossing.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2.2.2
  · by_contra h_contra
    have h_cross : ∃ a b c d, a ∈ C ∧ b ∈ B ∧ c ∈ C ∧ d ∈ B ∧ a < b ∧ b < c ∧ c < d := by
      obtain ⟨a, ha⟩ : ∃ a ∈ C, a = blockMin C := by
        unfold blockMin
        split_ifs <;> simp_all +decide [min']
        exact min'_mem _ ‹_›
      obtain ⟨b, hb⟩ : ∃ b ∈ B, b = x := by use x
      obtain ⟨c, hc⟩ : ∃ c ∈ C, c = block_max C := by
        unfold block_max
        split_ifs <;> simp_all +decide [max'_mem]
      obtain ⟨d, hd⟩ : ∃ d ∈ B, d = block_max B := by
        unfold block_max
        split_ifs <;> simp_all +decide [max'_mem]
      by_cases h_eq : block_max B = block_max C
      · have := P.FP.disjoint hB hC hBC
        simp_all +decide [Finset.disjoint_left]
        grind
      · exact ⟨a, b, c, d, ha.1, hb.1, hc.1, hd.1, by omega, by omega, by omega⟩
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ := h_cross
    exact
      absurd (P.isNoncrossing C hC B hB (Ne.symm hBC) a ha c hc b hb d hd hab hbc hcd) (by tauto) 

/-- Invariant: at step j, the scan state matches P restricted to {1,...,j}.
    - finished contains completed blocks (those with max ≤ j)
    - stack contains partial blocks (those with min ≤ j < max), restricted to elements ≤ j
    The stack is ordered innermost-first (top = most recently opened). -/
def ScanMatchesP (P : NC n k) (j : ℕ) (st : ScanState) : Prop :=
  -- finished = blocks of P with max ≤ j
  st.finished.toFinset = (P.parts.filter (fun B ↦ block_max B ≤ j)) ∧
    -- stack = blocks of P with min ≤ j < max, restricted to elements ≤ j
      -- (ordered innermost first, but for now just check the set of partial blocks)
    st.stack.toFinset =
      (P.parts.filter (fun B ↦ blockMin B ≤ j ∧ j < block_max B)).image (fun B ↦ B.filter (· ≤ j))

/-! ### Helper lemmas for scanMatchesP_step -/

/-- ScanNC holds at every foldl step.
-/
lemma scanNC_foldl (openers closers : Finset ℕ) (j : ℕ) :
    ScanNC ((List.range j).foldl (fun st idx ↦ scanStep openers closers (idx + 1) st) ⟨[], []⟩) j := by
  induction' j with j ih
  · exact scanNC_init
  · rw [List.range_succ]
    simpa using scanNC_step openers closers j _ ih

/-- Membership in blockMinima.toFinset ↔ being a block minimum.
-/
lemma mem_blockMinima_toFinset_iff (P : NC n k) (x : ℕ) :
    x ∈ P.blockMinima.toFinset ↔ ∃ B ∈ P.parts, blockMin B = x := by
  unfold NC.blockMinima NC.blocksByMin
  aesop

/-- Membership in blockMaxima.toFinset ↔ being a block maximum.
-/
lemma mem_blockMaxima_toFinset_iff (P : NC n k) (x : ℕ) :
    x ∈ P.blockMaxima.toFinset ↔ ∃ B ∈ P.parts, block_max B = x := by
  simp [blockMaxima, sorted_blocks]

/-- Block minimum of a nonempty block is positive.
-/
lemma blockMin_pos_of_mem (P : NC n k) (B : Finset ℕ) (hB : B ∈ P.parts) : 0 < blockMin B := by
  -- By definition of $blockMin$, since $B$ is a nonempty block, $B$ has a smallest element, which is positive.
  have h_min_pos : ∀ b ∈ B, 1 ≤ b := by exact fun x hx ↦ Finset.mem_Icc.mp (P.FP.le hB hx) |>.1
  unfold blockMin
  aesop

/-- blockMin B ≤ block_max B for a block in the partition.
-/
lemma blockMin_le_block_max_of_mem_parts (P : NC n k) (B : Finset ℕ) (hB : B ∈ P.parts) :
    blockMin B ≤ block_max B := by exact blockMin_le_blockMax_of_mem P B hB

/-- Block minima are unique: distinct blocks have distinct minima.
-/
lemma blockMin_injective (P : NC n k) (B C : Finset ℕ) (hB : B ∈ P.parts) (hC : C ∈ P.parts)
    (hBC : B ≠ C) : blockMin B ≠ blockMin C := by
  intros h_min_eq
  have h_min_shared : B.min' (P.nonempty_of_mem_parts hB) = C.min' (P.nonempty_of_mem_parts hC) := by
    unfold blockMin at h_min_eq
    grind
  have := P.FP.disjoint hB hC hBC
  simp_all +decide [Finset.disjoint_left]
  exact this (min'_mem _ (P.nonempty_of_mem_parts hB))
      (h_min_shared ▸ min'_mem _ (P.nonempty_of_mem_parts hC))

/-- Block maxima are unique: distinct blocks have distinct maxima.
-/
lemma block_max_injective (P : NC n k) (B C : Finset ℕ) (hB : B ∈ P.parts) (hC : C ∈ P.parts)
    (hBC : B ≠ C) : block_max B ≠ block_max C := by
  -- Assume for contradiction that `block_max B = block_max C`.
  by_contra h_eq_max
  obtain ⟨x, hx⟩ : ∃ x, x ∈ B ∧ x ∈ C ∧ x = block_max B := by
    unfold block_max at *
    split_ifs at * <;> simp_all +decide [max'_mem]
    exact h_eq_max ▸ max'_mem _ _
  have := P.FP.disjoint hB hC hBC
  simp_all +decide [Finset.disjoint_left]
  exact this hx.1 hx.2.1

/-- If j+1 ∈ B and C is a different partial block at step j, then the noncrossing
    property forces blockMin C < blockMin B (B is the innermost partial block).
-/
lemma innermost_partial_block (P : NC n k) (j : ℕ) (B C : Finset ℕ) (hB : B ∈ P.parts)
    (hC : C ∈ P.parts) (hBC : B ≠ C) (hjB : j + 1 ∈ B) (hCmin : blockMin C ≤ j)
    (hCmax : j < block_max C) (hCmax' : block_max C ≠ j + 1) : blockMin C < blockMin B := by
  apply (nc_nested_of_element_in_interval P B C hB hC hBC (j + 1) hjB (by linarith)
        (by exact lt_of_le_of_ne hCmax (Ne.symm hCmax'))).left

/-- In a noncrossing partition with ScanMatchesP and ScanNC,
    the stack top corresponds to the innermost partial block containing j+1.
-/
lemma scanMatchesP_stack_top (P : NC n k) (j : ℕ) (st : ScanState) (hm : ScanMatchesP P j st)
    (hnc : ScanNC st j) (B : Finset ℕ) (hB : B ∈ P.parts) (hBmin : blockMin B ≤ j)
    (hBmax : j < block_max B)
    (hinner : ∀ C ∈ P.parts, C ≠ B → blockMin C ≤ j → j < block_max C → blockMin C < blockMin B) :
    ∃ rest, st.stack = B.filter (· ≤ j) :: rest := by
  obtain ⟨rest, hrest⟩ :=
    List.mem_iff_get.mp
      (show {x ∈ B | x ≤ j} ∈ st.stack from by
        have := hm.2
        replace this := Finset.ext_iff.mp this (B.filter (· ≤ j))
        aesop)
  rcases rest with ⟨_ | rest, hrest⟩ <;> simp_all +decide
  · rcases st with ⟨_ | ⟨x, xs⟩, _ | ⟨y, ys⟩⟩ <;> simp_all +decide
    · contradiction
    · contradiction
  · obtain ⟨D, hD⟩ :=
      Finset.mem_image.mp
        (hm.2.symm ▸ List.mem_toFinset.mpr (show st.stack[0] ∈ st.stack from by simp))
    have := hnc.2.1 0 (rest + 1) (by linarith) (by linarith)
    simp_all +decide
    have h_min_D : blockMin D ∈ D.filter (· ≤ j) := by
      have h_min_D : blockMin D ∈ D := by
        have h_blockMin_D_in_D : D.Nonempty := by
          exact nonempty_of_ne_empty (by
                rintro rfl
                simp_all +decide [blockMin])
        exact min'_mem _ h_blockMin_D_in_D |> fun h ↦ by
            unfold blockMin
            aesop
      exact Finset.mem_filter.mpr ⟨h_min_D, hD.1.2.1⟩
    have h_min_B : blockMin B ∈ B.filter (· ≤ j) := by
      simp_all +decide [blockMin]
      split_ifs <;> simp_all +decide [min']
      exact min'_mem _ ‹_›
    grind +splitIndPred

/-- Base case: at step 0, both finished and stack are empty.
-/
lemma scanMatchesP_base (P : NC n k) : ScanMatchesP P 0 ⟨[], []⟩ := by
  constructor
  · ext B
    simp +zetaDelta at *
    intro hB h
    exact absurd h
        (ne_of_gt
          (lt_of_lt_of_le (blockMin_pos_of_mem P B hB) (blockMin_le_block_max_of_mem_parts P B hB)))
  · ext
    simp [mem_image]
    intro x hx hx' hx''
    have := blockMin_pos_of_mem P x hx
    aesop

/-- Case 1: j+1 is both opener and closer (singleton block).
-/
lemma scanMatchesP_ind_case1 (P : NC n k) (j : ℕ) (st : ScanState) (hm : ScanMatchesP P j st)
    (hop : j + 1 ∈ P.blockMinima.toFinset) (hcl : j + 1 ∈ P.blockMaxima.toFinset) :
    ScanMatchesP P (j + 1) { st with finished := st.finished ++ [{j + 1}] } := by
  constructor
  · -- By definition of `blockMinima` and `blockMaxima`, there exist blocks B and C such that blockMin B = j+1 and block_max C = j+1.
    obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, blockMin B = j + 1 := by
      -- Apply the lemma that states an element is in the blockMinima.toFinset if and only if there exists a block in the parts with that blockMin.
      apply (mem_blockMinima_toFinset_iff P (j + 1)).mp hop
    obtain ⟨C, hC⟩ : ∃ C ∈ P.parts, block_max C = j + 1 := by
      exact (mem_blockMaxima_toFinset_iff P (j + 1)).mp hcl
    generalize_proofs at *
    have hBC : B = C := by
      have h_eq : j + 1 ∈ B ∧ j + 1 ∈ C := by
        unfold blockMin block_max at *
        split_ifs at hB hC <;> simp_all +decide [min', max']
        exact ⟨by simpa [← hB.2] using min'_mem B ‹_›, by simpa [← hC.2] using max'_mem C ‹_›⟩
      have h_disjoint : ∀ B C : Finset ℕ, B ∈ P.parts → C ∈ P.parts → B ≠ C → Disjoint B C := by
        intros B C hB hC hBC
        exact (by
            have := P.FP.supIndep
            simp_all +decide
            have := this.pairwiseDisjoint
            simp_all +decide [Finset.disjoint_left]
            exact fun x hx hx' ↦ Finset.disjoint_left.mp (this hB hC hBC) hx hx')
      exact not_not.1 fun h ↦ Finset.disjoint_left.mp (h_disjoint B C hB.1 hC.1 h) h_eq.1 h_eq.2
    generalize_proofs at *
    have hB_singleton : B = {j + 1} := by
      have hB_singleton : blockMin B = j + 1 ∧ block_max B = j + 1 := by grind
      generalize_proofs at *
      unfold blockMin block_max at hB_singleton
      simp_all +decide [min', max']
      split_ifs at hB_singleton <;> simp_all +decide [inf'_eq_csInf_image, sup'_eq_csSup_image]
      exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨by assumption, fun x hx ↦
            le_antisymm
              (hB_singleton.2 ▸ le_csSup (by exact Set.Finite.bddAbove <| Finset.finite_toSet _) hx)
              (hB_singleton.1 ▸
                csInf_le (by exact Set.Finite.bddBelow <| Finset.finite_toSet _) hx)⟩
    generalize_proofs at *
    have hB_singleton :
      {B ∈ P.parts | block_max B ≤ j + 1} = {B ∈ P.parts | block_max B ≤ j} ∪ {B} := by
      ext B
      simp [hB_singleton]
      constructor <;> intro hB <;> simp_all +decide
      exact or_iff_not_imp_left.2 fun h ↦
          Nat.le_of_lt_succ <|
            lt_of_le_of_ne hB.2 <| by
              intro t
              have := block_max_injective P B C hB.1 hC.1 h
              aesop
      grind +ring
    generalize_proofs at *
    have := hm.1
    aesop
  · -- Since $j+1$ is both an opener and a closer, there exists a block $B$ in $P.parts$ such that $blockMin B = j+1$ and $block_max B = j+1$.
    obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, blockMin B = j + 1 ∧ block_max B = j + 1 := by
      obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, blockMin B = j + 1 := by
        -- Apply the lemma that states an element is in the blockMinima.toFinset if and only if there exists a block in the parts with that blockMin.
        apply (mem_blockMinima_toFinset_iff P (j + 1)).mp hop
      obtain ⟨C, hC⟩ : ∃ C ∈ P.parts, block_max C = j + 1 := by
        exact (mem_blockMaxima_toFinset_iff P (j + 1)).mp hcl
      have hBC : B = C := by
        have h_eq : j + 1 ∈ B ∧ j + 1 ∈ C := by
          unfold blockMin block_max at *
          split_ifs at hB hC <;> simp_all +decide [min', max']
          exact ⟨by simpa [← hB.2] using min'_mem B ‹_›, by simpa [← hC.2] using max'_mem C ‹_›⟩
        have h_disjoint : ∀ B C : Finset ℕ, B ∈ P.parts → C ∈ P.parts → B ≠ C → Disjoint B C := by
          intros B C hB hC hBC
          exact (by
              have := P.FP.supIndep
              simp_all +decide
              have := this.pairwiseDisjoint
              simp_all +decide [Finset.disjoint_left]
              exact fun x hx hx' ↦ Finset.disjoint_left.mp (this hB hC hBC) hx hx')
        exact not_not.1 fun h ↦ Finset.disjoint_left.mp (h_disjoint B C hB.1 hC.1 h) h_eq.1 h_eq.2
      use B, hB.left, hB.right, hBC ▸ hC.right
    have hB_singleton : B = {j + 1} := by
      unfold blockMin block_max at hB
      split_ifs at hB <;> simp_all +decide [min', max']
      exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨by assumption, fun x hx ↦
            le_antisymm (hB.2.2 ▸ le_sup' (fun x ↦ x) hx) (hB.2.1 ▸ inf'_le _ hx)⟩
    convert hm.2 using 1
    ext
    simp
    constructor <;> rintro ⟨a, ⟨ha₁, ha₂, ha₃⟩, rfl⟩ <;> use a <;> simp_all +decide [Finset.ext_iff]
    · grind +suggestions
    · grind +suggestions

/-- Case 2: j+1 is opener only (new block opens).
-/
lemma scanMatchesP_ind_case2 (P : NC n k) (j : ℕ) (st : ScanState) (hm : ScanMatchesP P j st)
    (hnc : ScanNC st j) (hop : j + 1 ∈ P.blockMinima.toFinset)
    (hncl : j + 1 ∉ P.blockMaxima.toFinset) :
    ScanMatchesP P (j + 1) { st with stack := {j + 1} :: st.stack } := by
  have hB : ∃ B ∈ P.parts, blockMin B = j + 1 := by
    exact (mem_blockMinima_toFinset_iff P (j + 1)).mp hop
  generalize_proofs at *
  obtain ⟨B, hB₁, hB₂⟩ := hB
  have hB₃ : block_max B > j + 1 := by
    have hB₃ : block_max B ≠ j + 1 := by
      exact fun h ↦
        hncl <| by
          rw [mem_blockMaxima_toFinset_iff]
          exact ⟨B, hB₁, h⟩
    generalize_proofs at *
    exact lt_of_le_of_ne (hB₂ ▸ blockMin_le_block_max_of_mem_parts P B hB₁) (Ne.symm hB₃)
  have hB₄ : ∀ x ∈ B, x ≥ j + 1 := by
    intros x hx
    have h_min : blockMin B ≤ x := by
      unfold blockMin
      generalize_proofs at *
      split_ifs <;> [exact min'_le _ _ hx; exact False.elim <| notMem_empty x <| by aesop]
    generalize_proofs at *
    rw [hB₂] at h_min
    exact h_min
  have hB₅ : B.filter (· ≤ j + 1) = {j + 1} := by
    have hB₅ : j + 1 ∈ B := by
      unfold blockMin at hB₂
      split_ifs at hB₂
      simp_all +decide [min']
      exact hB₂ ▸ min'_mem _ ‹_›
    generalize_proofs at *
    grind
  generalize_proofs at *
  constructor <;> simp_all +decide [ScanMatchesP]
  · ext B
    simp
    intro hB
    constructor <;> intro h <;> contrapose! hncl <;> simp_all +decide [blockMaxima]
    · grind
    · use B
      simp_all +decide [sorted_blocks]
      linarith
  · ext
    simp
    constructor
    · rintro (rfl | ⟨a, ⟨ha₁, ha₂, ha₃⟩, rfl⟩)
      · exact ⟨B, ⟨hB₁, hB₂.le, hB₃⟩, hB₅⟩
      · refine' ⟨a, ⟨ha₁, _, _⟩, _⟩
        · grind
        · refine' lt_of_le_of_ne ha₃ _
          contrapose! hncl
          exact hncl.symm ▸ by simpa using mem_blockMaxima_toFinset_iff P _ |>.2 ⟨a, ha₁, rfl⟩
        · ext x
          simp
          intro hx
          constructor <;> intro hx' <;> contrapose! hx' <;> simp_all +decide [Finset.ext_iff]
          · refine' lt_of_le_of_ne hx' (Ne.symm _)
            rintro rfl
            have := P.FP.disjoint ha₁ hB₁
            simp_all +decide [Finset.disjoint_left]
            exact this (by
                  rintro rfl
                  linarith)
                hx (hB₅ _ |>.2 rfl |>.1)
          · grind
    · rintro ⟨a, ⟨ha₁, ha₂, ha₃⟩, rfl⟩
      by_cases ha₄ : blockMin a = j + 1 <;> simp_all +decide [Finset.ext_iff]
      · have h_eq : a = B := by
          exact not_not.1 fun h ↦ by
              have := blockMin_injective P a B ha₁ hB₁ h
              aesop
        generalize_proofs at *
        aesop
      · grind +suggestions

/-- When no block has max = j+1, the filter for finished blocks doesn't change.
-/
lemma filter_block_max_no_change (P : NC n k) (j : ℕ) (hncl : j + 1 ∉ P.blockMaxima.toFinset) :
    P.parts.filter (fun B ↦ block_max B ≤ j + 1) = P.parts.filter (fun B ↦ block_max B ≤ j) := by
  ext B
  simp +zetaDelta at *
  contrapose! hncl
  convert mem_blockMaxima_toFinset_iff P (block_max B) |>.2 ⟨B, hncl.1, rfl⟩ using 1
  · ext
    simp [mem_toFinset]
  · omega

/-- When j+1 ∉ blockMinima and j+1 ∉ blockMaxima, the set of partial blocks is unchanged.
-/
lemma filter_partial_no_change (P : NC n k) (j : ℕ) (hnop : j + 1 ∉ P.blockMinima.toFinset)
    (hncl : j + 1 ∉ P.blockMaxima.toFinset) :
    P.parts.filter (fun B ↦ blockMin B ≤ j + 1 ∧ j + 1 < block_max B) =
      P.parts.filter (fun B ↦ blockMin B ≤ j ∧ j < block_max B) := by
  ext B
  by_cases hB : B ∈ P.parts <;> simp +decide [hB]
  constructor <;> intro h <;> constructor <;> try linarith
  · contrapose! hnop
    simp_all +decide
    convert List.mem_map.mpr ⟨B, ?_, rfl⟩
    · grind
    · unfold NC.blocksByMin
      aesop
  · exact lt_of_le_of_ne h.2
        (Ne.symm <| by
          intro t
          exact hncl <| by simpa [t] using mem_blockMaxima_toFinset_iff P (j + 1) |>.2 ⟨B, hB, t⟩)

/-- For a block D disjoint from B containing j+1, the filter at j+1 equals the filter at j.
-/
lemma filter_le_succ_of_not_mem (D : Finset ℕ) (j : ℕ) (hD : j + 1 ∉ D) :
    D.filter (· ≤ j + 1) = D.filter (· ≤ j) := by grind

/-- When j+1 ∈ B and B is the only block with blockMin B = j+1 among partial blocks,
    the image of the partial filter with (·.filter (· ≤ j+1)) equals
    the old image with B's entry replaced.
-/
lemma image_filter_update (P : NC n k) (j : ℕ) (B : Finset ℕ) (hBparts : B ∈ P.parts)
    (hBmem : j + 1 ∈ B) (hBmin : blockMin B ≤ j) (hBmax : j < block_max B)
    (hDisj : ∀ D ∈ P.parts, D ≠ B → j + 1 ∉ D) :
    (P.parts.filter (fun D ↦ blockMin D ≤ j ∧ j < block_max D)).image
        (fun D ↦ D.filter (· ≤ j + 1)) =
      ((P.parts.filter (fun D ↦ blockMin D ≤ j ∧ j < block_max D)).image
            (fun D ↦ D.filter (· ≤ j))) \
          {B.filter (· ≤ j)} ∪
        {B.filter (· ≤ j + 1)} := by
  ext
  simp +zetaDelta at *
  constructor <;> intro h
  · obtain ⟨D, ⟨hDparts, hDmin, hDmax⟩, rfl⟩ := h
    by_cases hD : D = B
    · aesop
    · refine Or.inr ⟨⟨D, ⟨hDparts, hDmin, hDmax⟩, ?_⟩, ?_⟩
      · exact Eq.symm (filter_le_succ_of_not_mem D j (hDisj D hDparts hD))
      · contrapose! hDisj
        have := P.FP.disjoint hDparts hBparts
        simp_all +decide [Finset.disjoint_left]
        replace hDisj := Finset.ext_iff.mp hDisj (blockMin B)
        simp_all +decide [blockMin]
        split_ifs at * <;> simp_all +decide [min']
        exact absurd (hDisj.mpr (min'_mem _ ‹_›) |>.1) (by
              intro t
              exact this t (min'_mem _ ‹_›))
  · grind

/-- If st.stack = top :: rest and all stack elements are pairwise disjoint (from ScanNC),
    then rest.toFinset = st.stack.toFinset \ {top}.
-/
lemma rest_toFinset_eq_sdiff (top : Finset ℕ) (rest : List (Finset ℕ))
    (hpw : (top :: rest).Pairwise (fun a b ↦ _root_.Disjoint a b)) (hne : ∀ x ∈ rest, x.Nonempty) :
    rest.toFinset = (top :: rest).toFinset \ {top} := by
  simp_all +decide [Finset.ext_iff, mem_toFinset]
  intro a
  specialize hpw
  specialize hne a
  by_cases ha : a ∈ rest <;> simp_all +decide [Finset.disjoint_left]
  exact Exists.elim hne fun x hx ↦
      ⟨x, by
        specialize hpw
        have := hpw.1 a ha
        aesop⟩

/-- When block_max B = j+1 and B is the unique block with that max,
    the finished filter at j+1 = finished filter at j plus B.
-/
lemma filter_block_max_split (P : NC n k) (j : ℕ) (B : Finset ℕ) (hBparts : B ∈ P.parts)
    (hBmax : block_max B = j + 1) :
    P.parts.filter (fun D ↦ block_max D ≤ j + 1) =
      P.parts.filter (fun D ↦ block_max D ≤ j) ∪ {B} := by
  -- To prove equality of finite sets, we show each set is a subset of the other.
  apply ext
  intro D
  simp [Finset.mem_filter]
  constructor
  · by_cases h : D = B <;> simp_all +decide
    exact fun hD hD' ↦
      Nat.le_of_lt_succ
        (lt_of_le_of_ne hD' (by
            intro t
            have := P.block_max_injective D B hD hBparts h
            aesop))
  · grind

/-- When block_max B = j+1, the partial blocks at j+1 equal
    the partial blocks at j minus B.
-/
lemma filter_partial_remove_closer (P : NC n k) (j : ℕ) (B : Finset ℕ) (hBparts : B ∈ P.parts)
    (hBmax : block_max B = j + 1) (hBmin_le : blockMin B ≤ j)
    (hnop : j + 1 ∉ P.blockMinima.toFinset) :
    P.parts.filter (fun D ↦ blockMin D ≤ j + 1 ∧ j + 1 < block_max D) =
      P.parts.filter (fun D ↦ blockMin D ≤ j ∧ j < block_max D) \ {B} := by
  ext D
  constructor <;> intro hD <;> simp_all +decide [Finset.ext_iff]
  · refine' ⟨⟨_, _⟩, _⟩
    · contrapose! hnop
      have h_mem : blockMin D ∈ P.blockMinima.toFinset := by
        exact mem_blockMinima_toFinset_iff P _ |>.2 ⟨D, hD.1, rfl⟩
      convert h_mem using 1
      · ext
        simp [mem_toFinset]
      · linarith
    · grind +splitIndPred
    · contrapose! hnop
      simp_all +decide [show D = B from ext hnop]
  · refine' ⟨Nat.le_succ_of_le hD.1.2.1, lt_of_le_of_ne hD.1.2.2 (Ne.symm _)⟩
    intro h
    have := P.block_max_injective D B
    simp_all +decide 

set_option maxHeartbeats 800000 in
/-- Case 3: j+1 is closer only (block completes).
-/
lemma scanMatchesP_ind_case3 (P : NC n k) (j : ℕ) (st : ScanState) (hm : ScanMatchesP P j st)
    (hnc : ScanNC st j) (hnop : j + 1 ∉ P.blockMinima.toFinset)
    (hcl : j + 1 ∈ P.blockMaxima.toFinset) (top : Finset ℕ) (rest : List (Finset ℕ))
    (hstack : st.stack = top :: rest) :
    ScanMatchesP P (j + 1) { stack := rest, finished := st.finished ++ [insert (j + 1) top] } := by
  have hB : ∃ B ∈ P.parts, block_max B = j + 1 := by
    exact (mem_blockMaxima_toFinset_iff P (j + 1)).mp hcl
  obtain ⟨B, hBparts, hBmax⟩ := hB
  have hBmin_le : blockMin B ≤ j := by
    contrapose! hnop
    simp_all +decide [blockMin]
    convert mem_blockMinima_toFinset_iff P (j + 1) |>.2 ⟨B, hBparts, _⟩ using 1
    · ext
      simp [mem_toFinset]
    · exact le_antisymm (hBmax ▸ blockMin_le_block_max_of_mem_parts P B hBparts)
          (by simpa [blockMin] using hnop)
  have hjB : j + 1 ∈ B := by
    unfold block_max at hBmax
    split_ifs at hBmax
    simp_all +decide
    exact hBmax ▸ max'_mem _ _
  have hDisj : ∀ D ∈ P.parts, D ≠ B → j + 1 ∉ D := by
    intros D hDparts hDB hDj1
    have h_disjoint : Disjoint B D := by exact P.FP.disjoint hBparts hDparts hDB.symm
    generalize_proofs at *
    exact Finset.disjoint_left.mp h_disjoint hjB hDj1
  have htop : top = B.filter (· ≤ j) := by
    have :=
      scanMatchesP_stack_top P j st hm hnc B hBparts hBmin_le (by linarith) (by
          intros C hCparts hCB hCmin_le hCmax_gt
          apply innermost_partial_block P j B C hBparts hCparts hCB.symm hjB hCmin_le hCmax_gt
          generalize_proofs at *
          exact fun h ↦
            hDisj C hCparts hCB <| by
              have := P.FP.supIndep
              exact (by
                  have :=
                    max'_mem C (by
                        exact nonempty_of_ne_empty (by
                              rintro rfl
                              contradiction))
                  generalize_proofs at *
                  unfold block_max at h
                  aesop))
    generalize_proofs at *
    grind +ring
  have hrest :
    rest.toFinset =
      (P.parts.filter (fun D ↦ blockMin D ≤ j ∧ j < block_max D) \ {B}).image
        (fun D ↦ D.filter (· ≤ j)) := by
    have hrest :
      rest.toFinset =
        (P.parts.filter (fun D ↦ blockMin D ≤ j ∧ j < block_max D)).image
            (fun D ↦ D.filter (· ≤ j)) \
          {top} := by
      have := hm.2
      simp_all +decide [Finset.ext_iff]
      intro a
      specialize this a
      by_cases ha : a = {x ∈ B | x ≤ j} <;> simp_all +decide [Finset.ext_iff]
      · have := hnc.2.1
        simp_all +decide [ScanNC]
        contrapose! this
        use 0, 1 + idxOf a rest
        simp_all +decide [getElem_cons]
        exact ⟨by linarith [List.idxOf_lt_length_iff.mpr this], blockMin B,
            ⟨by
              have := min'_mem (B)
              simp_all +decide [blockMin]
              split_ifs <;> simp_all +decide [min'], hBmin_le⟩,
            blockMin B,
            ⟨by
              have := min'_mem (B)
              simp_all +decide [blockMin]
              split_ifs <;> simp_all +decide [min'], hBmin_le⟩,
            le_rfl⟩
      · grind +ring
    generalize_proofs at *
    ext
    simp [hrest, htop]
    constructor
    · grind
    · rintro ⟨a, ⟨⟨ha₁, ha₂, ha₃⟩, ha₄⟩, rfl⟩
      refine' ⟨⟨a, ⟨ha₁, ha₂, ha₃⟩, rfl⟩, _⟩
      intro h
      have := Finset.ext_iff.mp h (j + 1)
      simp_all +decide
      replace h := Finset.ext_iff.mp h (blockMin a)
      simp_all +decide [blockMin]
      split_ifs at * <;> simp_all +decide [min']
      exact False.elim <|
          hDisj a ha₁ ha₄ <|
            h.mp (min'_mem _ <| by assumption) |> fun x ↦ by
              have := P.FP.disjoint
              simp_all +decide
              exact Finset.disjoint_left.mp (this ha₁ hBparts ha₄) h x
  generalize_proofs at *
  constructor
  · have hfinished :
      (st.finished ++ [insert (j + 1) top]).toFinset = st.finished.toFinset ∪ {B} := by
      have hfinished : insert (j + 1) top = B := by
        ext x
        simp [htop]
        by_cases hx : x = j + 1 <;> simp_all +decide [block_max]
        intro hx_B
        split_ifs at hBmax
        simp_all +decide [max']
        exact Nat.le_of_lt_succ
            (lt_of_le_of_ne (Nat.le_of_lt_succ (by linarith [le_sup' (fun x ↦ x) hx_B, hBmax])) hx)
      generalize_proofs at *
      simp +decide [hfinished]
    generalize_proofs at *
    convert hfinished using 1
    rw [hm.1, filter_block_max_split P j B hBparts hBmax]
  · rw [filter_partial_remove_closer P j B hBparts hBmax hBmin_le hnop]
    grind

/-- Case 4: j+1 is neither opener nor closer (interior element).
-/
lemma scanMatchesP_ind_case4 (P : NC n k) (j : ℕ) (hj : j < n) (st : ScanState)
    (hm : ScanMatchesP P j st) (hnc : ScanNC st j) (hnop : j + 1 ∉ P.blockMinima.toFinset)
    (hncl : j + 1 ∉ P.blockMaxima.toFinset) (top : Finset ℕ) (rest : List (Finset ℕ))
    (hstack : st.stack = top :: rest) :
    ScanMatchesP P (j + 1) { st with stack := (insert (j + 1) top) :: rest } := by
  constructor
  · convert hm.1 using 1
    exact filter_block_max_no_change P j hncl
  · have h_top :
      ∃ B ∈ P.parts,
        j + 1 ∈ B ∧ blockMin B ≤ j ∧ j < block_max B ∧ ∀ C ∈ P.parts, C ≠ B → j + 1 ∉ C := by
      have h_exists_B : ∃ B ∈ P.parts, j + 1 ∈ B := by
        have := P.FP.sup_parts
        replace this := Finset.ext_iff.mp this (j + 1)
        aesop
      obtain ⟨B, hBparts, hBmem⟩ := h_exists_B
      have hBmin : blockMin B ≤ j := by
        have hBmin : blockMin B ≠ j + 1 := by
          exact fun h ↦
            hnop <| by
              rw [mem_blockMinima_toFinset_iff]
              exact ⟨B, hBparts, h⟩
        have hBmin : blockMin B ≤ j + 1 := by
          unfold blockMin
          split_ifs <;> [exact min'_le _ _ hBmem;
            exact absurd (nonempty_of_ne_empty (by aesop_cat : B ≠ ∅)) (by aesop_cat)]
        exact Nat.le_of_lt_succ (lt_of_le_of_ne hBmin ‹_›)
      have hBmax : j < block_max B := by
        have hBmax : ∀ x ∈ B, x ≤ block_max B := by
          unfold block_max
          split_ifs <;> simp_all +decide [max']
          exact fun x hx ↦ ⟨x, hx, le_rfl⟩
        exact hBmax _ hBmem
      have hDisj : ∀ C ∈ P.parts, C ≠ B → j + 1 ∉ C := by
        intros C hCparts hCneB hCmem
        have h_disjoint : Disjoint B C := by exact P.FP.disjoint hBparts hCparts (Ne.symm hCneB)
        exact Finset.disjoint_left.mp h_disjoint hBmem hCmem
      use B, hBparts, hBmem, hBmin, hBmax, hDisj
    obtain ⟨B, hBparts, hBmem, hBmin, hBmax, hDisj⟩ := h_top
    have h_top_eq : top = B.filter (· ≤ j) := by
      have h_top_eq : ∃ rest, st.stack = B.filter (· ≤ j) :: rest := by
        apply scanMatchesP_stack_top P j st hm hnc B hBparts hBmin hBmax
        intros C hCparts hCB hCmin hCmax
        apply innermost_partial_block P j B C hBparts hCparts hCB.symm hBmem hCmin hCmax
        exact fun h ↦
          hncl <| by
            rw [mem_blockMaxima_toFinset_iff]
            exact ⟨C, hCparts, h⟩
      grind
    have h_image :
      (P.parts.filter (fun D ↦ blockMin D ≤ j + 1 ∧ j + 1 < block_max D)).image
          (fun D ↦ D.filter (· ≤ j + 1)) =
        ((P.parts.filter (fun D ↦ blockMin D ≤ j ∧ j < block_max D)).image
              (fun D ↦ D.filter (· ≤ j))) \
            {B.filter (· ≤ j)} ∪
          {B.filter (· ≤ j + 1)} := by
      convert image_filter_update P j B hBparts hBmem hBmin hBmax hDisj using 1
      rw [filter_partial_no_change P j hnop hncl]
    have h_rest : rest.toFinset = st.stack.toFinset \ {top} := by
      rw [hstack]
      apply rest_toFinset_eq_sdiff
      · grind +locals
      · intro x hx
        have := hnc.2.2.1
        simp_all +decide [List.pairwise_cons]
        have := hm.2
        simp_all +decide [Finset.ext_iff]
        obtain ⟨a, ha⟩ := this x |>.1 (Or.inr hx)
        have := ha.1.2.1
        have := ha.1.2.2
        have := ha.2
        simp_all +decide [blockMin, block_max]
        split_ifs at ha <;> simp_all +decide [Finset.Nonempty]
        exact ⟨_, this _ |>.1 ⟨min'_mem _ _, ha.2.1⟩⟩
    have h_insert : insert (j + 1) top = B.filter (· ≤ j + 1) := by grind
    have h_image_eq :
      (P.parts.filter (fun D ↦ blockMin D ≤ j ∧ j < block_max D)).image (fun D ↦ D.filter (· ≤ j)) =
        st.stack.toFinset :=
      by exact hm.2.symm ▸ by aesop
    ext
    simp [h_image, h_rest, h_insert, h_image_eq]
    grind

/-- j+1 is on the stack when it's neither opener nor closer.
-/
lemma scanMatchesP_stack_nonempty (P : NC n k) (j : ℕ) (hj : j < n) (st : ScanState)
    (hm : ScanMatchesP P j st) (hnop : j + 1 ∉ P.blockMinima.toFinset) : st.stack ≠ [] := by
  -- By definition of `ScanMatchesP`, there exists a block B in P.parts such that j+1 is in B.
  obtain ⟨B, hB⟩ : ∃ B ∈ P.parts, j + 1 ∈ B := by
    have := P.FP.sup_parts
    replace this := Finset.ext_iff.mp this (j + 1)
    aesop
  have hBmin : blockMin B ≤ j := by
    contrapose! hnop
    simp_all +decide [blockMin]
    convert mem_blockMinima_toFinset_iff P (j + 1) |>.2 ⟨B, hB.1, _⟩
    · ext
      simp [mem_toFinset]
    · split_ifs at hnop <;> simp_all +decide [blockMin]
      exact le_antisymm (min'_le _ _ hB.2) (Nat.succ_le_of_lt (hnop _ (min'_mem _ ‹_›)))
  have hBmax : j < block_max B := by
    unfold block_max
    split_ifs <;> simp_all +decide [max']
    exact ⟨_, hB.2, Nat.lt_succ_self _⟩
  have := hm.2
  replace this := Finset.ext_iff.mp this (B.filter (· ≤ j))
  aesop

/-- j+1 is on the stack when it's a closer but not opener.
-/
lemma scanMatchesP_stack_nonempty_closer (P : NC n k) (j : ℕ) (st : ScanState)
    (hm : ScanMatchesP P j st) (hnop : j + 1 ∉ P.blockMinima.toFinset)
    (hcl : j + 1 ∈ P.blockMaxima.toFinset) : st.stack ≠ [] := by
  -- Since y is in the image of the partial blocks, the stack must contain at least y, hence it's non-empty.
  have h_stack_nonempty : st.stack.toFinset.Nonempty := by
    rw [hm.2]
    obtain ⟨B, hB⟩ := mem_blockMaxima_toFinset_iff P (j + 1) |>.1 hcl
    have hB_min : blockMin B < j + 1 := by
      have hBmin_ne_j1 : blockMin B ≠ j + 1 := by
        exact fun h ↦
          hnop <| by
            rw [mem_blockMinima_toFinset_iff]
            exact ⟨B, hB.1, h⟩
      exact lt_of_le_of_ne (by linarith [blockMin_le_block_max_of_mem_parts P B hB.1]) hBmin_ne_j1
    exact ⟨_, mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB.1, by linarith, by linarith⟩)⟩
  aesop

/-- The step case: if ScanMatchesP holds at j and ScanNC holds, then
    ScanMatchesP holds at j+1 after one scanStep.
-/
lemma scanMatchesP_ind (P : NC n k) (j : ℕ) (hj : j < n) (st : ScanState) (hm : ScanMatchesP P j st)
    (hnc : ScanNC st j) :
    ScanMatchesP P (j + 1) (scanStep P.blockMinima.toFinset P.blockMaxima.toFinset (j + 1) st) := by
  unfold scanStep
  split_ifs
  · apply scanMatchesP_ind_case1 P j st hm (by tauto) (by tauto)
  · convert scanMatchesP_ind_case2 P j st hm hnc ‹_› _ using 1
    grind
  · cases h : st.stack <;> simp_all +decide
    · exact absurd (scanMatchesP_stack_nonempty_closer P j st hm (by aesop) (by aesop)) (by aesop)
    · apply scanMatchesP_ind_case3
      all_goals aesop
  · -- Since the stack is nonempty, we can split into cases based on whether it is empty or not.
    cases' st_stack : st.stack with top rest
    · have := scanMatchesP_stack_nonempty P j hj st hm
      aesop
    · apply scanMatchesP_ind_case4 P j hj st hm hnc ‹_› ‹_› top rest st_stack

/-- The scan invariant holds at every step.
-/
lemma scanMatchesP_step (P : NC n k) (j : ℕ) (hj : j ≤ n) :
    ScanMatchesP P j
      ((List.range j).foldl
        (fun st idx ↦ scanStep P.blockMinima.toFinset P.blockMaxima.toFinset (idx + 1) st)
        ⟨[], []⟩) := by
  revert j
  intro l hl
  induction' l with l ih <;> simp_all +decide [List.range_succ]
  · exact scanMatchesP_base P
  · apply scanMatchesP_ind P l hl
        (foldl (fun st idx ↦ scanStep P.blockMinima.toFinset P.blockMaxima.toFinset (idx + 1) st)
          ⟨[], []⟩ (List.range l))
        (ih (Nat.le_of_lt hl)) (scanNC_foldl P.blockMinima.toFinset P.blockMaxima.toFinset l)

/-- The scan reconstruction from block minima and block maxima recovers the partition:
    rebuildScan produces the same set of blocks as P.
-/
lemma rebuildScan_from_minima_maxima (P : NC n k) :
    (rebuildScan n P.blockMinima.toFinset P.blockMaxima.toFinset).toFinset = P.parts := by
  have h_scan_match :
    ScanMatchesP P n
      ((List.range n).foldl
        (fun st idx ↦ scanStep P.blockMinima.toFinset P.blockMaxima.toFinset (idx + 1) st)
        ⟨[], []⟩) :=
    by apply scanMatchesP_step P n (Nat.le_refl n)
  obtain ⟨h_finished, h_stack⟩ := h_scan_match
  convert h_finished using 1
  ext B
  simp [block_max]
  intro hB
  have hB_subset : B ⊆ Icc 1 n := by
    have := P.FP.sup_parts
    exact this ▸ Finset.subset_iff.mpr fun x hx ↦ Finset.mem_sup.mpr ⟨B, hB, hx⟩
  split_ifs <;> [exact max'_mem _ _ |> fun x ↦ hB_subset x |> Finset.mem_Icc.mp |> And.right;
    exact Nat.zero_le _]

/-! ## Inverse identities -/

/-- G(F(P)) = P for all P : NC n k.
-/
theorem maximaPacketsMinimumGaps_inverse_forward (P : NC n k) :
    maximaPacketsMinimumGapsInverseMap (maximaPacketsMinimumGapsForwardMap P) = P := by
  apply NC.ext
  convert rebuildScan_from_minima_maxima P using 1
  unfold NC.maximaPacketsMinimumGapsInverseMap NC.inverseBlocks
  simp +decide [forwardMap_blockMaxima, forwardMap_blockSizes, derivedMinima_minimumGaps]

/-- F(G(P)) = P for all P : NC n k.
-/
theorem maximaPacketsMinimumGaps_forward_inverse (P : NC n k) :
    maximaPacketsMinimumGapsForwardMap (maximaPacketsMinimumGapsInverseMap P) = P := by
  revert P
  have hGF :
    ∀ (P : NC n k),
      (maximaPacketsMinimumGapsInverseMap (maximaPacketsMinimumGapsForwardMap P)) = P :=
    by exact fun P ↦ maximaPacketsMinimumGaps_inverse_forward P
  intro P
  have hGF : Function.Bijective (maximaPacketsMinimumGapsForwardMap : NC n k → NC n k) := by
    have hGF : Function.Injective (maximaPacketsMinimumGapsForwardMap : NC n k → NC n k) := by
      exact fun P Q h ↦ by
        have := hGF P
        have := hGF Q
        aesop
    exact ⟨hGF, Finite.injective_iff_surjective.mp hGF⟩
  have := hGF.2 P
  grind

/-! ## Equivalence -/

/-- The maxima-packets / minimum-gaps bijection on NC(n,k). -/
def maximaPacketsMinimumGapsEquiv : NC n k ≃ NC n k where
  toFun := maximaPacketsMinimumGapsForwardMap
  invFun := maximaPacketsMinimumGapsInverseMap
  left_inv := maximaPacketsMinimumGaps_inverse_forward
  right_inv := maximaPacketsMinimumGaps_forward_inverse

end NC
end
