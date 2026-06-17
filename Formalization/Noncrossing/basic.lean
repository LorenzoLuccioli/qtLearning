import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic.Linarith

/-!
# Noncrossing Partitions — Core Theory

Definition of `noncrossingRange n k` as the set of noncrossing partitions of
`{1, ..., n}` with `n - k + 1` blocks.

## Main definitions

* `IsNoncrossing` — predicate for a partition being noncrossing
* `NC` — the type of noncrossing partitions of `{1,…,n}` with `n - k + 1` blocks
* `narayana` — the Narayana number
* `noncrossingPartitions`, `NC_all`, `NC_finset`, `NC_equiv` — finset-level API
* `NC.blockMinimaFinset`, `NC.blockMaximaFinset` — finsets of block extrema
* `NC.orderedBlockMinima`, `NC.orderedBlockMaxima` — sorted lists of block extrema

## Design note: additive block-count

The block-count field uses the additive equation `parts.card + k = n + 1`
rather than the subtraction `parts.card = n - k + 1`. This avoids
truncated-subtraction issues when `k > n`: with the old form,
`n - k + 1` would collapse to `1`, allowing invalid cases to masquerade as
the one-block partition. The additive equation prevents this.

In particular, `NC 0 1` is allowed: it is the empty partition of the empty
set, with `0 + 1 = 0 + 1`.
-/

variable {α : Type*} [LinearOrder α] {n k : ℕ}

/-- The Narayana number `N(n, k)` is given by `(C(n, k) * C(n, k-1)) / n`. -/
def narayana (n k : ℕ) : ℕ :=
  (n.choose k * n.choose (k - 1)) / n

/-- A partition is noncrossing if there are no four elements `a < b < c < d` such that `a`, `c`
are in one block and `b`, `d` are in another distinct block. -/
def IsNoncrossing {s : Finset α} (P : Finpartition s) : Prop :=
  ∀ B₁ ∈ P.parts,
    ∀ B₂ ∈ P.parts, B₁ ≠ B₂ → ∀ a ∈ B₁, ∀ c ∈ B₁, ∀ b ∈ B₂, ∀ d ∈ B₂, a < b → b < c → c < d → False
deriving Decidable

/-- **Noncrossing partitions** of `{1, ..., n}` with `n - k + 1` blocks.

When `n < k`, this definition collapses to the empty type, since it is impossible to satisfy
`blocks_card`. -/
@[ext]
structure NC (n k : ℕ) extends FP : Finpartition (Finset.Icc 1 n) where
  isNoncrossing : IsNoncrossing FP := by decide
  blocks_card : parts.card + k = n + 1 := by decide
  deriving DecidableEq

section Finset

/-- The set of all noncrossing partitions of a finite set `s`. -/
def noncrossingPartitions (s : Finset α) : Finset (Finpartition s) :=
  Finset.univ.filter IsNoncrossing

/-- Abbreviation for all noncrossing partitions of `{1, ..., n}`. -/
abbrev NC_all (n : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) :=
  noncrossingPartitions (Finset.Icc 1 n)

/-- The finset of noncrossing partitions of `{1, ..., n}` with block count
satisfying `parts.card + k = n + 1`. -/
def NC_finset (n k : ℕ) : Finset (Finpartition (Finset.Icc 1 n)) :=
  (NC_all n).filter fun P ↦ P.parts.card + k = n + 1

lemma mem_NC_finset (p : Finpartition (Finset.Icc 1 n)) :
    p ∈ NC_finset n k ↔ IsNoncrossing p ∧ p.parts.card + k = n + 1 := by
  simp [NC_finset, noncrossingPartitions]

/-- An equivalence between the type `NC n k` and the finset `NC_finset n k`. -/
def NC_equiv : NC n k ≃ NC_finset n k where
  toFun P :=
    ⟨P.FP, by
      erw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ P.FP, P.isNoncrossing⟩, P.blocks_card⟩⟩
  invFun P := by
    have hP := P.2
    erw [Finset.mem_filter, Finset.mem_filter] at hP
    exact ⟨P, hP.1.2, hP.2⟩
  left_inv _ := by
    ext
    simp
  right_inv _ := by
    ext
    simp

end Finset

instance : Fintype (NC n k) := by
  refine ⟨Finset.image NC_equiv.invFun .univ, fun P ↦ ?_⟩
  simp only [Finset.univ_eq_attach, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨NC_equiv.toFun P, Finset.coe_mem _, (Equiv.symm_apply_eq NC_equiv).mpr rfl⟩

instance : Finite (NC n k) :=
  Finite.of_fintype _

section SortBlocks

/-!
We define `block_max` and `block_key` to map each block to a pair
(max element, sorted list of elements).
We define `blockRel` as the order induced by `block_key`.
We prove `blockRel` is a decidable linear order.
We define `sorted_blocks` using `Finset.sort` with `blockRel`.
-/

def block_max (s : Finset ℕ) : ℕ :=
  if h : s.Nonempty then s.max' h else 0

def block_key (A : Finset ℕ) : Lex (ℕ × List ℕ) :=
  toLex (block_max A, A.sort (· ≤ ·))

def blockRel (A B : Finset ℕ) : Prop :=
  block_key A ≤ block_key B
deriving Decidable

instance : IsTrans (Finset ℕ) blockRel :=
  ⟨fun _ _ _ hab hbc ↦ hab.trans hbc⟩

instance : Std.Total blockRel :=
  ⟨fun _ _ ↦ le_total _ _⟩

instance : Std.Antisymm blockRel := by
  refine ⟨fun A B hA hB ↦ ?_⟩
  have h_eq_keys : block_key A = block_key B := le_antisymm hA hB
  simp only [block_key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h_eq_keys
  simpa using congr_arg List.toFinset h_eq_keys.2

/-- Sort the blocks of a NC partition by their maximum element. -/
def NC.sorted_blocks (P : NC n k) : List (Finset ℕ) :=
  P.parts.sort blockRel

/-- Additive form: the number of sorted blocks plus `k` equals `n + 1`. -/
lemma NC.sorted_blocks_length_add (P : NC n k) : P.sorted_blocks.length + k = n + 1 := by
  simp [NC.sorted_blocks, P.blocks_card]

/-- The old subtraction form, valid when `k ≤ n`. -/
lemma NC.blocks_card_sub (P : NC n k) (hkn : k ≤ n) : P.parts.card = n - k + 1 := by
  have := P.blocks_card
  omega

/-- The sorted blocks length in subtraction form. -/
lemma NC.sorted_blocks_length (P : NC n k) : P.sorted_blocks.length = n + 1 - k := by
  have := P.sorted_blocks_length_add
  omega

/-- The sorted blocks length equals `n - k + 1` when `k ≤ n`. -/
lemma NC.sorted_blocks_length_sub (P : NC n k) (hkn : k ≤ n) : P.sorted_blocks.length = n - k + 1 := by
  have := P.sorted_blocks_length_add
  omega

/-- `parts.card` as derived from the additive block-count. -/
lemma NC.parts_card_eq (P : NC n k) : P.parts.card = n + 1 - k := by
  have := P.blocks_card
  omega

/-- `parts.card` in subtraction form, valid when `k ≤ n`. -/
lemma NC.parts_card_eq_sub (P : NC n k) (hkn : k ≤ n) : P.parts.card = n - k + 1 := by
  have := P.blocks_card
  omega

/-- For any `NC n k` with `n ≥ 1`, we have `k ≤ n`. -/
lemma NC.k_le_n_of_pos (P : NC n k) [NeZero n] : k ≤ n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have : 0 < P.parts.card := by
    rw [Finset.card_pos]
    exact ⟨_, P.FP.exists_mem (Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩) |>.choose_spec.1⟩
  have := P.blocks_card
  omega

/-- For any `NC n k`, `P.parts.card ≥ 1` iff `n ≥ 1`. -/
lemma NC.parts_pos_iff (P : NC n k) : 0 < P.parts.card ↔ 0 < n := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hle : n = 0 := by omega
    subst hle
    have : P.parts = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        have hsub := P.le hx
        have hne := P.nonempty_of_mem_parts hx
        obtain ⟨a, ha⟩ := hne
        have := hsub ha
        simp at this
    simp_all
  · intro hn
    rw [Finset.card_pos]
    exact ⟨_, (P.FP.exists_mem (Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩)).choose_spec.1⟩

/-- The blocks in `P.sorted_blocks` are a permutation of `P.parts.toList`. -/
lemma NC.sorted_blocks_toList_Perm (P : NC n k) : P.sorted_blocks.Perm P.parts.toList :=
  Finset.sort_perm_toList P.parts blockRel

end SortBlocks

/-! ### Block minima and maxima -/

namespace NC

variable {n k : ℕ}

/-- The finset of block minima of a noncrossing partition. -/
def blockMinimaFinset (P : NC n k) : Finset ℕ :=
  P.parts.attach.image (fun ⟨B, hB⟩ ↦ B.min' (P.nonempty_of_mem_parts hB))

/-- The finset of block maxima of a noncrossing partition. -/
def blockMaximaFinset (P : NC n k) : Finset ℕ :=
  P.parts.attach.image (fun ⟨B, hB⟩ ↦ B.max' (P.nonempty_of_mem_parts hB))

/-- Block minima in increasing order: `m₁ < m₂ < ⋯ < m_h`. -/
def orderedBlockMinima (P : NC n k) : List ℕ :=
  P.blockMinimaFinset.sort (· ≤ ·)

/-- Block maxima in increasing order: `c₁ < c₂ < ⋯ < c_h`. -/
def orderedBlockMaxima (P : NC n k) : List ℕ :=
  P.blockMaximaFinset.sort (· ≤ ·)

/-! #### Block minima/maxima membership -/

theorem mem_blockMinimaFinset (P : NC n k) (m : ℕ) :
    m ∈ P.blockMinimaFinset ↔ ∃ B, ∃ hB : B ∈ P.parts, B.min' (P.nonempty_of_mem_parts hB) = m := by
  simp [blockMinimaFinset, Finset.mem_image, Finset.mem_attach]

theorem mem_blockMaximaFinset (P : NC n k) (m : ℕ) :
    m ∈ P.blockMaximaFinset ↔ ∃ B, ∃ hB : B ∈ P.parts, B.max' (P.nonempty_of_mem_parts hB) = m := by
  simp [blockMaximaFinset, Finset.mem_image, Finset.mem_attach]

/-! #### Block minima/maxima are in `[1, n]` -/

theorem blockMinimaFinset_subset_Icc (P : NC n k) : P.blockMinimaFinset ⊆ Finset.Icc 1 n := by
  intro m hm
  rw [mem_blockMinimaFinset] at hm
  obtain ⟨B, hB, rfl⟩ := hm
  exact P.le hB (Finset.min'_mem B _)

theorem blockMaximaFinset_subset_Icc (P : NC n k) : P.blockMaximaFinset ⊆ Finset.Icc 1 n := by
  intro m hm
  rw [mem_blockMaximaFinset] at hm
  obtain ⟨B, hB, rfl⟩ := hm
  exact P.le hB (Finset.max'_mem B _)

/-! #### Block minima/maxima have the right cardinality (additive form) -/

/-- Block minima are pairwise distinct (since blocks are pairwise disjoint). -/
theorem blockMinimaFinset_card (P : NC n k) : P.blockMinimaFinset.card + k = n + 1 := by
  have h : P.blockMinimaFinset.card = P.parts.card := by
    unfold NC.blockMinimaFinset
    rw [Finset.card_image_of_injOn, Finset.card_attach]
    intro x hx y hy
    have := P.FP.disjoint x.2 y.2
    simp_all +decide [Finset.disjoint_left]
    exact fun h ↦ not_not.1 fun hxy ↦ this hxy (Finset.min'_mem _ _) (h.symm ▸ Finset.min'_mem _ _)
  linarith [P.blocks_card]

/-- Block maxima are pairwise distinct (since blocks are pairwise disjoint). -/
theorem blockMaximaFinset_card (P : NC n k) : P.blockMaximaFinset.card + k = n + 1 := by
  convert P.blocks_card using 1
  unfold NC.blockMaximaFinset
  rw [Finset.card_image_of_injOn, Finset.card_attach]
  intro ⟨B, hB⟩ _ ⟨C, hC⟩ _ h
  have := P.FP.disjoint hB hC
  simp_all +decide [Finset.disjoint_left]
  exact not_not.1 fun hBC ↦ this hBC (Finset.max'_mem _ _) (h.symm ▸ Finset.max'_mem _ _)

/-! #### Lengths of ordered lists -/

theorem orderedBlockMinima_length (P : NC n k) :
    P.orderedBlockMinima.length = P.blockMinimaFinset.card := by simp [orderedBlockMinima]

theorem orderedBlockMaxima_length (P : NC n k) :
    P.orderedBlockMaxima.length = P.blockMaximaFinset.card := by simp [orderedBlockMaxima]

end NC
