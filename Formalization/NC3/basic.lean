import Mathlib.Data.Nat.Lattice

/-!
# Formalization of noncrossing partitions for k=3.

We define `NC3 n` as the type of noncrossing partitions of `{1, ..., n}` with `n-2` blocks.
These partitions are classified into three constructors:
1. `triple a b c`: One block `{a, b, c}` and `n-3` singleton blocks.
2. `nonnested_pair a b c d`: Two nonnested blocks `{a, b}` and `{c, d}` and `n-4` singleton blocks.
3. `nested_pair a b c d`: Two nested blocks `{a, b}` and `{c, d}` and `n-4` singleton blocks.

We also define the statistics `skip`, `mag`, `leap`, `skew`, `area`, and `bounce`
on these partitions.
-/

open Finset

/-- Noncrossing partitions of `{1, ..., n}` with `n-2` blocks (corresponding to `k=3`).
These partitions are formed by either one block of size 3 (and singletons) or two
(nested or nonnested) blocks of size 2 (and singletons). -/
inductive NC3 (n : ℕ) where
  |
  triple (a b c : ℕ) (h : 1 ≤ a := by omega) (h1 : a < b := by omega) (h2 : b < c := by omega)
    (hn : c ≤ n := by omega) : NC3 n
  |
  nonnested_pair (a b c d : ℕ) (h : 1 ≤ a := by omega) (h1 : a < b := by omega)
    (h2 : c < d := by omega) (h3 : a < c := by omega) (h4 : b < c := by omega)
    (hn : d ≤ n := by omega) : NC3 n
  |
  nested_pair (a b c d : ℕ) (h : 1 ≤ a := by omega) (h1 : a < b := by omega)
    (h2 : c < d := by omega) (h3 : a < c := by omega) (h4 : d < b := by omega)
    (hn : b ≤ n := by omega) : NC3 n
  deriving DecidableEq, Repr

namespace NC3

variable {n : ℕ}

instance : Finite (NC3 n) := by
  have h_finite :
    {p : ℕ × ℕ × ℕ × ℕ | p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧ p.2.2.2 ≤ n}.Finite :=
    Set.finite_iff_bddAbove.mpr
      ⟨⟨n, n, n, n⟩, fun ⟨a, b, c, d⟩ ⟨hab, hbc, hcd, hdn⟩ ↦ by refine ⟨?_, ?_, ?_, ?_⟩ <;> grind⟩
  by_contra! h
  have h_inj :
    Function.Injective
      (fun p : NC3 n ↦
        match p with
        | triple a b c .. => (a, b, c, c)
        | nonnested_pair a b c d .. => (a, b, c, d)
        | nested_pair a b c d .. => (a, b, c, d)) := by
    intro p q h_eq
    grind
  have h_finite_domain :
    Set.Finite
      (Set.range
        (fun p : NC3 n ↦
          match p with
          | triple a b c .. => (a, b, c, c)
          | nonnested_pair a b c d .. => (a, b, c, d)
          | nested_pair a b c d .. => (a, b, c, d))) := by
    refine (h_finite.union (Set.finite_Iic (n, n, n, n))).subset ?_
    rintro _ ⟨p, rfl⟩
    rcases p with (_ | _ | _) <;> simp <;> grind
  refine h.not_finite (Set.finite_univ_iff.mp ?_)
  exact (h_finite_domain.preimage h_inj.injOn).subset fun x _ ↦ Set.mem_range_self x

noncomputable instance : Fintype (NC3 n) :=
  Fintype.ofFinite _

def is_triple : NC3 n → Prop
  | triple .. => True
  | _ => False

def is_nonnested : NC3 n → Prop
  | nonnested_pair .. => True
  | _ => False

def is_nested : NC3 n → Prop
  | nested_pair .. => True
  | _ => False

instance : DecidablePred (is_triple (n := n)) := by
  rintro (_ | _ | _) <;> simp only [is_triple] <;> infer_instance

instance : DecidablePred (is_nonnested (n := n)) := by
  rintro (_ | _ | _) <;> simp only [is_nonnested] <;> infer_instance

instance : DecidablePred (is_nested (n := n)) := by
  rintro (_ | _ | _) <;> simp only [is_nested] <;> infer_instance

lemma univ_eq_union (n : ℕ) :
    (univ : Finset (NC3 n)) =
      (univ.filter is_triple) ∪ (univ.filter is_nonnested) ∪ (univ.filter is_nested) := by
  ext P
  simp only [mem_univ, mem_union, mem_filter, true_and]
  cases P <;> simp [is_triple, is_nonnested, is_nested]

/-- The **flip** bijection reflecting across the interval `[1, n]`. -/
def flip : NC3 n → NC3 n
  | triple a b c .. => triple (n + 1 - c) (n + 1 - b) (n + 1 - a)
  | nonnested_pair a b c d .. => nonnested_pair (n + 1 - d) (n + 1 - c) (n + 1 - b) (n + 1 - a)
  | nested_pair a b c d .. => nested_pair (n + 1 - b) (n + 1 - a) (n + 1 - d) (n + 1 - c)

/-- The flip bijection as an equivalence. -/
def flipEquiv : NC3 n ≃ NC3 n where
  toFun := flip
  invFun := flip
  left_inv := by rintro (P | P | P) <;> simp [flip] <;> omega
  right_inv := by rintro (P | P | P) <;> simp [flip] <;> omega

section Statistics

/-- The **skip** statistic on noncrossing partitions.
`skip(π) = ∑_{β ∈ π} (max β - min β - |β| + 1)`. -/
def skip : NC3 n → ℕ
  | triple a _ d .. => d - a - 2
  | nonnested_pair a b c d .. => (b - a - 1) + (d - c - 1)
  | nested_pair a b c d .. => (b - a - 1) + (d - c - 1)

/-- The **mag** statistic on noncrossing partitions for k=3. -/
def mag : NC3 n → ℕ
  | triple a b .. => a + b - 2 - (b - a + 1) / 2
  | nonnested_pair a b c .. => a + c - 2 - (b - a + 1) / 2
  | nested_pair a _ c .. => a + c - 2 - (c - a + 1) / 2

/-- The **leap** statistic on noncrossing partitions for k=3. -/
def leap : NC3 n → ℕ
  | triple _ b .. => b - 2
  | nonnested_pair _ b c .. => 2 * c - b - 2
  | nested_pair _ _ c .. => c - 2

/-- The **skew** statistic on noncrossing partitions for k=3. -/
def skew : NC3 n → ℕ
  | triple _ b .. => b - 2
  | nonnested_pair a _ c .. => a + c - 2
  | nested_pair _ _ c .. => c - 2

/-- The **area** statistic on noncrossing partitions for k=3. -/
def area : NC3 n → ℕ
  | triple a b c .. => 2 * c - a - b - 3
  | nonnested_pair a b c d .. => b + d - a - c - 2
  | nested_pair a b c d .. => d + b - a - c - 3

/-- The **bounce** statistic on noncrossing partitions for k=3. -/
def bounce : NC3 n → ℕ
  | triple _ _ c .. => n - c
  | nonnested_pair _ b _ d .. => 2 * n - b - d
  | nested_pair _ _ _ d .. => n - d

/-- The **flipped bounce** statistic on noncrossing partitions for k=3. -/
def bounceFlip : NC3 n → ℕ
  | triple a .. => a - 1
  | nonnested_pair a _ c .. => a + c - 2
  | nested_pair _ _ c .. => c - 1

/-- The **flipped skew** statistic on noncrossing partitions for k=3. -/
def skewFlip : NC3 n → ℕ
  | triple _ b _ .. => n - b - 1
  | nonnested_pair _ b _ d .. => 2 * n - b - d
  | nested_pair _ _ _ d .. => n - d - 1

/-- The flipped bounce statistic equals the bounce statistic of the flipped partition. -/
theorem flip_bounce (P : NC3 n) : bounce (flip P) = bounceFlip P := by
  cases P <;> simp [bounce, bounceFlip, flip] <;> omega

/-- The flipped skew statistic equals the skew statistic of the flipped partition. -/
theorem flip_skew (P : NC3 n) : skew (flip P) = skewFlip P := by
  cases P <;> simp [skew, skewFlip, flip] <;> omega

end Statistics

end NC3
