import Formalization.NC3.SkipLeap

/-!
# `skip`/`skew` on `NC3`

Builds a bijection that preserves `skip` and swaps `skew` with `leap`, then combines it
with the `skip/leap` equidistribution to conclude the `skip/skew` result.
-/

namespace NC3

variable {n : ℕ}

/-- A bijection on `NC3 n` that swaps `skew` and `leap` on non-nested pairs while
preserving `skip`. It is the identity on triples and nested pairs.
On non-nested pairs `(a, b, c, d)`, it maps to `(c-b, c-a, c, d)`. -/
def skew_leap_bij : NC3 n → NC3 n
  | triple a b c .. => triple a b c
  | nonnested_pair a b c d .. => nonnested_pair (c - b) (c - a) c d
  | nested_pair a b c d .. => nested_pair a b c d

/-- The **swapping bijection** for the `skew` and `leap` statistics. -/
def skew_leap_equiv : NC3 n ≃ NC3 n where
  toFun := skew_leap_bij
  invFun := skew_leap_bij
  left_inv p := by
    cases p <;> simp [skew_leap_bij]
    omega
  right_inv p := by
    cases p <;> simp [skew_leap_bij]
    omega

/-- The bijection `skew_leap_equiv` preserves `skip` and maps `skew` to `leap`. -/
lemma skew_leap_swap (p : NC3 n) :
    (skew_leap_equiv p).skip = p.skip ∧
      (skew_leap_equiv p).leap = p.skew ∧ (skew_leap_equiv p).skew = p.leap := by
  cases p <;> simp [skew_leap_equiv, skew_leap_bij, skip, leap, skew]
  omega

/-- The **swapping bijection** for the `skip` and `skew` statistics. -/
def skip_skew_equiv : NC3 n ≃ NC3 n :=
  (skew_leap_equiv.trans skip_leap_equiv).trans skew_leap_equiv

/-- The bijection `skip_skew_equiv` swaps `skip` and `skew`. -/
lemma skip_skew_swap (p : NC3 n) :
    (skip_skew_equiv p).skip = p.skew ∧ (skip_skew_equiv p).skew = p.skip := by
  simp [skip_skew_equiv, skew_leap_swap, skip_leap_swap]

/-- The `skip` and `skew` statistics are equidistributed with the `area` and
`bounce` statistics on `NC3 n`. -/
lemma skip_skew_equallyDistributed (n : ℕ) :
    EquallyDistributed₂ (area (n := n)) (bounce) (skip (n := n)) (skew) := by
  have h_qtPoly_eq :
    ∀ (q t : ℕ), qtPoly (skip (n := n)) skew q t = qtPoly (skip (n := n)) leap q t := by
    intro q t
    convert
      congr_arg (fun x : ℕ ↦ x) (Finset.sum_bij (fun p _ ↦ skew_leap_equiv p) ?_ ?_ ?_ ?_) using 1
    · exact fun _ _ ↦ Finset.mem_univ _
    · exact fun p₁ _ p₂ _ h ↦ skew_leap_equiv.injective h
    · exact fun b _ ↦ ⟨skew_leap_equiv.symm b, Finset.mem_univ _, by simp⟩
    · exact fun p _ ↦ by rw [skew_leap_swap p |>.1, skew_leap_swap p |>.2.1]
  rw [equallyDistributed₂_iff_qtPoly_eq]
  have := skip_leap_equallyDistributed n
  rw [equallyDistributed₂_iff_qtPoly_eq] at this
  aesop

open Narayana

/-- The `skip` and `skew` statistics are a Narayana pair. -/
theorem skip_skew_pair (n : ℕ) : pair 3 n (skip (n := n + 2)) skew :=
  pair_of_equallyDistributed₂ _ _ _ _ (area_bounce_pair _) (skip_skew_equallyDistributed _)

end NC3
