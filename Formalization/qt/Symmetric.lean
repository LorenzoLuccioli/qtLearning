import Formalization.NC3.SkipLeap

/-!
# Symmetry of the q,t-Narayana polynomial for `m = 3`

We prove the $q,t$-symmetry of the Narayana polynomial for `m = 3` (corresponding to the case
`k = 3` in noncrossing partitions) by using the exchanging bijection of the `skip` and `leap`
statistics on `NC3`.
-/

namespace NC3

/-- The qt-polynomial for the `skip` and `leap` statistics on `NC3` is symmetric in `q,t`. -/
lemma qtPoly_skip_leap_symm (n q t : ℕ) :
    qtPoly (skip (n := n + 2)) leap q t = qtPoly (skip (n := n + 2)) leap t q := by
  simp only [qtPoly]
  rw [← skip_leap_equiv.sum_comp (fun p ↦ t ^ skip p * q ^ leap p)]
  congr 1
  ext p
  rcases skip_leap_swap p with ⟨hskip, hleap⟩
  rw [hskip, hleap, mul_comm]

end NC3

namespace Narayana

/-- The Narayana q,t-polynomial is symmetric in `q,t` for `m = 3`. -/
theorem qtPoly_3_symm (n q t : ℕ) : qtPoly 3 n q t = qtPoly 3 n t q := by
  have hqt := (pair_iff_qtPoly_eq NC3.skip NC3.leap).mp (NC3.skip_leap_pair n)
  rw [← hqt, NC3.qtPoly_skip_leap_symm, ← hqt]

end Narayana
