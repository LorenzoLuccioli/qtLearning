import Formalization.NC3.SkipSkew

/-!
# `skip`/`skewFlip` on `NC3`

Target file for the Narayana pairing of `skip` with the flipped-skew statistic.
-/

namespace NC3

variable {n : ℕ}

/-- The `skip` statistic is invariant under the flip bijection. -/
lemma flip_skip (P : NC3 n) : skip (flip P) = skip P := by
  cases P <;> simp [skip, flip]
  · omega
  · omega
  · omega

/-- The `skip` and `skewFlip` statistics are equidistributed with
`skip` and `skew` on `NC3 n`. -/
lemma skip_skewFlip_eq_skip_skew (n : ℕ) :
    ∀ q t : ℕ, qtPoly (skip (n := n)) skewFlip q t = qtPoly (skip (n := n)) skew q t := by
  intro q t
  unfold qtPoly
  refine Finset.sum_bij (fun p _ ↦ flipEquiv p) ?_ ?_ ?_ ?_
  · exact fun _ _ ↦ Finset.mem_univ _
  · exact fun p₁ _ p₂ _ h ↦ flipEquiv.injective h
  · exact fun b _ ↦ ⟨flipEquiv.symm b, Finset.mem_univ _, by simp⟩
  · intro p _
    show _ = q ^ (flip p).skip * t ^ (flip p).skew
    rw [flip_skip, flip_skew]

/-- The `skip` and `skewFlip` statistics are equidistributed with the
`area` and `bounce` statistics on `NC3 n`. -/
lemma skip_skewFlip_equallyDistributed (n : ℕ) :
    EquallyDistributed₂ (area (n := n)) bounce (skip (n := n)) skewFlip := by
  rw [equallyDistributed₂_iff_qtPoly_eq]
  have h1 := skip_skewFlip_eq_skip_skew n
  have h2 :=
    (equallyDistributed₂_iff_qtPoly_eq (area (n := n)) bounce (skip (n := n)) skew).mp
      (skip_skew_equallyDistributed n)
  intro q t
  rw [h1, ← h2]

open Narayana

/-- The `skip` and `skewFlip` statistics are a Narayana pair. -/
theorem skip_skewFlip_pair (n : ℕ) : pair 3 n (skip (n := n + 2)) skewFlip :=
  pair_of_equallyDistributed₂ _ _ _ _ (area_bounce_pair _) (skip_skewFlip_equallyDistributed _)

end NC3
