import Formalization.NC3.AreaBounce

/-!
# `area`/`bounceFlip` on `NC3`

Defines a simple involution on `NC3 n` that preserves `area` and sends `bounce` to
`bounceFlip`, and uses it to show the two pairs are equidistributed.
-/

namespace NC3

variable {n : ℕ}

/-- Bijection swapping the outer gaps; preserves `area` and sends `bounce` to `bounceFlip`. -/
def bounce_bounceFlip_bij : NC3 n → NC3 n
  | triple a b c .. => triple (n + 1 - c) (n + b - a - c + 1) (n - a + 1)
  | nonnested_pair a b c d .. => nonnested_pair (n + 1 - d) (n + 1 - c) (n + 1 - b) (n + 1 - a)
  | nested_pair a b c d .. => nested_pair (n + 1 - b) (n + 1 - a) (n + 1 - d) (n + 1 - c)

/-- The bijection as an equivalence. It sends `(area, bounce) ↔ (area, bounceFlip)`. -/
def bounce_bounceFlip_equiv : NC3 n ≃ NC3 n :=
  { toFun := bounce_bounceFlip_bij
    invFun := bounce_bounceFlip_bij
    left_inv := by
      intro p
      cases p <;> simp [bounce_bounceFlip_bij] <;> omega
    right_inv := by
      intro p
      cases p <;> simp [bounce_bounceFlip_bij] <;> omega }

/-- `bounce_bounceFlip_equiv` preserves `area` and maps `bounce` to `bounceFlip`. -/
lemma bounce_bounceFlip_swap_stats (p : NC3 n) :
    (bounce_bounceFlip_equiv p).area = p.area ∧ (bounce_bounceFlip_equiv p).bounce = p.bounceFlip := by
  cases p <;> simp [bounce_bounceFlip_equiv, bounce_bounceFlip_bij, area, bounce, bounceFlip] <;>
    omega

/-- Symmetric version: `bounce_bounceFlip_equiv` preserves `area` and maps
`bounce` to `bounceFlip`. -/
lemma bounce_bounceFlip_swap_stats_symm (p : NC3 n) :
    p.area = (bounce_bounceFlip_equiv p).area ∧ p.bounce = (bounce_bounceFlip_equiv p).bounceFlip := by
  have h := bounce_bounceFlip_swap_stats (bounce_bounceFlip_equiv p)
  have h_invol : bounce_bounceFlip_equiv (bounce_bounceFlip_equiv p) = p := by
    simpa [bounce_bounceFlip_equiv] using (bounce_bounceFlip_equiv).left_inv p
  exact ⟨by simpa [h_invol] using h.1, by simpa [h_invol] using h.2⟩

/-- The `area` and `bounceFlip` statistics are equidistributed with the
`area` and `bounce` statistics on `NC3 n`. -/
lemma area_bounceFlip_equallyDistributed (n : ℕ) :
    EquallyDistributed₂ (area (n := n)) bounce (area (n := n)) bounceFlip := by
  have h_qtPoly_eq :
    ∀ (q t : ℕ), qtPoly (area (n := n)) bounce q t = qtPoly (area (n := n)) bounceFlip q t := by
    intro q t
    convert congr_arg (fun x : ℕ ↦ x)
        (Finset.sum_bij (fun p _ ↦ bounce_bounceFlip_equiv p) ?_ ?_ ?_ ?_) using 1
    · exact fun _ _ ↦ Finset.mem_univ _
    · exact fun p₁ _ p₂ _ h ↦ (bounce_bounceFlip_equiv).injective h
    · exact fun b _ ↦ ⟨bounce_bounceFlip_equiv.symm b, Finset.mem_univ _, by simp⟩
    · intro p _
      rcases bounce_bounceFlip_swap_stats_symm p with ⟨harea, hbounce⟩
      simp [harea, hbounce]
  exact (equallyDistributed₂_iff_qtPoly_eq area bounce area bounceFlip).mpr h_qtPoly_eq

open Narayana

/-- The `area` and `bounceFlip` statistics are a Narayana pair. -/
theorem area_bounceFlip_pair (n : ℕ) : pair 3 n (area (n := n + 2)) bounceFlip :=
  pair_of_equallyDistributed₂ _ _ _ _ (area_bounce_pair _) (area_bounceFlip_equallyDistributed _)

end NC3
