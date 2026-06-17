import Formalization.Poly.basic
import Formalization.qt.Polynomial

/-!
# q,t-Narayana definitions for polyominoes

This module bundles the q,t-Narayana distribution and polynomial for polyomino area and bounce.
-/

open Polyomino

namespace Narayana

/-- `(stat1, stat2)` are a Narayana pair if they are equidistributed with `(area, bounce)`
on polyominoes. -/
def pair {α : Type*} [Fintype α] (m n : ℕ) (stat1 stat2 : α → ℕ) : Prop :=
  EquallyDistributed₂ (β := Polyomino m n) stat1 stat2 area bounce

/-- `qtPoly` is the q,t-polynomial for polyomino area and bounce. -/
noncomputable def qtPoly (m n : ℕ) : ℕ → ℕ → ℕ := _root_.qtPoly (α := Polyomino m n) area bounce

/-- Two statistics form a `pair` iff their q,t-polynomial matches the polyomino area/bounce one. -/
lemma pair_iff_qtPoly_eq {α : Type*} [Fintype α] {m n : ℕ} (stat1 stat2 : α → ℕ) :
    pair m n stat1 stat2 ↔ ∀ q t : ℕ, _root_.qtPoly stat1 stat2 q t = qtPoly m n q t :=
  equallyDistributed₂_iff_qtPoly_eq (α := α) (β := Polyomino m n) stat1 stat2 area bounce

/-- Narayana pairs are preserved by an equivalence that transports the statistics. -/
lemma pair_of_equiv {α β : Type*} [Fintype α] [Fintype β] {m n : ℕ}
    (stat1 stat2 : α → ℕ) (stat1' stat2' : β → ℕ) (e : α ≃ β)
    (h1 : ∀ x, stat1' (e x) = stat1 x) (h2 : ∀ x, stat2' (e x) = stat2 x) :
    pair m n stat1 stat2 → pair m n stat1' stat2' := by
  intro hpair
  rw [pair_iff_qtPoly_eq] at hpair ⊢
  intro q t
  have : _root_.qtPoly stat1' stat2' q t = _root_.qtPoly stat1 stat2 q t := by
    simp only [_root_.qtPoly, ← e.sum_comp (fun x => q ^ stat1' x * t ^ stat2' x)]
    congr 1; ext x; rw [h1, h2]
  rw [this, hpair]

/-- If `(stat1, stat2)` is a Narayana pair and is equidistributed with `(stat1', stat2')`,
then `(stat1', stat2')` is also a Narayana pair. -/
lemma pair_of_equallyDistributed₂ {α β : Type*} [Fintype α] [Fintype β] {m n : ℕ}
    (stat1 stat2 : α → ℕ) (stat1' stat2' : β → ℕ)
    (hpair : pair m n stat1 stat2)
    (h_eq : EquallyDistributed₂ stat1 stat2 stat1' stat2') :
    pair m n stat1' stat2' := by
  rw [pair_iff_qtPoly_eq] at hpair ⊢
  intro q t
  rw [← hpair, (equallyDistributed₂_iff_qtPoly_eq _ _ _ _).mp h_eq]

end Narayana
