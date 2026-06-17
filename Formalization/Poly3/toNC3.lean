import Formalization.NC3.basic
import Formalization.Poly3.basic

/-!
# Poly3 ↔ NC3 direct correspondence

This file defines an explicit, direct map between `Poly3 n` and `NC3 (n + 2)`
that mirrors the usual pipeline `Poly3 → Polyomino → NC → NC3`,
but writes the images purely in terms of the four coordinates `(u1,u2,l1,l2)`.

Let `a := l1 + 1`, `b1 := u1 + 1`, `c1 := l2 + 2`, `d1 := u2 + 2`.

We use the following case split:
- **Triple** (`u1 = u2`): `NC3.triple a c1 d1`.
- **Nonnested** (`u1 < u2` and `u1 ≤ l2`): `NC3.nonnested_pair a b1 c1 d1`.
- **Nested** (`u1 < u2` and `u1 > l2`): `NC3.nested_pair a d2 c1 b1`
  with `d2 := u1 + 2`.

This choice matches the NC3 area formula with `Poly3.area`, and the
nonnested/nested split agrees with the `u1 ≤ l2` vs `u1 > l2` criterion.

The inverse reads off parameters from the NC3 constructor:
- triple `(a,b,c)` ↦ `l1=a-1, l2=b-2, u1=u2=c-2`;
- nonnested `(a,b,c,d)` ↦ `l1=a-1, u1=b-1, l2=c-2, u2=d-2`;
- nested `(a,b,c,d)` ↦ `l1=a-1, u1=d-2, l2=c-2, u2=b-2`.
-/

variable {n : ℕ}

/-- Map `NC3 → Poly3` (inverse formulas). -/
def NC3.toPoly3 : NC3 (n + 2) → Poly3 n
  | triple a b c .. =>
    { u1 := c - 2
      u2 := c - 2
      l1 := a - 1
      l2 := b - 2 }
  | nonnested_pair a b c d .. =>
    { u1 := b - 1
      u2 := d - 2
      l1 := a - 1
      l2 := c - 2 }
  | nested_pair a b c d .. =>
    { u1 := d - 2
      u2 := b - 2
      l1 := a - 1
      l2 := c - 2 }

namespace Poly3

/-- Direct map `Poly3 → NC3` using the explicit parameter formulas above. -/
def toNC3 (p : Poly3 n) : NC3 (n + 2) := by
  have := p.u_sorted
  have := p.l_sorted
  have := p.l1_lt_u1
  have := p.l2_lt_u2
  have := p.u2_le_n
  exact if hu : p.u1 = p.u2 then NC3.triple (p.l1 + 1) (p.l2 + 2) (p.u2 + 2)
    else
      if _ : p.u1 ≤ p.l2 then NC3.nonnested_pair (p.l1 + 1) (p.u1 + 1) (p.l2 + 2) (p.u2 + 2)
      else NC3.nested_pair (p.l1 + 1) (p.u2 + 2) (p.l2 + 2) (p.u1 + 2)

/-- Equivalence between `Poly3 n` and `NC3 (n + 2)`. -/
def equivNC3 : Poly3 n ≃ NC3 (n + 2) where
  toFun := toNC3
  invFun := NC3.toPoly3
  left_inv := by
    intro p
    simp only [NC3.toPoly3, toNC3]
    by_cases hu : p.u1 = p.u2
    · simp_all
      congr
      rw [hu]
    by_cases hul : p.u1 ≤ p.l2
    · simp_all
    simp_all [LT.lt.not_ge]
  right_inv := by
    rintro (P | P | P)
    · simp only [toNC3, NC3.toPoly3, ↓reduceDIte, NC3.triple.injEq]
      omega
    · simp only [NC3.toPoly3, toNC3]
      split_ifs
      · omega
      · simp_all only [Nat.sub_add_cancel, NC3.nonnested_pair.injEq, true_and]
        omega
      · omega
    · simp only [toNC3, NC3.toPoly3, tsub_le_iff_right]
      split_ifs
      · omega
      · omega
      · simp_all only [Nat.sub_add_cancel, NC3.nested_pair.injEq, true_and]
        omega

noncomputable instance : Fintype (Poly3 n) :=
  Fintype.ofEquiv _ equivNC3.symm

instance : Finite (Poly3 n) :=
  Finite.of_fintype _

/-- Area translation: `Poly3.area` agrees with `NC3.area` under `toNC3`. -/
theorem toNC3_area (p : Poly3 n) : p.toNC3.area = p.area := by
  simp [toNC3, NC3.area, area]
  grind

/-- Bounce translation: `Poly3.bounce` agrees with `NC3.bounce` under `toNC3`. -/
theorem toNC3_bounce (p : Poly3 n) : p.toNC3.bounce = p.bounce := by
  simp [toNC3, NC3.bounce, bounce]
  grind

end Poly3

/-- Area translation: `NC3.area` agrees with `Poly3.area` under `toPoly3`. -/
theorem NC3.toPoly3_area (P : NC3 (n + 2)) : P.toPoly3.area = P.area := by
  simp [NC3.toPoly3, NC3.area, Poly3.area]
  grind

/-- Bounce translation: `NC3.bounce` agrees with `Poly3.bounce` under `toPoly3`. -/
theorem NC3.toPoly3_bounce (P : NC3 (n + 2)) : P.toPoly3.bounce = P.bounce := by
  simp [NC3.toPoly3, NC3.bounce, Poly3.bounce]
  grind
