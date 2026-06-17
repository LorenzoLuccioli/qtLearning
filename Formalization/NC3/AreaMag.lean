import Formalization.NC3.SkipMag

/-!
# `area` / `mag` from `skip` / `mag`

This file proves the `area`/`mag` pairing from the completed `skip`/`mag`
pairing in `Formalization.NC3.SkipMag`.

## Strategy

We construct a bijection `areaMagBij : NC3 n → NC3 n` satisfying:
- `skip (areaMagBij P) = area P`
- `mag (areaMagBij P) = mag P`

Combined with `skip_mag_equallyDistributed`, this gives
`area_mag_equallyDistributed`.
-/

open Finset

namespace NC3

variable {n : ℕ}

/-- Bijection on `NC3 n` mapping `skip` to `area` while preserving `mag`.

- nonnested pairs: identity (since `area = skip`)
- triples with `c = b + 1`: identity
- triples with `c > b + 1`: `T(a,b,c) ↦ N(a, c, b, c-1)`
- nested with `d > c + 1`: `N(a,b,c,d) ↦ N(a, b, c, d-1)`
- nested with `d = c + 1`: `N(a,b,c,d) ↦ T(a, c, b)` -/
def areaMagBij : NC3 n → NC3 n
  | nonnested_pair a b c d .. => nonnested_pair a b c d
  | triple a b c .. => if _ : c ≤ b + 1 then triple a b c else nested_pair a c b (c - 1)
  | nested_pair a b c d .. => if _ : d ≤ c + 1 then triple a c b else nested_pair a b c (d - 1)

/-- Inverse of `areaMagBij`. -/
def areaMagBijInv : NC3 n → NC3 n
  | nonnested_pair a b c d .. => nonnested_pair a b c d
  | triple a b c .. => if _ : c ≤ b + 1 then triple a b c else nested_pair a c b (b + 1)
  | nested_pair a b c d .. => if _ : b ≤ d + 1 then triple a c b else nested_pair a b c (d + 1)

lemma areaMagBij_left_inv (P : NC3 n) : areaMagBijInv (areaMagBij P) = P := by
  unfold areaMagBij areaMagBijInv
  grind

lemma areaMagBij_right_inv (P : NC3 n) : areaMagBij (areaMagBijInv P) = P := by
  cases P <;> simp +decide [areaMagBij, areaMagBijInv]
  · split_ifs <;> simp_all +decide
  · split_ifs <;> simp_all +decide
    · grind
    · grind

/-- `areaMagBij` as an equivalence. -/
def areaMagEquiv : NC3 n ≃ NC3 n where
  toFun := areaMagBij
  invFun := areaMagBijInv
  left_inv := areaMagBij_left_inv
  right_inv := areaMagBij_right_inv

/-- `areaMagBij` maps `skip` to `area`. -/
lemma areaMagBij_skip_eq_area (P : NC3 n) : (areaMagBij P).skip = P.area := by
  cases P <;> simp +decide [areaMagBij]
  · split_ifs <;> simp_all +decide [skip, area]
    · omega
    · omega
  · simp [skip, area]
    omega
  · split_ifs <;> simp_all +decide [skip, area] <;> omega

/-- `areaMagBij` preserves `mag`. -/
lemma areaMagBij_mag (P : NC3 n) : (areaMagBij P).mag = P.mag := by
  cases P
  · cases le_or_gt ‹_› (‹_› + 1) <;> simp_all +decide [areaMagBij, mag]
    split_ifs <;> aesop
  · rfl
  · simp [areaMagBij, mag]
    split_ifs <;> simp_all +decide [Nat.sub_sub]

/-- The `(area, mag)` and `(skip, mag)` q,t-polynomials agree. -/
lemma qtPoly_area_mag_eq_skip_mag (n : ℕ) (q t : ℕ) :
    qtPoly (area (n := n)) mag q t = qtPoly (skip (n := n)) mag q t := by
  unfold qtPoly
  conv_lhs =>
    rw [show
        (∑ x : NC3 n, q ^ area x * t ^ mag x) =
          ∑ x : NC3 n, q ^ skip (areaMagBij x) * t ^ mag (areaMagBij x)
        from sum_congr rfl (fun P _ ↦ by rw [areaMagBij_skip_eq_area, areaMagBij_mag])]
  exact sum_equiv areaMagEquiv (fun _ ↦ by simp [mem_univ]) (fun _ _ ↦ rfl)

/-- The `area` and `mag` statistics are equidistributed with the `area` and
`bounce` statistics on `NC3 n`. -/
theorem area_mag_equallyDistributed (n : ℕ) :
    EquallyDistributed₂ (area (n := n)) bounce (area (n := n)) mag := by
  rw [equallyDistributed₂_iff_qtPoly_eq]
  intro q t
  have h :=
    (equallyDistributed₂_iff_qtPoly_eq area bounce skip mag).mp (skip_mag_equallyDistributed n) q t
  rw [h, qtPoly_area_mag_eq_skip_mag]

open Narayana

/-- The `area` and `mag` statistics are a Narayana pair. -/
theorem area_mag_pair (n : ℕ) : pair 3 n (area (n := n + 2)) mag :=
  pair_of_equallyDistributed₂ _ _ _ _ (area_bounce_pair _) (area_mag_equallyDistributed _)

end NC3
