import Formalization.NC3.SkipSkew

/-!
# Swapping the `skip` and `mag` statistics on `NC3`

The proof reduces to `qtPoly skip mag = qtPoly skip skew`, combined with
`skip_skew_equallyDistributed`. A bijection `φ : NC3 n → NC3 n` preserving
`skip` and satisfying `skew(φ P) = mag P` is constructed.
-/

open Finset

namespace NC3

variable {n : ℕ}

/-- The bijection `φ : NC3 n → NC3 n` that preserves `skip` and maps `skew` to `mag`.

For `triple (a, b, c)` with `j = b - a - 1`, `m = j / 2`:
* If `a ≥ m + 2`: nonnested `(a-1-m, a+(j+1)/2, b, c)`
* If `a = m + 1`: identity
* If `a ≤ m`: nested `(m+1, c, m+2a+j%2, b)`

For `nonnested_pair (a, b, c, d)` with `x1 = b-a-1`, `m = x1/2`:
* If `a ≥ m + 2`: nonnested `(a-1-m, b-1-m, c, d)`
* If `a = m + 1`: triple `(m+c-b+1, c, d)`
* If `a ≤ m`: nested `(c-a-m, d, a+c-m-1, c)`

For `nested_pair (a, b, c, d)` with `x1 = c-a-1`, `m = x1/2`, `x2 = d-c-1`:
* If `a ≥ m + x2 + 3`: nonnested `(a-2-m-x2, a+m+x2+1, d, b)`
* If `a = m + x2 + 2`: triple `(m+1, m+2a+x1%2, b)`
* If `a ≤ m + x2 + 1`: nested `(m+1, b, m+2a+x1%2, d)`
-/
noncomputable def skipMagBij : NC3 n → NC3 n
  | triple a b c .. =>
    let j := b - a - 1
    let m := j / 2
    if h1 : a ≥ m + 2 then nonnested_pair (a - 1 - m) (a + (j + 1) / 2) b c
    else if h2 : a ≤ m then nested_pair (m + 1) c (m + 2 * a + j % 2) b else triple a b c
  | nonnested_pair a b c d .. =>
    let x1 := b - a - 1
    let m := x1 / 2
    if h1 : a ≥ m + 2 then nonnested_pair (a - 1 - m) (b - 1 - m) c d
    else
      if h2 : a ≤ m then nested_pair (c - a - (b - a) / 2) d (a + c - m - 1) c
      else triple (m + c - b + 1) c d
  | nested_pair a b c d .. =>
    let x1 := c - a - 1
    let m := x1 / 2
    let x2 := d - c - 1
    if h1 : a ≥ m + x2 + 3 then nonnested_pair (a - 2 - m - x2) (a + (c - a) / 2 + d - c) d b
    else
      if h2 : a ≤ m + x2 + 1 then nested_pair (m + 1) b (m + 2 * a + x1 % 2) d
      else triple (m + 1) (m + 2 * a + x1 % 2) b

set_option maxHeartbeats 800000 in
/-- `skipMagBij` preserves the `skip` statistic. -/
lemma skipMagBij_skip (P : NC3 n) : (skipMagBij P).skip = P.skip := by
  cases P <;> simp +decide [skipMagBij]
  · split_ifs <;> simp_all +decide [skip]
    · grind
    · omega
  · split_ifs <;> simp_all +decide [skip]
    · omega
    · omega
    · omega
  · split_ifs <;> simp +decide [*, skip]
    · omega
    · lia
    · grind

/-- `skipMagBij` maps `skew` to `mag`. -/
lemma skipMagBij_skew_eq_mag (P : NC3 n) : (skipMagBij P).skew = P.mag := by
  unfold NC3.skipMagBij skew mag
  grind

/-- `skipMagBij` is injective. -/
lemma skipMagBij_injective : Function.Injective (skipMagBij (n := n)) := by
  intro P Q hPQ
  cases P <;> cases Q <;> simp [skipMagBij] at hPQ
  · grind
  · grind
  · grind
  · grind
  · grind
  · lia
  · grind
  · grind
  · grind

/-- The `(skip, mag)` and `(skip, skew)` q,t-polynomials agree. -/
lemma qtPoly_skip_mag_eq_skip_skew (n : ℕ) (q t : ℕ) :
    qtPoly (skip (n := n)) mag q t = qtPoly (skip (n := n)) skew q t := by
  unfold qtPoly
  have hinj := @skipMagBij_injective n
  have hsurj : Function.Surjective (skipMagBij (n := n)) :=
    (Finite.injective_iff_surjective.mp hinj)
  conv_lhs =>
    rw [show
        (∑ x : NC3 n, q ^ skip x * t ^ mag x) =
          ∑ x : NC3 n, q ^ skip (skipMagBij x) * t ^ skew (skipMagBij x)
        from sum_congr rfl (fun P _ ↦ by rw [skipMagBij_skip, skipMagBij_skew_eq_mag])]
  exact sum_equiv (Equiv.ofBijective _ ⟨hinj, hsurj⟩) (fun _ ↦ by simp [mem_univ]) (fun _ _ ↦ rfl)

/-- The `skip` and `mag` statistics are equidistributed with the `area` and
`bounce` statistics on `NC3 n`. -/
theorem skip_mag_equallyDistributed (n : ℕ) :
    EquallyDistributed₂ (area (n := n)) bounce (skip (n := n)) mag := by
  rw [equallyDistributed₂_iff_qtPoly_eq]
  have h :=
    (equallyDistributed₂_iff_qtPoly_eq area bounce skip skew).mp (skip_skew_equallyDistributed n)
  intro q t
  rw [h q t, qtPoly_skip_mag_eq_skip_skew]

open Narayana

/-- The `skip` and `mag` statistics are a Narayana pair. -/
theorem skip_mag_pair (n : ℕ) : pair 3 n (skip (n := n + 2)) mag :=
  pair_of_equallyDistributed₂ _ _ _ _ (area_bounce_pair _) (skip_mag_equallyDistributed _)

end NC3
