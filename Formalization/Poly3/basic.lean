import Formalization.Poly.basic

/-- Definition of `Poly3`, representing polyominoes with `m = 3` by 4 coordinates satisfying
certain inequalities. -/
structure Poly3 (n : ℕ) where
  u1 : ℕ
  u2 : ℕ
  l1 : ℕ
  l2 : ℕ
  u_sorted : u1 ≤ u2 := by omega
  l_sorted : l1 ≤ l2 := by omega
  l1_lt_u1 : l1 < u1 := by omega
  l2_lt_u2 : l2 < u2 := by omega
  u2_le_n : u2 ≤ n := by omega
  deriving Repr, DecidableEq

variable {n : ℕ}

/-- Area formula for `Poly3`. -/
def Poly3.area (p : Poly3 n) : ℕ :=
  p.u1 + p.u2 - (p.l1 + p.l2) - 2

/-- Bounce formula for `Poly3` (piecewise). -/
def Poly3.bounce (p : Poly3 n) : ℕ :=
  if p.u1 ≤ p.l2 then 2 * n - p.u1 - p.u2 + 1 else n - p.u1

/-- Step list for the upper path of a `Poly3` polyomino. -/
def Poly3.upper_steps (p : Poly3 n) : List Bool :=
  List.replicate p.u1 true ++ [false] ++ List.replicate (p.u2 - p.u1) true ++ [false] ++
      List.replicate (n - p.u2) true ++
    [false]

/-- Step list for the lower path of a `Poly3` polyomino. -/
def Poly3.lower_steps (p : Poly3 n) : List Bool :=
  [false] ++ List.replicate p.l1 true ++ [false] ++ List.replicate (p.l2 - p.l1) true ++ [false] ++
    List.replicate (n - p.l2) true

/-- The upper path of a `Poly3` as a `PolyominoPath`. -/
def Poly3.upper_path (p : Poly3 n) : PolyominoPath 3 n where
  steps := p.upper_steps
  count_north := by
    simp [Poly3.upper_steps]
    have := p.u_sorted
    have := p.u2_le_n
    omega
  count_east := by simp [Poly3.upper_steps, List.count_replicate]

/-- The lower path of a `Poly3` as a `PolyominoPath`. -/
def Poly3.lower_path (p : Poly3 n) : PolyominoPath 3 n where
  steps := p.lower_steps
  count_north := by
    simp [Poly3.lower_steps]
    have := p.l_sorted
    have := le_trans (le_of_lt p.l2_lt_u2) p.u2_le_n
    omega
  count_east := by simp [Poly3.lower_steps, List.count_replicate]
