import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Bool.Count
import Mathlib.Data.Int.Star
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Cases

open List Finset

variable {m n : ℕ}

section Polyominoes

/-!
Definitions of PolyominoPath and Polyomino. Definitions of `area` and `bounce` statistics.
-/

/-- A path from (0,0) to (m,n) consisting of North and East steps.
Represented as a list of Booleans, where true = North, false = East. -/
@[ext]
structure PolyominoPath (m n : ℕ) where
  steps : List Bool
  count_north : steps.count true = n := by decide
  count_east : steps.count false = m := by decide
  deriving Repr, DecidableEq

/-- Converts a path to a list of vertices. -/
def PolyominoPath.vertices (p : PolyominoPath m n) : List (ℕ × ℕ) :=
  let rec aux (x y : ℕ) : List Bool → List (ℕ × ℕ)
    | [] => [(x, y)]
    | b :: bs => (x, y) :: aux (if b then x else x + 1) (if b then y + 1 else y) bs
  aux 0 0 p.steps

/-- The area under a path (number of cells below it in the m x n rectangle). -/
def PolyominoPath.areaUnder (p : PolyominoPath m n) : ℕ :=
  let rec aux (y : ℕ) : List Bool → ℕ
    | [] => 0
    | b :: bs => if b then aux (y + 1) bs else y + aux y bs
  aux 0 p.steps

/-- PolyominoPath is finite. -/
instance : Finite (PolyominoPath m n) := by
  have h_finite :
    Finite { l : List Bool // l.length = m + n ∧ l.count true = n ∧ l.count false = m } := by
    have h_finite : Set.Finite {l : List Bool | l.length = m + n} := finite_length_eq Bool (m + n)
    exact Set.Finite.to_subtype <| h_finite.subset fun x hx ↦ hx.1
  have h_finite : Finite { l : List Bool // l.count true = n ∧ l.count false = m } := by
    convert h_finite using 1
    congr with l
    aesop
  refine h_finite.of_injective (fun x ↦ ⟨x.steps, x.count_north, x.count_east⟩) fun x y hxy ↦ ?_
  ext : 1
  simpa using hxy

noncomputable instance : Fintype (PolyominoPath m n) :=
  Fintype.ofFinite _

/-- A parallelogram polyomino. -/
@[ext]
structure Polyomino (m n : ℕ) where
  /-- The upper path of the polyomino. -/
  upper : PolyominoPath m n
  /-- The lower path of the polyomino. -/
  lower : PolyominoPath m n
  /-- The paths touch only at the starting point and at the ending point. -/
  touch_only_at_ends : upper.vertices ∩ lower.vertices = [(0, 0), (m, n)] := by decide
  /-- The upper path is strictly above the lower path in between.
        Since they don't touch, we just need to check one intermediate point or area.
        Given the touch condition, area_upper > area_lower is sufficient if m,n > 0. -/
  upper_above_lower : upper.areaUnder ≥ lower.areaUnder := by decide
  deriving Repr, DecidableEq

instance : Finite (Polyomino m n) := by
  have h_finite_paths : Set.Finite {p : List Bool | (p.count true) = n ∧ (p.count false) = m} :=
    (finite_length_eq Bool (m + n)).subset fun p hp ↦ by grind
  have h_polyomino_finite : Set.Finite {p : PolyominoPath m n | True} := by
    convert
      h_finite_paths.preimage (f := fun p : PolyominoPath m n ↦ p.steps) (fun p hp q hq h_eq ↦ ?_)
    · exact Set.ext fun p ↦ ⟨fun hp ↦ ⟨p.count_north, p.count_east⟩, fun hp ↦ by simp⟩
    · ext : 1
      grind
  refine Set.finite_univ_iff.mp ?_
  have h_polyomino_finite :
    Set.Finite (.image (fun p ↦ (p.upper, p.lower)) {p : Polyomino m n | True}) :=
    (h_polyomino_finite.prod h_polyomino_finite).subset
      (Set.image_subset_iff.mpr fun p hp ↦ by simp)
  refine h_polyomino_finite.of_finite_image (fun p hp q hq h ↦ ?_)
  ext : 1 <;> grind

noncomputable instance : Fintype (Polyomino m n) :=
  Fintype.ofFinite _

end Polyominoes

section Statistics

/-- The **area** of a polyomino, nonnormalized. -/
def Polyomino.area' (P : Polyomino m n) : ℕ :=
  P.upper.areaUnder - P.lower.areaUnder

/-- The **area** of a polyomino normalized by subtracting `(m + n - 1)`. -/
def Polyomino.area (P : Polyomino m n) : ℕ :=
  P.area' - (m + n - 1)

/-- Computes the height of the path at each column x = 0 to m-1. Returns a list of length m. -/
def PolyominoPath.get_heights (p : PolyominoPath m n) : List ℕ :=
  let rec aux (y : ℕ) (acc : List ℕ) : List Bool → List ℕ
    | [] => acc.reverse
    | true :: bs => aux (y + 1) acc bs
    | false :: bs => aux y (y :: acc) bs
  aux 0 [] p.steps

/-- Computes the x-coordinate of the vertical step at each height y = 0 to n-1.
Returns a list of length n. -/
def PolyominoPath.get_verticals (p : PolyominoPath m n) : List ℕ :=
  let rec aux (x : ℕ) (acc : List ℕ) : List Bool → List ℕ
    | [] => acc.reverse
    | true :: bs => aux x (x :: acc) bs
    | false :: bs => aux (x + 1) acc bs
  aux 0 [] p.steps

/-- The **bounce** statistic, nonnormalized. -/
def Polyomino.bounce' (P : Polyomino m n) : ℕ :=
  if m = 0 ∨ n = 0 then 0
  else
    let u_heights := P.upper.get_heights
    let l_verticals := P.lower.get_verticals
    let rec loop (x y k acc : ℕ) (fuel : ℕ) : ℕ :=
      (match fuel with
      | 0 => acc
      | fuel + 1 =>
        if x ≥ m ∧ y ≥ n then acc
        else
          let next_y := if x > 0 ∧ x - 1 < m then u_heights.getD (x - 1) 0 else y
          let next_x := if next_y > 0 ∧ next_y - 1 < n then l_verticals.getD (next_y - 1) 0 else x
          let term := (next_y - y) * k + (next_x - x) * k
          if next_x = x ∧ next_y = y then acc else loop next_x next_y (k + 1) (acc + term) fuel)
    loop 1 0 1 0 (m + n + 2)

/-- The **bounce** statistic normalized by subtracting `(m + n - 1)`. -/
def Polyomino.bounce (P : Polyomino m n) : ℕ :=
  P.bounce' - (m + n - 1)

end Statistics

section PathProperties

/-! ## Properties of get_heights and get_verticals

These are canonical lemmas about `PolyominoPath.get_heights` and
`PolyominoPath.get_verticals`. Downstream files should import and use these
rather than re-proving them locally.
-/

/-
`get_heights` returns a list of length `m`.
-/
lemma PolyominoPath.get_heights_length (p : PolyominoPath m n) : p.get_heights.length = m := by
  -- By induction on the steps list, we can show that the auxiliary function's length is equal to the count of false in the steps list.
  have h_ind :
    ∀ (y : ℕ) (acc : List ℕ) (steps : List Bool),
      (PolyominoPath.get_heights.aux y acc steps).length = acc.length + steps.count false := by
    intros y acc steps
    induction' steps with b steps ih generalizing y acc
    · simp +decide [PolyominoPath.get_heights.aux]
    · cases b <;> simp +arith +decide [*, PolyominoPath.get_heights.aux]
  simpa [p.count_east] using h_ind 0 [] p.steps

/-
`get_verticals` returns a list of length `n`.
-/
lemma PolyominoPath.get_verticals_length (p : PolyominoPath m n) : p.get_verticals.length = n := by
  -- We prove a helper lemma: the length of `get_verticals.aux x acc steps` is `acc.length + steps.count true`.
  have h_aux_length (x : ℕ) (acc : List ℕ) (steps : List Bool) :
    (PolyominoPath.get_verticals.aux x acc steps).length = acc.length + steps.count true := by
    -- We prove this lemma `l_aux` by induction on `steps` since `PolyominoPath.get_verticals.aux`
                -- is defined by case splitting on `steps`.
    induction steps generalizing x acc
    · simp +arith +decide [PolyominoPath.get_verticals.aux]
    · cases ‹Bool› <;> simp_all +arith +decide [PolyominoPath.get_verticals.aux]
  convert h_aux_length 0 [] p.steps using 1
  simp +decide [p.count_north]

/-
All heights are ≤ `n`.
-/
lemma PolyominoPath.get_heights_le (p : PolyominoPath m n) (i : ℕ) (_hi : i < m) :
    p.get_heights.getD i 0 ≤ n := by
  have h_all_heights_le_n :
    ∀ y acc steps,
      (∀ h ∈ acc, h ≤ y) →
        (∀ h ∈ PolyominoPath.get_heights.aux y acc steps, h ≤ y + (steps.count true)) := by
    intros y acc steps h_acc
    induction' steps with b steps ih generalizing y acc
    simp_all +decide [PolyominoPath.get_heights.aux]
    cases b <;> simp_all +decide [PolyominoPath.get_heights.aux]
    · grind
    · grind
  have h_heights_le_n : ∀ h ∈ p.get_heights, h ≤ n := by
    exact fun h hh ↦
      le_trans (h_all_heights_le_n 0 [] p.steps (by norm_num) h hh)
        (by simp +decide [p.count_north])
  by_cases hi' : i < p.get_heights.length <;> simp_all +decide

/-
All verticals are ≤ `m`.
-/
lemma PolyominoPath.get_verticals_le (p : PolyominoPath m n) (i : ℕ) (_hi : i < n) :
    p.get_verticals.getD i 0 ≤ m := by
  -- By definition of `get_verticals`, we know that every element in the list is less than or equal to `m`.
  have h_verticals_le :
    ∀ (x : ℕ) (acc : List ℕ) (steps : List Bool),
      (∀ v ∈ acc, v ≤ x) →
        (∀ v ∈ PolyominoPath.get_verticals.aux x acc steps, v ≤ x + steps.count false) := by
    intros x acc steps hacc v hv
    induction' steps with step steps ih generalizing x acc v
    · simp_all +decide [PolyominoPath.get_verticals.aux]
    · cases step <;> simp_all +decide [PolyominoPath.get_verticals.aux]
      · linarith [ih (x + 1) acc (fun v hv ↦ by linarith [hacc v hv]) v hv]
      · grind
  convert h_verticals_le 0 [] p.steps (by norm_num) _ _
  · rw [zero_add, p.count_east]
  · -- By definition of `get_verticals`, we know that every element in the list is less than or equal to `m`. Use this fact.
    have h_verticals_le : length (PolyominoPath.get_verticals.aux 0 [] p.steps) = n := by
      convert PolyominoPath.get_verticals_length p using 1
    unfold PolyominoPath.get_verticals
    aesop

/-
The list returned by `get_heights` is sorted (pairwise ≤).
-/
lemma PolyominoPath.get_heights_sorted (p : PolyominoPath m n) :
    List.Pairwise (· ≤ ·) p.get_heights := by
  -- Introduce a stronger inductive hypothesis to prove that the output of `get_heights.aux` is sorted.
        -- This avoids `get_heights` in intermediate changes, as the stronger goal implies the original pairwise goal easily.
  suffices H_ind :
    ∀ (y : ℕ) (acc : List ℕ),
      (∀ (x : ℕ), x ∈ acc → x ≤ y) →
        List.Pairwise (· ≤ ·) (acc.reverse) →
          List.Pairwise (· ≤ ·) (PolyominoPath.get_heights.aux y acc p.steps)
    by simpa using H_ind 0 [] (by simp) (by simp)
  intro y acc h₁ h₂
  induction' p.steps with b bs ih generalizing y acc
  · exact Pairwise.imp (fun {a b} a_1 ↦ a_1) h₂
  · cases b <;> simp +decide [*, PolyominoPath.get_heights.aux]
    · grind +splitIndPred
    · exact ih _ _ (fun x hx ↦ Nat.le_succ_of_le (h₁ x hx)) h₂

/-
Heights are non-decreasing.
-/
lemma PolyominoPath.get_heights_mono (p : PolyominoPath m n) (i j : ℕ) (hij : i ≤ j) (hj : j < m) :
    p.get_heights.getD i 0 ≤ p.get_heights.getD j 0 := by
  have := p.get_heights_sorted
  rw [pairwise_iff_get] at this
  by_cases hi : i < p.get_heights.length <;> by_cases hj : j < p.get_heights.length <;>
    simp_all +decide
  · cases lt_or_eq_of_le hij <;> [exact this ⟨i, hi⟩ ⟨j, hj⟩ ‹_›; aesop]
  · linarith [show p.get_heights.length = m from by simpa using PolyominoPath.get_heights_length p]

/-
Verticals are non-decreasing.
-/
lemma PolyominoPath.get_verticals_mono (p : PolyominoPath m n) (i j : ℕ) (hij : i ≤ j)
    (hj : j < n) : p.get_verticals.getD i 0 ≤ p.get_verticals.getD j 0 := by
  -- We'll use the fact that `get_verticals` is the same as `get_heights` with the steps negated.
  have h_neg :
    ∀ (steps : List Bool) (x : ℕ) (acc : List ℕ),
      PolyominoPath.get_verticals.aux x acc steps =
        PolyominoPath.get_heights.aux x acc (steps.map (!·)) := by
    intros steps x acc
    induction' steps with b bs ih generalizing x acc <;>
      simp_all +decide [PolyominoPath.get_verticals.aux, PolyominoPath.get_heights.aux]
    cases b <;> simp_all +decide [PolyominoPath.get_verticals.aux, PolyominoPath.get_heights.aux]
  have h_rewrite :
    p.get_verticals =
      PolyominoPath.get_heights
        (⟨p.steps.map (!·), by
            convert p.count_east using 1
            rw [count]
            simp +decide [count]
            rfl, by
            convert p.count_north using 1
            rw [count]
            rw [countP_map]
            congr
            ext
            aesop⟩ :
          PolyominoPath n m) :=
    by convert h_neg p.steps 0 [] using 1
  generalize_proofs at *
  exact h_rewrite.symm ▸ PolyominoPath.get_heights_mono _ _ _ hij (by linarith)

end PathProperties
