import Formalization.Poly.utils

/-!
# Incremental q,t-Narayana positivity

This file formalizes paper proposition `prop:incremental-narayana-positive`.
The proof embeds polyominoes of width `m` into polyominoes of width `m + 1`
while preserving the normalized `area` and `bounce` statistics.

## Main results

* `Narayana.growEmbed` — an embedding `Polyomino k m → Polyomino k (m+1)`.
* `Narayana.growEmbed_injective` — the growth embedding is injective.
* `Narayana.incrementalNarayanaPositive` — coefficientwise monotonicity.
-/

open scoped BigOperators
open Polyomino List Finset

namespace Narayana

noncomputable section

variable {k m : ℕ}

/-! ### Coefficient / fiber-count interface -/

/-- The coefficient of `q^a · t^b` in the q,t-Narayana polynomial `N_{m,k}(q,t)`.
    This is the number of polyominoes `P : Polyomino k m` with
    `P.area = a` and `P.bounce = b`. -/
def narayanaCoeff (k m a b : ℕ) : ℕ :=
  (Finset.univ.filter (fun P : Polyomino k m ↦ P.area = a ∧ P.bounce = b)).card

/-! ### Growth embedding on paths -/

/-- Prepend a North step (`true`) to a path, producing a path with one more North step. -/
def growPath (p : PolyominoPath k m) : PolyominoPath k (m + 1) where
  steps := true :: p.steps
  count_north := by simp [p.count_north]
  count_east := by simp [p.count_east]

/-- Helper: a path starting with `false` equals `false :: tail`. -/
private lemma steps_eq_cons_tail (p : PolyominoPath k m) (h : p.steps.head? = some false) :
    p.steps = false :: p.steps.tail := by
  cases hs : p.steps with
  | nil => simp [hs] at h
  | cons hd tl =>
    simp [hs] at h
    subst h
    rfl

/-- Insert a North step after the first East step of a path. -/
def growPathInsert (p : PolyominoPath k m) (h : p.steps.head? = some false) :
    PolyominoPath k (m + 1) where
  steps := false :: true :: p.steps.tail
  count_north := by
    have hp := steps_eq_cons_tail p h
    have := p.count_north
    rw [hp] at this
    simp at this ⊢
    exact this
  count_east := by
    have hp := steps_eq_cons_tail p h
    have := p.count_east
    rw [hp] at this
    simp at this ⊢
    exact this

/-! ### Area helper lemmas (needed before growEmbed) -/

/-- Shifting the starting height by 1 in the area computation adds `count false`. -/
private lemma areaUnder_aux_shift (steps : List Bool) (y : ℕ) :
    PolyominoPath.areaUnder.aux (y + 1) steps =
      PolyominoPath.areaUnder.aux y steps + steps.count false := by
  induction steps generalizing y with
  | nil => simp [PolyominoPath.areaUnder.aux]
  | cons b bs ih =>
    cases b <;> simp [PolyominoPath.areaUnder.aux]
    · specialize ih y
      omega
    · specialize ih (y + 1)
      linarith

/-- Area under a path with a prepended North step. -/
lemma areaUnder_growPath (p : PolyominoPath k m) : (growPath p).areaUnder = p.areaUnder + k := by
  simp only [growPath, PolyominoPath.areaUnder]
  show PolyominoPath.areaUnder.aux 1 p.steps = PolyominoPath.areaUnder.aux 0 p.steps + k
  rw [show (1 : ℕ) = 0 + 1 from rfl, areaUnder_aux_shift, p.count_east]

/-- Area under a path with North inserted after the first East step. -/
lemma areaUnder_growPathInsert (p : PolyominoPath k m) (h : p.steps.head? = some false) :
    (growPathInsert p h).areaUnder = p.areaUnder + (k - 1) := by
  have hp := steps_eq_cons_tail p h
  have lhs_eq : (growPathInsert p h).areaUnder = PolyominoPath.areaUnder.aux 1 p.steps.tail := by
    unfold growPathInsert PolyominoPath.areaUnder
    simp only [PolyominoPath.areaUnder.aux, ite_true, Nat.zero_add]
    simp
  have rhs_eq : p.areaUnder = PolyominoPath.areaUnder.aux 0 p.steps.tail := by
    unfold PolyominoPath.areaUnder
    conv_lhs => rw [hp]
    simp only [PolyominoPath.areaUnder.aux, Nat.zero_add]
    simp
  rw [lhs_eq, rhs_eq, show (1 : ℕ) = 0 + 1 from rfl, areaUnder_aux_shift]
  have hcf : p.steps.tail.count false = k - 1 := by
    have := p.count_east
    rw [hp] at this
    simp at this
    omega
  rw [hcf]

/-! ### Structural lemmas about valid polyominoes -/

/-- For a valid polyomino with `k > 0` and `m > 0`, the upper path starts with
    a North step. -/
lemma upper_starts_north (P : Polyomino k m) [NeZero k] [NeZero m] :
    P.upper.steps.head? = some true := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  by_contra! h_contra
  have h_upper_start : P.upper.vertices[1]! = (1, 0) := by
    rcases n : P.upper.steps with (_ | ⟨_, _ | l⟩) <;> simp_all +decide [PolyominoPath.vertices]
    · have := P.upper.count_north
      aesop
    · cases l <;> simp +decide [PolyominoPath.vertices.aux]
  have h_lower_start : P.lower.vertices[1]! = (0, 1) ∨ P.lower.vertices[1]! = (1, 0) := by
    have h_lower_start : P.lower.vertices[1]!.1 + P.lower.vertices[1]!.2 = 1 := by
      apply vertex_coord_sum
      rw [vertices_length]
      linarith
    grind
  have h_y_diff : y_diff P 1 > 0 := by apply y_diff_pos P (by norm_num) (by omega)
  cases h_lower_start <;> simp_all +decide [y_diff]
  · grind +splitImp
  · grind

/-- For a valid polyomino with `k > 0` and `m > 0`, the lower path starts with
    an East step. -/
lemma lower_starts_east (P : Polyomino k m) [NeZero k] [NeZero m] :
    P.lower.steps.head? = some false := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  by_contra h_contra
  have h_y_diff_pos : y_diff P 1 > 0 := by
    apply y_diff_pos P
    · decide +revert
    · omega
  rcases n : P.lower.steps with (_ | ⟨b, _ | ⟨c, l⟩⟩) <;> simp_all +decide [y_diff]
  · have := P.lower.count_north
    have := P.lower.count_east
    aesop
  · rcases n' : P.upper.steps with (_ | ⟨b, _ | ⟨c, l⟩⟩) <;>
      simp_all +decide [PolyominoPath.vertices]
    · cases b <;> contradiction
    · cases b <;> cases c <;> simp_all +decide [PolyominoPath.vertices.aux]
  · rcases n' : P.upper.steps with (_ | ⟨d, _ | ⟨e, l'⟩⟩) <;>
      simp_all +decide [PolyominoPath.vertices]
    · cases d <;> simp_all +decide [PolyominoPath.vertices.aux]
    · cases d <;> cases e <;> simp_all +decide [PolyominoPath.vertices.aux]

/-! ### Growth embedding on polyominoes -/

/-- The growth embedding preserves the vertices-touch condition.
-/
lemma growEmbed_touch_only_at_ends (P : Polyomino k m) [NeZero k] [NeZero m] :
    (growPath P.upper).vertices ∩ (growPathInsert P.lower (lower_starts_east P)).vertices =
      [(0, 0), (k, m + 1)] := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  have h_upper_vertices :
    (growPath P.upper).vertices = (0, 0) :: (P.upper.vertices.map (fun (x, y) ↦ (x, y + 1))) := by
    -- By definition of `vertices.aux`, we can expand the expression for the vertices of the grown path.
    have h_vertices_aux :
      ∀ (x y : ℕ) (steps : List Bool),
        PolyominoPath.vertices.aux x (y + 1) steps =
          (PolyominoPath.vertices.aux x y steps).map (fun (x, y) ↦ (x, y + 1)) := by
      intros x y steps
      induction' steps with b bs ih generalizing x y <;>
        simp +decide [*, PolyominoPath.vertices.aux]
      grind
    exact h_vertices_aux 0 0 P.upper.steps ▸ rfl
  have h_lower_vertices :
    (growPathInsert P.lower (lower_starts_east P)).vertices =
      (0, 0) :: (1, 0) :: (P.lower.vertices.tail.map (fun (x, y) ↦ (x, y + 1))) := by
    unfold PolyominoPath.vertices growPathInsert
    simp +decide
    cases h : P.lower.steps <;> simp_all +decide [PolyominoPath.vertices.aux]
    · have := P.lower.count_east
      aesop
    · rename_i b bs
      cases b <;> simp_all +decide
      · -- By definition of `PolyominoPath.vertices.aux`, we can prove this by induction on `bs`.
        have h_aux_induction :
          ∀ (bs : List Bool) (x y : ℕ),
            PolyominoPath.vertices.aux x (y + 1) bs =
              List.map (fun p ↦ (p.1, p.2 + 1)) (PolyominoPath.vertices.aux x y bs) := by
          intros bs x y
          induction' bs with b bs ih generalizing x y <;>
            simp_all +decide [PolyominoPath.vertices.aux]
          grind
        exact h_aux_induction _ _ _
      · have := lower_starts_east P
        aesop
  have h_inter : (P.upper.vertices ∩ P.lower.vertices) = [(0, 0), (k, m)] := by
    exact P.touch_only_at_ends
  simp +decide [h_upper_vertices, h_lower_vertices]
  rw [inter_def] at *
  rw [List.filter_cons]
  simp +decide
  rw [List.filter_map]
  simp +decide
  convert congr_arg (fun l ↦ List.filter (fun x ↦ x ≠ (0, 0)) l) h_inter using 1
  · rw [List.filter_filter]
    refine' List.filter_congr fun x hx ↦ _
    rcases x with ⟨x, y⟩
    simp +decide [mem_iff_get]
    by_cases hx' : x = 0 <;> by_cases hy' : y = 0 <;> simp +decide [hx', hy']
    · intro x hx
      have hx_lt : ↑x + 1 < P.lower.vertices.length := by
        have := x.isLt
        simp only [length_map, length_tail, vertices_length] at this
        rw [vertices_length]
        omega
      have hvc := @vertex_coord_sum _ _ P.lower (↑x + 1) hx_lt
      have h_eq : P.lower.vertices[↑x + 1]! = P.lower.vertices[↑x + 1] := by
        simp [getElem?_eq_getElem hx_lt]
      rw [h_eq] at hvc
      intro h2
      rw [hx, h2] at hvc
      omega
    · constructor <;> rintro ⟨n, hn⟩
      · use ⟨n + 1, by grobner⟩
        generalize_proofs at *
        exact Prod.ext hn.1 hn.2
      · use ⟨n - 1, by
            rcases n with ⟨_ | n, hn⟩ <;> simp_all +decide
            · rcases k with (_ | k) <;> rcases m with (_ | m) <;> simp_all +decide [vertices_length]
            · exact Nat.lt_pred_iff.mpr ‹_›⟩
        generalize_proofs at *
        rcases n with ⟨_ | n, hn⟩ <;> simp_all +decide
        have :=
          @vertex_coord_sum _ _ P.lower 0 (by
              rw [vertices_length]
              omega)
        simp_all +decide
    · constructor <;> rintro ⟨n, hn⟩
      · use ⟨n + 1, by grind⟩
        generalize_proofs at *
        exact Prod.ext hn.1 hn.2
      · use ⟨n - 1, by
            rcases n with ⟨_ | n, hn⟩ <;> simp_all +decide
            · rcases k with (_ | k) <;> rcases m with (_ | m) <;> simp_all +decide [vertices_length]
            · exact Nat.lt_pred_iff.mpr ‹_›⟩
        generalize_proofs at *
        have h_lower_start : P.lower.vertices[0]! = (0, 0) := by
          cases h : P.lower.steps <;> simp_all +decide [PolyominoPath.vertices]
          cases ‹Bool› <;> simp +decide [PolyominoPath.vertices.aux]
        grind
    · constructor <;> rintro ⟨n, hn⟩
      · use ⟨n + 1, by grind⟩
        generalize_proofs at *
        exact Prod.ext hn.1 hn.2
      · use ⟨n - 1, by
            rcases n with ⟨_ | n, hn⟩ <;> simp_all +decide
            · have := vertices_length P.lower
              aesop
            · exact Nat.lt_pred_iff.mpr ‹_›⟩
        generalize_proofs at *
        rcases n with ⟨_ | n, hn⟩ <;> simp_all +decide
        rcases P with ⟨⟨l₁, hl₁, hl₂⟩, ⟨l₂, hl₃, hl₄⟩, h₅, h₆⟩
        simp_all +decide [PolyominoPath.vertices]
        cases l₂ <;> simp_all +decide [PolyominoPath.vertices.aux]
  · simp [List.filter_cons]
    omega

/-- The growth embedding preserves upper-above-lower. -/
lemma growEmbed_upper_above_lower (P : Polyomino k m) [NeZero k] [NeZero m] :
    (growPath P.upper).areaUnder ≥ (growPathInsert P.lower (lower_starts_east P)).areaUnder := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [areaUnder_growPath, areaUnder_growPathInsert]
  have := P.upper_above_lower
  omega

/-- The growth embedding: `Polyomino k m → Polyomino k (m+1)`.

    Upper path `U` ↦ `N :: U` (prepend North step).
    Lower path `E :: L` ↦ `E :: N :: L` (insert North after first East). -/
def growEmbed (P : Polyomino k m) [NeZero k] [NeZero m] : Polyomino k (m + 1) where
  upper := growPath P.upper
  lower := growPathInsert P.lower (lower_starts_east P)
  touch_only_at_ends := growEmbed_touch_only_at_ends P
  upper_above_lower := growEmbed_upper_above_lower P

/-! ### Injectivity -/

/-- The growth embedding is injective. -/
theorem growEmbed_injective [NeZero k] [NeZero m] :
    Function.Injective (fun P : Polyomino k m ↦ growEmbed P) := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  intro P Q h
  have hu : P.upper = Q.upper := by
    have h1 := congrArg upper h
    simp only [growEmbed] at h1
    have : P.upper.steps = Q.upper.steps := by
      simp only [growPath, PolyominoPath.mk.injEq] at h1
      exact tail_eq_of_cons_eq h1
    exact PolyominoPath.ext this
  have hl : P.lower = Q.lower := by
    have h1 := congrArg lower h
    simp only [growEmbed] at h1
    have : P.lower.steps = Q.lower.steps := by
      simp only [growPathInsert, PolyominoPath.mk.injEq] at h1
      have htail := tail_eq_of_cons_eq (tail_eq_of_cons_eq h1)
      have hpL := steps_eq_cons_tail P.lower (lower_starts_east P)
      have hqL := steps_eq_cons_tail Q.lower (lower_starts_east Q)
      rw [hpL, hqL]
      exact congrArg (false :: ·) htail
    exact PolyominoPath.ext this
  exact Polyomino.ext hu hl

/-! ### Area preservation -/

/-- The raw area (area') increases by exactly 1 under the growth embedding. -/
theorem growEmbed_area'_succ (P : Polyomino k m) [NeZero k] [NeZero m] :
    (growEmbed P).area' = P.area' + 1 := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [area', growEmbed]
  rw [areaUnder_growPath, areaUnder_growPathInsert]
  have hge := P.upper_above_lower
  omega

/-- The growth embedding preserves normalized area. -/
theorem growEmbed_area (P : Polyomino k m) [NeZero k] [NeZero m] : (growEmbed P).area = P.area := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [area]
  rw [growEmbed_area'_succ P]
  omega

/-! ### Bounce preservation -/

/-- The heights of the grown upper path are each one more than original.
-/
lemma get_heights_growPath (p : PolyominoPath k m) :
    (growPath p).get_heights = p.get_heights.map (· + 1) := by
  -- Let's prove the auxiliary lemma that `aux (y+1) (acc.map (· + 1)) steps = (aux y acc steps).map (· + 1)`.
  have aux_map :
    ∀ (y : ℕ) (acc : List ℕ) (steps : List Bool),
      PolyominoPath.get_heights.aux (y + 1) (acc.map (· + 1)) steps =
        (PolyominoPath.get_heights.aux y acc steps).map (· + 1) := by
    -- We'll use induction on the list of steps to prove the auxiliary lemma.
    intro y acc steps
    induction' steps with step steps ih generalizing y acc
    · simp [PolyominoPath.get_heights.aux]
    · cases step <;> simp_all +decide [PolyominoPath.get_heights.aux]
      convert ih y (y :: acc) using 1
  convert aux_map 0 [] p.steps using 1

/-- Helper: PolyominoPath.get_verticals.aux relates to get_verticals_aux.
-/
private lemma get_verticals_aux_eq (x : ℕ) (acc : List ℕ) (steps : List Bool) :
    PolyominoPath.get_verticals.aux x acc steps = get_verticals_aux x acc steps := by
  -- We proceed by induction on the steps list.
  induction' steps with step steps ih generalizing x acc
  · rfl
  · -- Consider the two cases for `step`: `true` and `false`.
    cases step <;> simp [PolyominoPath.get_verticals.aux, get_verticals_aux, ih]

/-- The verticals of the grown lower path get a 1 prepended.
-/
lemma get_verticals_growPathInsert (p : PolyominoPath k m) (h : p.steps.head? = some false) :
    (growPathInsert p h).get_verticals = 1 :: p.get_verticals := by
  have h_growPathInsert_verticals :
    (get_verticals_aux 0 [] (false :: true :: p.steps.tail)) =
      1 :: (get_verticals_aux 1 [] p.steps.tail) := by
    rw [get_verticals_list_eq_aux_global]
    rw [get_verticals_list_eq_aux_global]
    aesop
  have h_growPathInsert_verticals : (get_verticals_aux 1 [] p.steps.tail) = p.get_verticals := by
    rw [← get_verticals_aux_eq]
    rw [show p.get_verticals = PolyominoPath.get_verticals.aux 0 [] p.steps from rfl]
    rw [show p.steps = false :: p.steps.tail from steps_eq_cons_tail p h]
    rfl
  convert ‹get_verticals_aux 0 [] (false :: true :: p.steps.tail) =
        1 :: get_verticals_aux 1 [] p.steps.tail› using 1
  · exact get_verticals_aux_eq _ _ _
  · rw [h_growPathInsert_verticals]

/-- A standalone version of the bounce loop, parameterized by all captured variables. -/
def bounceLoop (km kn : ℕ) (u_heights l_verticals : List ℕ) (x y ki acc fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    if x ≥ km ∧ y ≥ kn then acc
    else
      let next_y := if x > 0 ∧ x - 1 < km then u_heights.getD (x - 1) 0 else y
      let next_x := if next_y > 0 ∧ next_y - 1 < kn then l_verticals.getD (next_y - 1) 0 else x
      let term := (next_y - y) * ki + (next_x - x) * ki
      if next_x = x ∧ next_y = y then acc
      else bounceLoop km kn u_heights l_verticals next_x next_y (ki + 1) (acc + term) fuel

/-- The bounce loop is additive in the accumulator.
-/
lemma bounceLoop_acc_add (km kn : ℕ) (u_heights l_verticals : List ℕ) (x y ki acc c fuel : ℕ) :
    bounceLoop km kn u_heights l_verticals x y ki (acc + c) fuel =
      bounceLoop km kn u_heights l_verticals x y ki acc fuel + c := by
  -- We proceed by induction on the fuel.
  induction' fuel with fuel ih generalizing x y ki acc
  · rfl
  · unfold bounceLoop
    grind

/-- The bounce' loop equals bounceLoop with the captured parameters.
-/
lemma bounce'_eq_bounceLoop (P : Polyomino k m) [NeZero k] [NeZero m] :
    P.bounce' = bounceLoop k m P.upper.get_heights P.lower.get_verticals 1 0 1 0 (k + m + 2) := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 :=
    Nat.pos_of_ne_zero
      (NeZero.ne m)
        -- Since $k > 0$ and $m > 0$, the condition $k = 0 ∨ m = 0$ is false.
  have h_false : ¬(k = 0 ∨ m = 0) := by grind
  simp +decide [h_false, bounce']
  congr! 1
  funext km kn u_heights l_verticals x y ki acc fuel
  exact (by
      induction' fuel with fuel ih generalizing x y ki acc <;>
        simp +decide [*, bounce'.loop, bounceLoop])

/-- The bounce loop with shifted heights/verticals and y+1 equals the original.
    Requires x > 0, x - 1 < km, heights ≥ 1, verticals ≥ 1 and ≤ km.
-/
lemma bounceLoop_shift (km kn : ℕ) (u_heights l_verticals : List ℕ) (x y ki acc fuel : ℕ)
    (hx : x > 0) (hxkm : x - 1 < km) (hh : ∀ (i : ℕ), i < km → u_heights.getD i 0 ≥ 1)
    (hv : ∀ (j : ℕ), j < kn → l_verticals.getD j 0 ≥ 1)
    (hvmax : ∀ (j : ℕ), j < kn → l_verticals.getD j 0 ≤ km) (hlen_h : u_heights.length = km)
    (hlen_v : l_verticals.length = kn) :
    bounceLoop km (kn + 1) (u_heights.map (· + 1)) (1 :: l_verticals) x (y + 1) ki acc fuel =
      bounceLoop km kn u_heights l_verticals x y ki acc fuel := by
  induction' fuel with fuel ih generalizing x y ki acc
  · rfl
  · by_cases h : x ≥ km ∧ y + 1 ≥ kn + 1 <;> simp_all +decide [bounceLoop]
    grind +splitImp

/-- All upper path heights are ≥ 1 when the upper path starts with North.
-/
lemma upper_heights_ge_one (P : Polyomino k m) [NeZero k] [NeZero m] :
    ∀ (i : ℕ), i < k → P.upper.get_heights.getD i 0 ≥ 1 := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold PolyominoPath.get_heights
  have h_upper_north : P.upper.steps.head? = some true := upper_starts_north P
  rcases x : P.upper.steps with (_ | ⟨_, _ | l⟩) <;>
    simp_all +decide [PolyominoPath.get_heights.aux]
  · have := P.upper.count_north
    have := P.upper.count_east
    aesop
  · -- By induction on the list, we can show that the auxiliary function's result is always at least 1.
    have h_aux_ge_one :
      ∀ (y : ℕ) (acc : List ℕ) (steps : List Bool),
        y ≥ 1 →
          (∀ x ∈ acc, 1 ≤ x) →
            (∀ i < length (PolyominoPath.get_heights.aux y acc steps),
              1 ≤ (PolyominoPath.get_heights.aux y acc steps).getD i 0) := by
      intros y acc steps hy hacc i hi
      induction' steps with b bs ih generalizing y acc <;>
        simp_all +decide [PolyominoPath.get_heights.aux]
      cases b <;> simp_all +decide [PolyominoPath.get_heights.aux]
    convert h_aux_ge_one 1 [] (l :: ‹_›) (by norm_num) (by norm_num) using 1
    rw [show (PolyominoPath.get_heights.aux 1 [] (l :: _)).length = k from ?_]
    · grind
    · have h_length :
        ∀ (y : ℕ) (acc : List ℕ) (steps : List Bool),
          (PolyominoPath.get_heights.aux y acc steps).length = acc.length + steps.count false := by
        intros y acc steps
        induction' steps with b bs ih generalizing y acc <;>
          simp_all +decide [PolyominoPath.get_heights.aux]
        cases b <;> simp_all +decide [PolyominoPath.get_heights.aux]
        ring
      have := P.upper.count_east
      aesop

/-- The lower path verticals are all ≤ k (columns are in range).
-/
lemma lower_verticals_le_km (P : Polyomino k m) :
    ∀ (j : ℕ), j < m → P.lower.get_verticals.getD j 0 ≤ k := by
  intro j hj
  have h_lower_verticals_le_k :
    ∀ (steps : List Bool) (x : ℕ) (acc : List ℕ),
      (∀ y ∈ acc, y ≤ x) →
        ∀ (j : ℕ), (PolyominoPath.get_verticals.aux x acc steps).getD j 0 ≤ x + steps.count false := by
    intros steps x acc hacc j
    induction' steps with step steps ih generalizing x acc j <;>
      simp_all +decide [PolyominoPath.get_verticals.aux]
    · by_cases hj : j < acc.length <;> simp_all +decide
    · cases step <;> simp_all +decide [PolyominoPath.get_verticals.aux]
      grind
  simpa [P.lower.count_east] using h_lower_verticals_le_k P.lower.steps 0 [] (by norm_num) j

/-- The lower path verticals are all ≥ 1 (since lower starts with East).
-/
lemma lower_verticals_ge_one (P : Polyomino k m) [NeZero k] [NeZero m] :
    ∀ (j : ℕ), j < m → P.lower.get_verticals.getD j 0 ≥ 1 := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 :=
    Nat.pos_of_ne_zero
      (NeZero.ne m)
        -- Apply the lemma `lower_starts_east` to obtain that the lower path starts with an East step.
  have h_lower_start : P.lower.steps.head? = some false := by exact lower_starts_east P
  obtain ⟨l, hl⟩ : ∃ l : List Bool, P.lower.steps = false :: l := by
    cases h : P.lower.steps <;> aesop
  unfold PolyominoPath.get_verticals
  simp_all +decide [PolyominoPath.get_verticals.aux]
  have h_verticals_ge_one :
    ∀ (l : List Bool) (x : ℕ) (acc : List ℕ),
      x ≥ 1 →
        (∀ y ∈ acc, y ≥ 1) →
          (∀ j < (PolyominoPath.get_verticals.aux x acc l).length,
            (PolyominoPath.get_verticals.aux x acc l).getD j 0 ≥ 1) := by
    intros l x acc hx hacc j hj
    induction' l with b l ih generalizing x acc j <;>
      simp_all +decide [PolyominoPath.get_verticals.aux]
    cases b <;> simp_all +decide [PolyominoPath.get_verticals.aux]
  have h_length :
    ∀ (l : List Bool) (x : ℕ) (acc : List ℕ),
      (PolyominoPath.get_verticals.aux x acc l).length = acc.length + l.count true := by
    intros l x acc
    induction' l with b l ih generalizing x acc <;>
      simp_all +decide [PolyominoPath.get_verticals.aux]
    cases b <;> simp_all +decide [PolyominoPath.get_verticals.aux]
    ring
  have := P.lower.count_north
  aesop

/-! ### Fuel independence for the bounce loop -/

/-- At each non-fixpoint step of the bounce loop with x ≥ 1, y ≥ 1,
    and the given monotonicity/bounds conditions, `next_x + next_y > x + y`.
-/
private lemma bounceLoop_progress (km kn : ℕ) (u_heights l_verticals : List ℕ) (x y : ℕ)
    (hv_pos : ∀ j, j < kn → l_verticals.getD j 0 ≥ 1)
    (hh_max : ∀ i, i < km → u_heights.getD i 0 ≤ kn)
    (hv_max : ∀ j, j < kn → l_verticals.getD j 0 ≤ km)
    (hmono_h : ∀ i j, i ≤ j → j < km → u_heights.getD i 0 ≤ u_heights.getD j 0)
    (hmono_v : ∀ i j, i ≤ j → j < kn → l_verticals.getD i 0 ≤ l_verticals.getD j 0) (hx_le : x ≤ km)
    (hy_le : y ≤ kn) (hx_pos : x ≥ 1) (hy_pos : y ≥ 1) (hxy : u_heights.getD (x - 1) 0 ≥ y)
    (hyx : l_verticals.getD (y - 1) 0 ≥ x) :
    let next_y := if x > 0 ∧ x - 1 < km then u_heights.getD (x - 1) 0 else y
    let next_x := if next_y > 0 ∧ next_y - 1 < kn then l_verticals.getD (next_y - 1) 0 else x
    (next_x = x ∧ next_y = y) ∨
      (next_x + next_y > x + y ∧
        next_x ≤ km ∧
          next_y ≤ kn ∧
            next_x ≥ 1 ∧
              next_y ≥ 1 ∧
                (next_x > 0 → next_x - 1 < km → u_heights.getD (next_x - 1) 0 ≥ next_y) ∧
                  (next_y > 0 → next_y - 1 < kn → l_verticals.getD (next_y - 1) 0 ≥ next_x)) := by
  by_cases h : x > 0 ∧ x - 1 < km <;> by_cases h' : y > 0 ∧ y - 1 < kn <;>
    simp +decide [h, h'] at hxy hyx ⊢
  · grind
  · omega
  · grind

set_option maxHeartbeats 400000 in
/-- Fuel independence for the bounce loop, restricted to x ≥ 1 and y ≥ 1.
    Under monotonicity and bounds conditions, adding extra fuel
    does not change the result.
-/
lemma bounceLoop_fuel_indep (km kn : ℕ) (u_heights l_verticals : List ℕ) (x y ki acc fuel extra : ℕ)
    (hlen_v : l_verticals.length = kn) (hv_pos : ∀ j, j < kn → l_verticals.getD j 0 ≥ 1)
    (hh_max : ∀ i, i < km → u_heights.getD i 0 ≤ kn)
    (hv_max : ∀ j, j < kn → l_verticals.getD j 0 ≤ km)
    (hmono_h : ∀ i j, i ≤ j → j < km → u_heights.getD i 0 ≤ u_heights.getD j 0)
    (hmono_v : ∀ i j, i ≤ j → j < kn → l_verticals.getD i 0 ≤ l_verticals.getD j 0) (hx_le : x ≤ km)
    (hy_le : y ≤ kn) (hx_pos : x ≥ 1) (hy_pos : y ≥ 1) (hxy : u_heights.getD (x - 1) 0 ≥ y)
    (hyx : l_verticals.getD (y - 1) 0 ≥ x) (hfuel : fuel ≥ km + kn - x - y) :
    bounceLoop km kn u_heights l_verticals x y ki acc (fuel + extra) =
      bounceLoop km kn u_heights l_verticals x y ki acc fuel := by
  revert x y ki acc fuel extra
  intro x y ki acc fuel extra hx_le hy_le hx_pos hy_pos hxy hyx hfuel
  induction' d : km + kn - x - y using Nat.strong_induction_on with d ih generalizing x y ki acc
    fuel extra
  rcases fuel with (_ | fuel)
  · unfold bounceLoop
    simp +decide [show x = km by omega, show y = kn by omega]
    cases extra <;> rfl
  · unfold bounceLoop
    cases extra <;> simp +decide [Nat.succ_add]
    split_ifs <;> try linarith
    · have :=
        bounceLoop_progress km kn u_heights l_verticals x y hv_pos hh_max hv_max hmono_h hmono_v
          hx_le hy_le hx_pos hy_pos hxy hyx
      grind +splitImp
    · grind
    · grind
    · bv_omega

/-! ### Bounce preservation (main lemma) -/

/-- The raw bounce increases by exactly 1 under the growth embedding.

Helper: unfold LHS one step and apply bounceLoop_shift.
-/
private lemma growEmbed_bounce'_lhs (P : Polyomino k m) [NeZero k] [NeZero m] :
    let heights := P.upper.get_heights
    let verticals := P.lower.get_verticals
    let ny := heights.getD 0 0
    let nx := verticals.getD (ny - 1) 0
    bounceLoop k (m + 1) (heights.map (· + 1)) (1 :: verticals) 1 0 1 0 (k + m + 3) =
      bounceLoop k m heights verticals nx ny 2 (ny + nx) (k + m + 2) := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  nontriviality
  have := upper_heights_ge_one P 0 hk
  have := PolyominoPath.get_heights_le P.upper 0 hk
  have := lower_verticals_ge_one P (P.upper.get_heights.getD 0 0 - 1)
  have := lower_verticals_le_km P (P.upper.get_heights.getD 0 0 - 1)
  simp_all +decide
  rw [bounceLoop]
  split_ifs <;> simp_all +decide
  cases h : P.upper.get_heights[0]? <;> simp_all +decide
  cases ‹ℕ› <;> simp_all +decide
  convert bounceLoop_shift k m P.upper.get_heights P.lower.get_verticals
        (P.lower.get_verticals[‹_›]?.getD 0) (‹_› + 1) 2
        (‹_› + 1 + P.lower.get_verticals[‹_›]?.getD 0) (k + m + 2) _ _ _ _ _ using
      1 <;>
    norm_num [Nat.succ_eq_add_one]
  any_goals omega
  · exact ⟨fun h ↦ fun _ _ ↦ h, fun h ↦
        h (PolyominoPath.get_heights_length P.upper) (PolyominoPath.get_verticals_length P.lower)⟩
  · exact fun i hi ↦ upper_heights_ge_one P i hi
  · exact fun j hj ↦ lower_verticals_ge_one P j hj
  · exact fun j hj ↦ lower_verticals_le_km P j hj

/-- Helper: unfold RHS one step.
-/
private lemma growEmbed_bounce'_rhs (P : Polyomino k m) [NeZero k] [NeZero m] :
    let heights := P.upper.get_heights
    let verticals := P.lower.get_verticals
    let ny := heights.getD 0 0
    let nx := verticals.getD (ny - 1) 0
    bounceLoop k m heights verticals 1 0 1 0 (k + m + 2) =
      bounceLoop k m heights verticals nx ny 2 (ny + nx - 1) (k + m + 1) := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold bounceLoop
  have h_next_y : P.upper.get_heights.getD 0 0 ≥ 1 := by
    exact upper_heights_ge_one P 0 (by linarith)
  have h_next_x : P.lower.get_verticals.getD (P.upper.get_heights.getD 0 0 - 1) 0 ≥ 1 := by
    apply lower_verticals_ge_one P
    exact Nat.lt_of_lt_of_le (Nat.sub_lt h_next_y zero_lt_one)
        (PolyominoPath.get_heights_le P.upper 0 hk)
  have h_next_y_le_m : P.upper.get_heights.getD 0 0 ≤ m := by
    exact PolyominoPath.get_heights_le P.upper 0 hk
  have h_next_x_le_k : P.lower.get_verticals.getD (P.upper.get_heights.getD 0 0 - 1) 0 ≤ k := by
    apply lower_verticals_le_km
    exact lt_of_lt_of_le (Nat.pred_lt (ne_bot_of_gt h_next_y)) h_next_y_le_m
  simp +zetaDelta at *
  split_ifs <;> try omega
  · unfold bounceLoop
    simp +decide [*]
    rw [Nat.add_sub_assoc h_next_x]
  · unfold bounceLoop
    split_ifs <;> try omega
    grind +qlia
  · rw [bounceLoop]
    grind
  · rw [bounceLoop]
    grind +splitIndPred

lemma growEmbed_bounce'_succ (P : Polyomino k m) [NeZero k] [NeZero m] :
    (growEmbed P).bounce' = P.bounce' + 1 := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  set heights := P.upper.get_heights with heights_def
  set verticals := P.lower.get_verticals with verticals_def
  set ny := heights.getD 0 0 with ny_def
  set nx := verticals.getD (ny - 1) 0 with nx_def
  have hny_pos : ny ≥ 1 := upper_heights_ge_one P 0 (by omega)
  have hny_le : ny ≤ m := PolyominoPath.get_heights_le P.upper 0 (by omega)
  have hnx_pos : nx ≥ 1 := lower_verticals_ge_one P (ny - 1) (by omega)
  have hnx_le : nx ≤ k := lower_verticals_le_km P (ny - 1) (by omega)
  have hlen_h : heights.length = k := PolyominoPath.get_heights_length P.upper
  have hlen_v : verticals.length = m := PolyominoPath.get_verticals_length P.lower
  rw [bounce'_eq_bounceLoop (growEmbed P)]
  rw [bounce'_eq_bounceLoop P]
    -- Rewrite grown polyomino's heights and verticals
  show
    bounceLoop k (m + 1) (growPath P.upper).get_heights
        (growPathInsert P.lower (lower_starts_east P)).get_verticals 1 0 1 0 (k + (m + 1) + 2) =
      bounceLoop k m heights verticals 1 0 1 0 (k + m + 2) + 1
  rw [get_heights_growPath, get_verticals_growPathInsert]
  show
    bounceLoop k (m + 1) (heights.map (· + 1)) (1 :: verticals) 1 0 1 0 (k + m + 3) =
      bounceLoop k m heights verticals 1 0 1 0 (k + m + 2) +
        1
          -- Apply the unfolding lemmas
  rw [growEmbed_bounce'_lhs P, growEmbed_bounce'_rhs P]
    -- Goal: bounceLoop k m heights verticals nx ny 2 (ny + nx) (k + m + 2) =
      --       bounceLoop k m heights verticals nx ny 2 (ny + nx - 1) (k + m + 1) + 1
      -- Use acc_add: LHS = BL(...0...(k+m+2)) + (ny + nx)
      -- Use acc_add: RHS+1 = BL(...0...(k+m+1)) + (ny + nx - 1) + 1 = BL(...0...(k+m+1)) + (ny + nx)
      -- Use fuel_indep: BL(...0...(k+m+2)) = BL(...0...(k+m+1))
  conv_lhs => rw [show ny + nx = 0 + (ny + nx) from by omega, bounceLoop_acc_add]
  conv_rhs =>
    rw [show ny + nx - 1 = 0 + (ny + nx - 1) from by omega, bounceLoop_acc_add]
      -- Now: BL 0 (k+m+2) + (ny+nx) = BL 0 (k+m+1) + (ny+nx-1) + 1
  have hfuel_eq :
    bounceLoop k m heights verticals nx ny 2 0 (k + m + 2) =
      bounceLoop k m heights verticals nx ny 2 0 (k + m + 1) := by
    have : k + m + 2 = (k + m + 1) + 1 := by omega
    rw [this]
    exact bounceLoop_fuel_indep k m heights verticals nx ny 2 0 (k + m + 1) 1 hlen_v
        (lower_verticals_ge_one P) (fun i hi ↦ PolyominoPath.get_heights_le P.upper i hi)
        (lower_verticals_le_km P) (PolyominoPath.get_heights_mono P.upper)
        (PolyominoPath.get_verticals_mono P.lower) hnx_le hny_le hnx_pos hny_pos
        (by -- heights.getD (nx - 1) 0 ≥ ny
          exact PolyominoPath.get_heights_mono P.upper 0 (nx - 1) (by omega) (by omega))
        (by -- verticals.getD (ny - 1) 0 ≥ nx; this is nx ≥ nx
          omega)
        (by omega)
  simp only [heights_def, verticals_def, ny_def, nx_def] at hfuel_eq hny_pos hnx_pos ⊢
  rw [hfuel_eq]
  omega

/-- The growth embedding preserves normalized bounce. -/
theorem growEmbed_bounce (P : Polyomino k m) [NeZero k] [NeZero m] :
    (growEmbed P).bounce = P.bounce := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [bounce]
  rw [growEmbed_bounce'_succ P]
  omega

/-! ### Coefficientwise monotonicity -/

/-- **Incremental Narayana positivity** (coefficientwise monotonicity).

    For all fixed `k ≥ 1`, all `m ≥ 1`, and all exponent pairs `(a, b)`,
    the coefficient of `q^a t^b` in `N_{m,k}(q,t)` is at most the
    coefficient of `q^a t^b` in `N_{m+1,k}(q,t)`.

    This is equivalent to the statement that
    `N_{m+1,k}(q,t) - N_{m-1,k}(q,t)` has nonneg coefficients. -/
theorem incrementalNarayanaPositive (k m a b : ℕ) [NeZero k] [NeZero m] :
    narayanaCoeff k m a b ≤ narayanaCoeff k (m + 1) a b := by
  have hk : k > 0 := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  unfold narayanaCoeff
  let s := Finset.univ.filter (fun P : Polyomino k m ↦ P.area = a ∧ P.bounce = b)
  let t := Finset.univ.filter (fun P : Polyomino k (m + 1) ↦ P.area = a ∧ P.bounce = b)
  show s.card ≤ t.card
  apply card_le_card_of_injOn (fun P ↦ growEmbed P)
  · intro P hP
    rw [mem_coe, Finset.mem_filter] at hP ⊢
    exact ⟨mem_univ _, growEmbed_area P ▸ hP.2.1, growEmbed_bounce P ▸ hP.2.2⟩
  · intro P _ Q _ hPQ
    exact growEmbed_injective hPQ

end

end Narayana
