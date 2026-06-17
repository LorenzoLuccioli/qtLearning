import Formalization.Poly.utils
import Formalization.Poly3.basic
import Mathlib.Tactic.IntervalCases

variable {n m : ℕ}

/-- Lemma stating that `areaUnder_list_aux` distributes over list append,
adjusting the y-coordinate. -/
lemma areaUnder_list_aux_append (y : ℕ) (l1 l2 : List Bool) :
    areaUnder_list_aux (l1 ++ l2) y =
      areaUnder_list_aux l2 (y + l1.count true) + areaUnder_list_aux l1 y := by
  induction' l1 with b l ih generalizing y <;> simp_all +arith +decide
  · rfl
  · cases b <;> simp_all +arith +decide [areaUnder_list_aux]

/-- Lemma stating that the area under a vertical segment (`replicate true`) is `0`. -/
lemma areaUnder_list_aux_replicate_true (y k : ℕ) :
    areaUnder_list_aux (List.replicate k true) y = 0 := by
  induction' k with k ih generalizing y <;> simp +arith +decide [*, List.replicate]
  · rfl
  · exact ih (y + 1)

/-- Lemma stating that the area under a path starting with an East step (`false`) adds `y`
to the area of the rest. -/
lemma areaUnder_list_aux_cons_false (y : ℕ) (l : List Bool) :
    areaUnder_list_aux (false :: l) y = y + areaUnder_list_aux l y := by aesop

/-- Lemma to simplify area calculation for a sequence of North steps followed by an East step. -/
lemma areaUnder_list_aux_step (y k : ℕ) (rest : List Bool) :
    areaUnder_list_aux (List.replicate k true ++ [false] ++ rest) y =
      y + k + areaUnder_list_aux rest (y + k) := by
  have h_split :
    ∀ y k rest,
      areaUnder_list_aux (List.replicate k true ++ rest) y = areaUnder_list_aux rest (y + k) := by
    intro y k rest
    induction k generalizing y rest <;> simp_all +arith +decide [List.replicate]
    expose_names
    exact h (y + 1) rest
  convert areaUnder_list_aux_append (y + k) [false] rest using 1
  aesop
  exact Nat.add_comm (y + k) (areaUnder_list_aux rest (y + k))

/-- Lemma stating the area under the upper path is `u1 + u2 + n`, using the helper lemmas. -/
lemma Poly3.upper_area_eq (p : Poly3 n) : p.upper_path.areaUnder = p.u1 + p.u2 + n := by
  -- Apply the areaUnder_list_aux_step lemma to the upper path's steps.
  have h_upper_area :
    areaUnder_list_aux
        (List.replicate p.u1 true ++ [false] ++ List.replicate (p.u2 - p.u1) true ++ [false] ++
            List.replicate (n - p.u2) true ++
          [false])
        0 =
      p.u1 + p.u2 + n := by
    have h_upper_area :
      ∀ y k l,
        areaUnder_list_aux (List.replicate k true ++ [false] ++ l) y =
          y + k + areaUnder_list_aux l (y + k) :=
      fun y k l ↦ areaUnder_list_aux_step y k l
    simp_all +arith +decide [areaUnder_list_aux]
    linarith [Nat.sub_add_cancel (show p.u1 ≤ p.u2 from p.u_sorted),
      Nat.sub_add_cancel (show p.u2 ≤ n from p.u2_le_n)]
  convert h_upper_area using 1
  have h_areaUnder_list_aux_eq_aux :
    ∀ (y : ℕ) (l : List Bool), areaUnder_list_aux l y = PolyominoPath.areaUnder.aux y l := by
    intros y l
    induction' l with b l ih generalizing y <;> simp +decide [*, PolyominoPath.areaUnder.aux]
    · rfl
    · cases b <;> simp +decide [*, areaUnder_list_aux]
  exact h_areaUnder_list_aux_eq_aux _ _ ▸ rfl

/-- Lemma stating the area under the lower path is `l1 + l2`. -/
lemma Poly3.lower_area_eq (p : Poly3 n) : p.lower_path.areaUnder = p.l1 + p.l2 := by
  convert areaUnder_list_aux_step 0 p.l1
      (List.replicate (p.l2 - p.l1) true ++ [false] ++ List.replicate (n - p.l2) true) using 1
  · unfold Poly3.lower_path Poly3.lower_steps
    simp +arith +decide [PolyominoPath.areaUnder]
    convert areaUnder_list_aux_cons_false 0
        (List.replicate p.l1 true ++
          false ::
            (List.replicate (p.l2 - p.l1) true ++ false :: List.replicate (n - p.l2) true)) using 1
    · have (y : ℕ) (l : List Bool) : PolyominoPath.areaUnder.aux y l = areaUnder_list_aux l y := by
        induction l generalizing y with
        | nil => rfl
        | cons b l ih =>
          unfold PolyominoPath.areaUnder.aux areaUnder_list_aux
          simp_rw [ih]
      rw [this]
    · exact Eq.symm
          (Nat.zero_add
            (areaUnder_list_aux
              (List.replicate p.l1 true ++
                false ::
                  (List.replicate (p.l2 - p.l1) true ++ false :: List.replicate (n - p.l2) true))
              0))
  · rw [areaUnder_list_aux_step]
    simp +arith +decide
    rw [areaUnder_list_aux_replicate_true]
    simp +arith +decide [add_tsub_cancel_of_le (show p.l1 ≤ p.l2 from p.l_sorted)]

/-- Helper function `vertices_aux` and lemma relating it to `PolyominoPath.vertices`. -/
def vertices_aux (x y : ℕ) : List Bool → List (ℕ × ℕ)
  | [] => [(x, y)]
  | b :: bs => (x, y) :: vertices_aux (if b then x else x + 1) (if b then y + 1 else y) bs

lemma vertices_eq_vertices_aux (p : PolyominoPath m n) : p.vertices = vertices_aux 0 0 p.steps := by
  -- By definition of `vertices`, we have `p.vertices = vertices_aux 0 0 p.steps`.
  simp [PolyominoPath.vertices]
  congr!
  funext y x l
  induction' l with l_ih generalizing y x
  aesop
  cases l_ih <;> simp_all +decide [PolyominoPath.vertices.aux, vertices_aux]

/-- Lemma stating that `vertices_aux` distributes over list append, adjusting coordinates. -/
lemma vertices_aux_append (x y : ℕ) (l1 l2 : List Bool) :
    vertices_aux x y (l1 ++ l2) =
      (vertices_aux x y l1).dropLast ++ vertices_aux (x + l1.count false) (y + l1.count true) l2 := by
  -- We'll use induction on the length of `l1`.
  induction' l1 with l1_head l1_tail ih generalizing x y
  · rfl
  · cases l1_head <;> simp_all
    · -- By definition of `vertices_aux`, we can split the list into two parts and apply the induction hypothesis.
      have h_split :
        ∀ (x y : ℕ) (l : List Bool),
          vertices_aux x y (false :: l) = (x, y) :: vertices_aux (x + 1) y l :=
        by exact fun x y l ↦ rfl
      cases ‹List Bool› <;> simp_all +decide [add_comm, add_left_comm]
      · cases h : vertices_aux (x + 1) y l2 <;> aesop
      · exact rfl
    · convert congr_arg (fun t ↦ (x, y) :: t) (ih _ _) using 1
      rw [show vertices_aux x y (true :: l1_tail) = (x, y) :: vertices_aux x (y + 1) l1_tail from
          rfl]
      simp +decide [add_assoc]
      cases h : vertices_aux x (y + 1) l1_tail <;> simp_all [add_comm]
      induction l1_tail <;> simp_all +decide [vertices_aux]

/-- Lemma stating that `vertices_aux` on a vertical segment produces a list of
  vertices with increasing y-coordinates. -/
lemma vertices_aux_replicate_true (x y k : ℕ) :
    vertices_aux x y (List.replicate k true) = (List.range (k + 1)).map (fun i ↦ (x, y + i)) := by
  induction' k with k ih generalizing x y <;> simp_all +decide [List.replicate]
  · rfl
  · convert congr_arg (fun l ↦ (x, y) :: l) (ih x (y + 1)) using 1
    simp +arith +decide [List.range_succ_eq_map]

/-- Lemma stating that `vertices_aux` on a path starting with an East step
  produces the current vertex and then recurses with incremented x-coordinate. -/
lemma vertices_aux_cons_false (x y : ℕ) (l : List Bool) :
    vertices_aux x y (false :: l) = (x, y) :: vertices_aux (x + 1) y l :=
  rfl

/-- Definitions of the expected vertices for the upper and lower paths of a `Poly3` polyomino. -/
def Poly3.expected_upper_vertices (p : Poly3 n) : List (ℕ × ℕ) :=
  (List.range (p.u1 + 1)).map (fun y ↦ (0, y)) ++
        (List.range (p.u2 - p.u1 + 1)).map (fun y ↦ (1, p.u1 + y)) ++
      (List.range (n - p.u2 + 1)).map (fun y ↦ (2, p.u2 + y)) ++
    [(3, n)]

def Poly3.expected_lower_vertices (p : Poly3 n) : List (ℕ × ℕ) :=
  [(0, 0)] ++ (List.range (p.l1 + 1)).map (fun y ↦ (1, y)) ++
      (List.range (p.l2 - p.l1 + 1)).map (fun y ↦ (2, p.l1 + y)) ++
    (List.range (n - p.l2 + 1)).map (fun y ↦ (3, p.l2 + y))

/-- Lemma stating that the vertices of the upper path match the expected vertices.
-/
lemma Poly3.upper_vertices_eq (p : Poly3 n) : p.upper_path.vertices = p.expected_upper_vertices := by
  unfold Poly3.upper_path Poly3.upper_steps
  simp +decide [vertices_eq_vertices_aux, vertices_aux_append, vertices_aux_replicate_true]
  simp +decide [vertices_aux_cons_false, vertices_aux_append, vertices_aux_replicate_true,
    List.count_replicate]
  unfold Poly3.expected_upper_vertices
  simp +decide [List.range_succ]
  rw [Nat.add_sub_of_le p.u_sorted]
  rw [Nat.add_sub_of_le p.u2_le_n]
  rfl

/-- Lemma stating that the vertices of the lower path match the expected vertices.
-/
lemma Poly3.lower_vertices_eq (p : Poly3 n) : p.lower_path.vertices = p.expected_lower_vertices := by
  -- Unfold `lower_path`.
  rw [vertices_eq_vertices_aux]
  unfold Poly3.lower_path Poly3.lower_steps Poly3.expected_lower_vertices
  simp +arith +decide [vertices_aux_cons_false, vertices_aux_append, vertices_aux_replicate_true]
  simp +arith +decide [List.count_replicate, List.range_succ]
  exact ⟨fun a ha ↦ add_tsub_cancel_of_le p.l_sorted, add_tsub_cancel_of_le p.l_sorted⟩

/-- Lemma stating that the area under the lower path is ≤ the area under the
  upper path. -/
lemma Poly3.area_inequality (p : Poly3 n) : p.l1 + p.l2 ≤ p.u1 + p.u2 + n := by
  have h1 : p.l1 < p.u1 := p.l1_lt_u1
  have h2 : p.l2 < p.u2 := p.l2_lt_u2
  linarith

set_option maxHeartbeats 200000

/-- Lemma stating that the upper and lower paths of a `Poly3` touch only at
  `(0, 0)` and `(3, n)`.
-/
lemma Poly3.touch_only_at_ends (p : Poly3 n) :
    p.upper_path.vertices ∩ p.lower_path.vertices = [(0, 0), (3, n)] := by
  rw [Poly3.upper_vertices_eq, Poly3.lower_vertices_eq]
  have := p.l1_lt_u1
  have := p.l2_lt_u2
  have := p.u_sorted
  have := p.l_sorted
  have := p.u2_le_n
  simp_all +decide [Poly3.expected_upper_vertices, Poly3.expected_lower_vertices]
  simp +decide [List.inter_def, List.range_succ_eq_map]
  rw [List.filter_eq_nil_iff.mpr] <;> norm_num
  rw [List.filter_cons]
  simp +decide [List.filter_append]
  rw [if_neg]
  · rw [List.filter_eq_nil_iff.mpr] <;> norm_num
    · rw [List.filter_cons]
      simp +decide [List.filter_append]
      rw [if_neg]
      · rw [List.filter_eq_nil_iff.mpr] <;> norm_num
        · exact or_iff_not_imp_left.2 fun h ↦ ⟨n - p.l2 - 1, by omega, by omega⟩
        · grind
      · omega
    · intros
      omega
  · omega

/-- **Backward Direction**: construction of a `Polyomino` from a `Poly3` object. -/
def Poly3.toPolyomino (p : Poly3 n) : Polyomino 3 n :=
  { upper := p.upper_path
    lower := p.lower_path
    touch_only_at_ends := p.touch_only_at_ends
    upper_above_lower := by
      rw [Poly3.upper_area_eq, Poly3.lower_area_eq]
      exact p.area_inequality }

/-- Helper function to extract the heights of East steps, and a lemma stating its
  length is the number of East steps. -/
def get_east_step_heights (steps : List Bool) : List ℕ :=
  let rec aux (h : ℕ) (acc : List ℕ) : List Bool → List ℕ
    | [] => acc.reverse
    | true :: bs => aux (h + 1) acc bs
    | false :: bs => aux h (h :: acc) bs
  aux 0 [] steps

lemma get_east_step_heights_length (steps : List Bool) :
    (get_east_step_heights steps).length = steps.count false := by
  simp_all +decide [get_east_step_heights]
    -- By definition of `get_east_step_heights.aux`, when the current step is
        -- `true`, the length of the list remains the same as when the step is
        -- `false`.
  have h_aux_true :
    get_east_step_heights.aux 0 [] (true :: steps) = get_east_step_heights.aux 1 [] steps := by
    exact rfl
  have h_aux_false :
    ∀ (x : ℕ) (acc : List ℕ) (steps : List Bool),
      (get_east_step_heights.aux x acc steps).length = acc.length + List.count false steps := by
    intros x acc steps
    induction' steps with step steps ih generalizing x acc <;>
      simp_all +arith +decide [get_east_step_heights.aux]
    cases step <;> simp_all +arith +decide [get_east_step_heights.aux]
  aesop

/-- Lemma stating that `get_east_step_heights` returns a sorted list.
-/
lemma get_east_step_heights_sorted (steps : List Bool) :
    List.Pairwise (· ≤ ·) (get_east_step_heights steps) := by
  have := @vertices_aux_append
  contrapose! this
  refine' ⟨0, 0, [true, false], [true, false], _⟩
  simp +decide
  exact this <| by
      convert List.pairwise_reverse.mpr _
      exact List.reverse_eq_iff.mp rfl
      have h_sorted :
        ∀ (h : ℕ) (acc : List ℕ) (steps : List Bool),
          List.Pairwise (· ≥ ·) acc →
            (∀ x ∈ acc, x ≤ h) →
              List.Pairwise (· ≥ ·) (get_east_step_heights.aux h acc steps).reverse := by
        intros h acc steps hacc hle
        induction' steps with b bs ih generalizing h acc <;>
          simp_all +decide [get_east_step_heights.aux]
        cases b <;> simp_all +decide [get_east_step_heights.aux]
        exact ih _ _ hacc fun x hx ↦ Nat.le_succ_of_le (hle x hx)
      exact h_sorted _ _ _ (by norm_num) (by norm_num)

/-- Definitions of height lists for `Polyomino` and lemmas stating their length
  is `3`. -/
def Polyomino.u_heights (P : Polyomino 3 n) : List ℕ :=
  get_east_step_heights P.upper.steps

def Polyomino.l_heights (P : Polyomino 3 n) : List ℕ :=
  get_east_step_heights P.lower.steps

lemma Polyomino.u_heights_length (P : Polyomino 3 n) : P.u_heights.length = 3 := by
  rw [Polyomino.u_heights, get_east_step_heights_length]
  exact P.upper.count_east

lemma Polyomino.l_heights_length (P : Polyomino 3 n) : P.l_heights.length = 3 := by
  rw [Polyomino.l_heights, get_east_step_heights_length]
  exact P.lower.count_east

/-- Lemmas stating that the height lists are sorted. -/
lemma Polyomino.u_heights_sorted (P : Polyomino 3 n) : List.Pairwise (· ≤ ·) P.u_heights :=
  get_east_step_heights_sorted P.upper.steps

lemma Polyomino.l_heights_sorted (P : Polyomino 3 n) : List.Pairwise (· ≤ ·) P.l_heights :=
  get_east_step_heights_sorted P.lower.steps

/-- Lemma stating that heights returned by `get_east_step_heights` are bounded by
  the total number of North steps. -/
lemma get_east_step_heights_le_count_true (steps : List Bool) :
    ∀ h ∈ get_east_step_heights steps, h ≤ steps.count true := by
  -- By definition of `get_east_step_heights.aux`, the heights of the east
      -- steps are exactly the positions where the east steps occur.
  have h_heights_eq_steps :
    ∀ (steps : List Bool) (h : ℕ) (acc : List ℕ),
      (∀ h' ∈ acc, h' ≤ h) →
        (∀ h'' ∈ get_east_step_heights.aux h acc steps, h'' ≤ h + (steps.count true)) := by
    intros steps h acc hacc h'' hh''
    induction' steps with step steps ih generalizing h acc <;> simp_all +decide [List.count_cons]
    · unfold get_east_step_heights.aux at hh''
      aesop
    · by_cases hstep : step = true <;> simp_all
      · exact le_trans (ih (h + 1) acc (fun x hx ↦ by linarith [hacc x hx]) hh'') (by linarith)
      · convert ih h (h :: acc) (by aesop) hh'' using 1
  specialize h_heights_eq_steps steps 0 []
  aesop

/-- Lemma: the last step is North iff `(m, n-1)` is a vertex.
-/
lemma PolyominoPath.mem_vertices_last_north (p : PolyominoPath m n) [NeZero n] :
    p.steps.getLast? = some true ↔ (m, n - 1) ∈ p.vertices := by
  have hn : n > 0 := Nat.pos_of_ne_zero (NeZero.ne n)
  revert p
  have h_vertices_eq :
    ∀ (steps : List Bool) (x y : ℕ),
      PolyominoPath.vertices.aux x y steps =
        (List.range (List.length steps + 1)).map
          (fun i ↦ (x + (List.take i steps).count false, y + (List.take i steps).count true)) := by
    intro steps x y
    induction' steps with b steps ih generalizing x y <;> simp_all +decide [List.range_succ_eq_map]
    · rfl
    · cases b <;> simp_all +decide [vertices.aux]
      · exact fun a ha ↦ by ring
      · exact fun a ha ↦ by ring
  generalize_proofs at *
  simp_all +decide [PolyominoPath.vertices]
  intro p
  constructor <;> intro h <;> rcases p with ⟨steps, h₁, h₂⟩
  simp_all +decide
  · use steps.length - 1
    rcases steps with (_ | ⟨_, _ | steps⟩) <;> simp_all +decide
    induction ‹List Bool› using List.reverseRecOn <;> simp_all +decide
    · cases ‹Bool› <;> simp_all +decide [List.count]
      cases ‹Bool› <;> simp_all +decide
      omega
    · grind
  · obtain ⟨a, ha₁, ha₂, ha₃⟩ := h
    have := List.take_append_drop a steps
    simp_all +decide
    have h_last_step : List.count false (List.drop a steps) = 0 := by
      have h_last_step :
        List.count false steps =
          List.count false (List.take a steps) + List.count false (List.drop a steps) :=
        by rw [← List.count_append, List.take_append_drop]
      generalize_proofs at *
      linarith [Nat.sub_add_cancel hn]
    generalize_proofs at *
    have h_last_step :
      ∀ {l : List Bool}, List.count false l = 0 → l ≠ [] → l.getLast? = some true := by grind
    generalize_proofs at *
    grind +suggestions

/-- Definitions of `u1`, `u2`, `l1`, `l2` for `Polyomino`. -/
def Polyomino.u1 (P : Polyomino 3 n) : ℕ :=
  P.u_heights.getD 0 0
def Polyomino.u2 (P : Polyomino 3 n) : ℕ :=
  P.u_heights.getD 1 0
def Polyomino.l1 (P : Polyomino 3 n) : ℕ :=
  P.l_heights.getD 1 0
def Polyomino.l2 (P : Polyomino 3 n) : ℕ :=
  P.l_heights.getD 2 0

/-- Lemma stating `u1 ≤ u2` for `Polyomino`. -/
lemma Polyomino.u1_le_u2 (P : Polyomino 3 n) : P.u1 ≤ P.u2 := by
  unfold Polyomino.u1 Polyomino.u2
  have h_u_heights_sorted : List.Pairwise (· ≤ ·) P.u_heights := by exact P.u_heights_sorted
  rcases x : P.u_heights with (_ | ⟨a, _ | ⟨b, _ | c⟩⟩) <;> simp_all +decide [List.pairwise_cons]
  have := P.u_heights_length
  aesop

/-- Lemma stating `l1 ≤ l2` for `Polyomino`.
-/
lemma Polyomino.l1_le_l2 (P : Polyomino 3 n) : P.l1 ≤ P.l2 := by
  have := P.l_heights_sorted
  rcases n : P.l_heights with (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | n⟩⟩⟩) <;>
    simp_all +decide [List.pairwise_cons]
  · have := P.l_heights_length
    aesop
  · have := P.l_heights_length
    aesop
  · exact absurd (P.l_heights_length) (by simp +decide [n])
  · unfold Polyomino.l1 Polyomino.l2
    aesop
  · exact absurd (P.l_heights_length) (by simp +arith +decide [n])

/-- Lemma: if the path starts with `k` North steps and then an East step, the
  first East step height is `k`.
-/
lemma get_east_step_heights_prefix_true (k : ℕ) (rest : List Bool) :
    (get_east_step_heights (List.replicate k true ++ [false] ++ rest)).head? = some k := by
  induction' k with k ih generalizing rest <;> simp_all +decide [get_east_step_heights]
  · -- By definition of `get_east_step_heights.aux`, when the list is `false :: rest`, the first element is `0`.
    simp [get_east_step_heights.aux]
    have h_ind :
      ∀ (h : ℕ) (acc : List ℕ) (rest : List Bool),
        acc ≠ [] → (get_east_step_heights.aux h acc rest).head? = acc.reverse.head? := by
      intros h acc rest hacc_nonempty
      induction' rest with b rest ih generalizing h acc
      · cases acc <;> trivial
      · cases b <;> simp_all +decide [get_east_step_heights.aux]
        cases acc <;> aesop
    aesop
  · simp_all +decide [List.replicate]
      -- By definition of `get_east_step_heights.aux`, we can split the list into the initial `k` true steps and the rest.
    have h_split :
      ∀ (h : ℕ) (acc : List ℕ) (l : List Bool),
        get_east_step_heights.aux h acc l =
          acc.reverse ++ (get_east_step_heights.aux 0 [] l).map (· + h) := by
      intros h acc l
      induction' l with b l ih generalizing h acc
      · simp [get_east_step_heights.aux]
      · cases b <;> simp +decide [get_east_step_heights.aux]
        · grind
        · convert ih (h + 1) acc using 1
          rw [show
              get_east_step_heights.aux 1 [] l =
                List.map (fun x ↦ x + 1) (get_east_step_heights.aux 0 [] l)
              from ?_]
          · simp +decide [List.map_map]
            exact fun _ _ ↦ add_comm _ _
          · convert ih 1 [] using 1
    convert congr_arg (fun x ↦ x.map (· + 1)) (ih rest) using 1
    rw [h_split]
    simp +decide [get_east_step_heights.aux]
    rw [h_split]
    simp +decide

/-- Lemma: if the first East step height is `u1`, then the path starts with `u1`
  North steps followed by an East step.
-/
lemma exists_prefix_of_get_east_step_heights_0 (steps : List Bool) (u1 : ℕ) :
    (get_east_step_heights steps)[0]? = some u1 →
      ∃ rest, steps = List.replicate u1 true ++ [false] ++ rest := by
  induction' steps with b steps ih generalizing u1
  · tauto
  · cases b <;> simp_all +decide [get_east_step_heights]
    · cases u1 <;> simp_all +decide [get_east_step_heights.aux]
      have h_ind :
        ∀ (steps : List Bool) (h : ℕ) (acc : List ℕ),
          acc ≠ [] → (get_east_step_heights.aux h acc steps)[0]? = acc.getLast? := by
        intros steps h acc hacc
        induction' steps with b steps ih generalizing h acc <;>
          simp_all +decide [get_east_step_heights.aux]
        · grind
        · cases b <;> simp_all +decide [get_east_step_heights.aux]
          cases acc <;> trivial
      aesop
    · simp_all +decide [get_east_step_heights.aux]
        -- By definition of `get_east_step_heights.aux`, the first element of the list is the height of the first East step.
      have h_aux :
        ∀ (h : ℕ) (acc : List ℕ) (steps : List Bool),
          get_east_step_heights.aux h acc steps =
            acc.reverse ++ (get_east_step_heights steps).map (fun x ↦ x + h) := by
        intros h acc steps
        exact (by
            induction' steps with b steps ih generalizing h acc
            · simp [get_east_step_heights.aux, get_east_step_heights]
            · cases b <;> simp +decide [*, get_east_step_heights]
              · simp +decide [get_east_step_heights.aux, ih]
              · simp +decide [get_east_step_heights.aux, ih]
                exact fun _ _ ↦ add_comm _ _)
      rcases u1 with (_ | u1) <;> simp_all +decide [List.replicate]

/-- Lemma: `(1, u1)` is in the upper vertices. -/
lemma Polyomino.mem_upper_vertices_u1 (P : Polyomino 3 n) : (1, P.u1) ∈ P.upper.vertices := by
  obtain ⟨rest, hrest⟩ :
    ∃ rest, P.upper.steps = List.replicate (P.u_heights.getD 0 0) true ++ [false] ++ rest := by
    apply exists_prefix_of_get_east_step_heights_0
    have h_sorted : List.Pairwise (· ≤ ·) P.u_heights := P.u_heights_sorted
    have h_upper_path_start :
      ∀ {l : List ℕ}, List.Pairwise (· ≤ ·) l → l.length = 3 → l[0]? = some (l.getD 0 0) := by
      intros l hl_sorted hl_length
      rcases l with (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | l⟩⟩⟩) <;> simp_all +decide
    exact h_upper_path_start h_sorted (P.u_heights_length)
  rw [vertices_eq_vertices_aux]
  rw [hrest, vertices_aux_append]
  unfold vertices_aux
  simp_all +decide [List.count_replicate]
  cases rest <;> aesop

/-- Lemma: if the first East step is at height `u1`, then `(1, u1)` is a vertex.
-/
lemma mem_vertices_of_first_east_step (steps : List Bool) (u1 : ℕ) :
    (get_east_step_heights steps)[0]? = some u1 → (1, u1) ∈ vertices_aux 0 0 steps := by
  revert steps
  intro steps h
  rcases exists_prefix_of_get_east_step_heights_0 steps u1 h with ⟨rest, rfl⟩
  simp +decide [vertices_aux_append, vertices_aux_replicate_true]
  simp +decide [vertices_aux_cons_false, List.count_replicate]
  induction' rest with b rest ih <;> simp_all +decide [vertices_aux]

/-- Lemma: the area under a path is the sum of its heights.
-/
lemma PolyominoPath.areaUnder_eq_sum_heights (p : PolyominoPath m n) :
    p.areaUnder = p.get_heights.sum := by
  unfold PolyominoPath.areaUnder PolyominoPath.get_heights
  have h_ind :
    ∀ (steps : List Bool) (y : ℕ) (acc : List ℕ),
      areaUnder.aux y steps = (get_heights.aux y acc steps).sum - acc.sum := by
    intros steps y acc
    rw [Nat.sub_eq_of_eq_add]
    induction' steps with step steps ih generalizing y acc <;>
      simp +arith +decide [*, areaUnder.aux, get_heights.aux]
    cases step <;> simp +arith +decide [*, get_heights.aux]
  grind +revert

/-- Lemmas stating that if a path starts with North/East, it contains `(0, 1)`
  or `(1, 0)` respectively. -/
lemma PolyominoPath.mem_vertices_cons_true (bs : List Bool) :
    (0, 1) ∈ vertices_aux 0 0 (true :: bs) := by
  induction' bs with b bs ih
  · decide +kernel
  · cases b <;> simp_all +decide [vertices_aux]

lemma PolyominoPath.mem_vertices_cons_false (bs : List Bool) :
    (1, 0) ∈ vertices_aux 0 0 (false :: bs) := by
  induction' bs with b bs ih <;> simp_all +decide [vertices_aux]

/-- Lemma: `areaUnder_list_aux y l = areaUnder_list_aux 0 l + y * count_false l`. -/
lemma areaUnder_list_aux_y_eq (y : ℕ) (l : List Bool) :
    areaUnder_list_aux l y = areaUnder_list_aux l 0 + y * l.count false := by
  induction' l with b l ih generalizing y
  · rfl
  · cases b <;> simp [*, add_comm]
    · rw [show areaUnder_list_aux (false :: l) y = y + areaUnder_list_aux l y from ?_,
        show areaUnder_list_aux (false :: l) 0 = 0 + areaUnder_list_aux l 0 from ?_]
      linarith [ih y]
      · exact rfl
      · exact rfl
    · have h_areaUnder_list_aux :
        ∀ (y : ℕ) (l : List Bool),
          areaUnder_list_aux (true :: l) y = areaUnder_list_aux l (y + 1) :=
        by exact fun y l ↦ rfl
      grind +ring

/-- The second height of the upper path is at most `n`. -/
lemma Polyomino.u2_le_n (P : Polyomino 3 n) : P.u2 ≤ n := by
  have h_u2_le_n : ∀ h ∈ P.u_heights, h ≤ n := by
    intro h hh
    have h_count : h ≤ P.upper.steps.count true := by
      exact get_east_step_heights_le_count_true P.upper.steps h hh
    have h_upper_count : P.upper.steps.count true = n := by exact P.upper.count_north.symm ▸ rfl
    linarith
  have h_u2_len : P.u_heights.length = 3 := by exact u_heights_length P
  have h_u2_eq : P.u2 = P.u_heights.getD 1 0 := by exact rfl
  generalize_proofs at *
  aesop

/-- The upper and lower paths of a `Polyomino` must start with different steps
  (one North, one East). -/
lemma Polyomino.starts_differ (P : Polyomino m n) [NeZero m] [NeZero n] :
    P.upper.steps.head? ≠ P.lower.steps.head? := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : n > 0 := Nat.pos_of_ne_zero (NeZero.ne n)
  by_contra h_contra
  by_cases h_north : P.upper.steps.head? = some true ∧ P.lower.steps.head? = some true
  · have h_contradiction : (0, 1) ∈ P.upper.vertices ∧ (0, 1) ∈ P.lower.vertices := by
      have h_contradiction :
        ∀ (steps : List Bool), steps.head? = some true → (0, 1) ∈ vertices_aux 0 0 steps := by
        intro steps h
        rcases steps with (_ | ⟨_, _ | steps⟩) <;> simp_all +decide
        expose_names
        exact PolyominoPath.mem_vertices_cons_true (steps :: tail)
      exact ⟨by simpa only [vertices_eq_vertices_aux] using h_contradiction _ h_north.1, by
          simpa only [vertices_eq_vertices_aux] using h_contradiction _ h_north.2⟩
    have := P.touch_only_at_ends
    simp_all
    replace this := congr_arg List.toFinset this
    rw [Finset.ext_iff] at this
    specialize this (0, 1)
    aesop
  · -- If both paths start with an East step, then (1, 0) is in both `upper.vertices` and `lower.vertices`.
    by_cases h_east : P.upper.steps.head? = some false ∧ P.lower.steps.head? = some false
    · have h_east_vertex : (1, 0) ∈ P.upper.vertices ∧ (1, 0) ∈ P.lower.vertices := by
        have h_east_vertex :
          ∀ (steps : List Bool), steps.head? = some false → (1, 0) ∈ vertices_aux 0 0 steps := by
          rintro (_ | ⟨_, _ | steps⟩) <;> simp_all +decide [vertices_aux]
        exact ⟨vertices_eq_vertices_aux P.upper ▸ h_east_vertex _ h_east.1,
            vertices_eq_vertices_aux P.lower ▸ h_east_vertex _ h_east.2⟩
      have := P.touch_only_at_ends
      rw [List.inter_def] at this
      simp_all
      replace this := congr_arg List.toFinset this
      rw [Finset.ext_iff] at this
      specialize this (1, 0)
      aesop
    · cases P_upper : P.upper.steps <;> cases P_lower : P.lower.steps <;> simp_all +decide
      have := P.upper.count_east
      have := P.lower.count_east
      simp_all +decide [List.count]

/-- The upper and lower paths of a `Polyomino` must end with different steps. -/
lemma Polyomino.ends_differ (P : Polyomino m n) [NeZero m] [NeZero n] :
    P.upper.steps.getLast? ≠ P.lower.steps.getLast? := by
  have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : n > 0 := Nat.pos_of_ne_zero (NeZero.ne n)
  by_contra h_contra
  by_cases h_last_true : P.upper.steps.getLast? = some true ∧ P.lower.steps.getLast? = some true
  · have h_last_vertex : (m, n - 1) ∈ P.upper.vertices ∧ (m, n - 1) ∈ P.lower.vertices := by
      haveI : NeZero n := ⟨by omega⟩
      exact ⟨by
          simpa [h_last_true] using
            PolyominoPath.mem_vertices_last_north P.upper |>.1 h_last_true.1, by
          simpa [h_last_true] using
            PolyominoPath.mem_vertices_last_north P.lower |>.1 h_last_true.2⟩
    have h_last_vertex_eq : (m, n - 1) = (0, 0) ∨ (m, n - 1) = (m, n) := by
      have := P.touch_only_at_ends
      simp_all
      replace this := congr_arg List.toFinset this
      rw [Finset.ext_iff] at this
      specialize this (m, n - 1)
      aesop
    grind
  · by_cases h_last_false :
      P.upper.steps.getLast? = some false ∧ P.lower.steps.getLast? = some false
    · -- If the last steps are both false, then both paths must end with the same step, contradicting the assumption that they touch only at the ends.
      have h_last_false_contradiction :
        (m - 1, n) ∈ P.upper.vertices ∧ (m - 1, n) ∈ P.lower.vertices := by
        have h_last_false_contradiction :
          ∀ {l : List Bool},
            l.getLast? = some false → (l.count false - 1, l.count true) ∈ vertices_aux 0 0 l := by
          intros l hl_last_false
          induction' l using List.reverseRecOn with l ih
          · contradiction
          · cases ih <;>
              simp_all +decide [List.count]
                -- By definition of `vertices_aux`, we can split the list into `l` and `[false]`.
            have h_split :
              vertices_aux 0 0 (l ++ [false]) =
                (vertices_aux 0 0 l).dropLast ++
                  vertices_aux (List.countP (fun x ↦ !x) l) (List.countP (fun x ↦ x) l) [false] := by
              convert vertices_aux_append 0 0 l [false] using 1
              simp +decide [List.count]
            simp_all +decide [vertices_aux]
        convert And.intro (h_last_false_contradiction h_last_false.1)
              (h_last_false_contradiction h_last_false.2) using
            1 <;>
          simp +decide [vertices_eq_vertices_aux]
        · have := P.upper.count_east
          have := P.upper.count_north
          aesop
        · have := P.lower.count_east
          have := P.lower.count_north
          aesop
      have := P.touch_only_at_ends
      simp_all
      replace this := congr_arg List.toFinset this
      rw [Finset.ext_iff] at this
      specialize this (m - 1, n)
      rcases m with (_ | _ | m) <;> rcases n with (_ | _ | n) <;> simp_all +decide
    · cases h : P.upper.steps.getLast? <;> cases h' : P.lower.steps.getLast? <;> simp_all +decide
      have := P.upper.count_east
      have := P.lower.count_east
      simp_all +decide

/-- `PolyominoPath.get_heights` is equivalent to `get_east_step_heights`. -/
lemma PolyominoPath.get_heights_eq_get_east_step_heights (p : PolyominoPath m n) :
    p.get_heights = get_east_step_heights p.steps := by
  -- By definition of `get_heights.aux`, we can rewrite it in terms of
      -- `get_east_step_heights.aux`.
  have h_aux :
    ∀ (h : ℕ) (acc : List ℕ) (steps : List Bool),
      get_heights.aux h acc steps = get_east_step_heights.aux h acc steps := by
    intros h acc steps
    induction' steps with b bs ih generalizing h acc
    all_goals generalize_proofs at *
    · rfl
    · cases b <;> simp +decide [*, get_heights.aux, get_east_step_heights.aux]
  exact h_aux _ _ _

/-- Intersection of upper and lower vertices is only at the ends. -/
lemma Polyomino.upper_vertices_subset_lower_imp_false (P : Polyomino 3 n) (v : ℕ × ℕ) :
    v ∈ P.upper.vertices → v ∈ P.lower.vertices → v = (0, 0) ∨ v = (3, n) := by
  have := P.touch_only_at_ends
  replace this := congr_arg List.toFinset this
  rw [Finset.ext_iff] at this
  specialize this v
  aesop


/-- Helper lemma for `get_east_step_heights` recursion. -/
lemma get_east_step_heights_aux_eq (h : ℕ) (acc : List ℕ) (steps : List Bool) :
    get_east_step_heights.aux h acc steps = acc.reverse ++ get_east_step_heights.aux h [] steps := by
  -- We'll use induction on the steps list to prove this.
  induction' steps with b bs ih generalizing h acc
  · simp [get_east_step_heights.aux]
  · cases b <;> simp +decide [get_east_step_heights.aux]
    · convert ih h (h :: acc) using 1
      simp +zetaDelta at *
      convert ih h [h] using 1
    · exact ih _ _

/-- Helper lemma for `get_east_step_heights` on East step. -/
lemma get_east_step_heights_cons_false (bs : List Bool) :
    get_east_step_heights (false :: bs) = 0 :: get_east_step_heights bs := by
  convert get_east_step_heights_aux_eq 0 [0] bs using 1

/-- Helper lemma for `get_east_step_heights` on North step. -/
lemma get_east_step_heights_cons_true (bs : List Bool) :
    get_east_step_heights (true :: bs) = (get_east_step_heights bs).map (· + 1) := by
  -- By definition of `aux`, we know that `aux 1 [] bs` is the list of heights
      -- for `bs` with each height incremented by 1.
  have h_aux :
    ∀ h bs,
      get_east_step_heights.aux (h + 1) [] bs =
        List.map (fun x ↦ x + 1) (get_east_step_heights.aux h [] bs) := by
    intro h bs
    induction' bs with b bs ih generalizing h
    · rfl
    · cases b <;> simp +arith +decide [*, get_east_step_heights.aux]
      ring_nf
        -- By definition of `get_east_step_heights.aux`, we can split the list
                -- into the first element and the rest.
      have h_split :
        ∀ (h : ℕ) (acc : List ℕ) (bs : List Bool),
          get_east_step_heights.aux h acc bs = acc.reverse ++ get_east_step_heights.aux h [] bs :=
        by exact fun h acc bs ↦ get_east_step_heights_aux_eq h acc bs
      grind
  convert h_aux 0 bs using 1

/-- If a path starts with a North step, all its East step heights are at least 1. -/
lemma get_east_step_heights_ge_one_of_starts_with_true (bs : List Bool) :
    ∀ h ∈ get_east_step_heights (true :: bs), h ≥ 1 := by
  intro h hh
  rw [get_east_step_heights_cons_true] at hh
  aesop

/-- If a path starts with an East step, the first East step height is 0. -/
lemma get_east_step_heights_head_eq_zero_of_starts_with_false (bs : List Bool) :
    (get_east_step_heights (false :: bs)).head? = some 0 := by
  rw [get_east_step_heights_cons_false]
  aesop

/-- For a `Polyomino` with width 3, the height `n` must be positive. -/
lemma Polyomino.n_pos (P : Polyomino 3 n) : n > 0 := by
  by_contra h_n_zero
  have h_vertices :
    P.upper.vertices = [(0, 0), (1, 0), (2, 0), (3, 0)] ∧
      P.lower.vertices = [(0, 0), (1, 0), (2, 0), (3, 0)] := by
    have h_vertices : ∀ (p : PolyominoPath 3 0), p.vertices = [(0, 0), (1, 0), (2, 0), (3, 0)] := by
      intro p
      have h_vertices : p.vertices = vertices_aux 0 0 p.steps := vertices_eq_vertices_aux p
      have := p.count_north
      have := p.count_east
      simp_all +decide [List.count]
      rcases p : p.steps with (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | p⟩⟩⟩) <;> simp_all +decide
    aesop
  have := P.touch_only_at_ends
  simp_all +decide

/-- Helper lemma: the start point of the `k`-th East step is in `vertices_aux`. -/
lemma get_east_step_heights_mem_vertices_aux (x y : ℕ) (steps : List Bool) (k : ℕ)
    (hk : k < (get_east_step_heights steps).length) :
    (x + k, y + (get_east_step_heights steps)[k]!) ∈ vertices_aux x y steps := by
  induction' steps with b bs ih generalizing x y k <;> simp_all +arith +decide
  · cases k <;> trivial
  · cases b <;>
      simp_all +arith +decide [get_east_step_heights_cons_false, get_east_step_heights_cons_true]
    · rcases k with (_ | k) <;> simp_all
      · exact List.mem_of_mem_head? rfl
      · exact List.mem_cons.mpr
            (Or.inr (by simpa [add_comm, add_left_comm, add_assoc] using ih (x + 1) y k (by grind)))
    · specialize ih x (y + 1) k hk
      simp_all +arith [vertices_aux]

/-- Helper lemma: the end point of the `k`-th East step is in `vertices_aux`. -/
lemma get_east_step_heights_mem_vertices_aux_end (x y : ℕ) (steps : List Bool) (k : ℕ)
    (hk : k < (get_east_step_heights steps).length) :
    (x + k + 1, y + (get_east_step_heights steps)[k]!) ∈ vertices_aux x y steps := by
  have h_ind :
    ∀ (x y : ℕ) (steps : List Bool) (k : ℕ),
      k < (get_east_step_heights steps).length →
        (x + k + 1, y + (get_east_step_heights steps)[k]!) ∈ vertices_aux x y steps := by
    intros x y steps k hk
    induction' steps with step steps ih generalizing x y k
    · cases k <;> trivial
    · cases step <;>
        simp_all +arith +decide [get_east_step_heights_cons_false, get_east_step_heights_cons_true]
      · rcases k with (_ | k) <;> simp_all +arith +decide [vertices_aux]
        · have h_ind : ∀ (x y : ℕ) (steps : List Bool), (x + 1, y) ∈ vertices_aux (x + 1) y steps := by
            intros x y steps
            induction' steps with step steps ih generalizing x y <;> simp_all +decide [vertices_aux]
          exact h_ind x y steps
        · convert ih (x + 1) y k (by linarith) using 1
          ring_nf
      · specialize ih x (y + 1) k hk
        simp_all +arith +decide [vertices_aux]
  exact h_ind x y steps k hk


/-- The start point of the `k`-th East step is a vertex of the path. -/
lemma PolyominoPath.mem_vertices_get_heights (p : PolyominoPath 3 n) (k : ℕ) (hk : k < 3) :
    (k, p.get_heights[k]!) ∈ p.vertices := by
  convert get_east_step_heights_mem_vertices_aux 0 0 p.steps k _ using 1
  · exact vertices_eq_vertices_aux p
  · rw [PolyominoPath.get_heights_eq_get_east_step_heights]
    grind
  · rw [← PolyominoPath.get_heights_eq_get_east_step_heights]
    exact hk.trans_le (by simp +decide [p.get_heights_length])

/-- The end point of the `k`-th East step is a vertex of the path. -/
lemma PolyominoPath.mem_vertices_get_heights_succ (p : PolyominoPath 3 n) (k : ℕ) (hk : k < 3) :
    (k + 1, p.get_heights[k]!) ∈ p.vertices := by
  interval_cases k <;>
    simp_all +decide [vertices_eq_vertices_aux, PolyominoPath.get_heights_eq_get_east_step_heights]
  · convert get_east_step_heights_mem_vertices_aux_end 0 0 p.steps 0 _ using 1
    · simp
    · rw [get_east_step_heights_length]
      norm_num
      have := p.count_east
      exact List.count_pos_iff.mp (by grind)
  · convert get_east_step_heights_mem_vertices_aux_end 0 0 p.steps 1 _ using 1
    · simp +arith
    · rw [get_east_step_heights_length]
      norm_num [p.count_east]
  · convert get_east_step_heights_mem_vertices_aux_end 0 0 p.steps 2 _ using 1
    · simp +arith
    · have := p.count_north
      have := p.count_east
      simp_all
      rw [get_east_step_heights_length]
      grind

/-- Helper lemma relating `get_east_step_heights` of a constructed list to the suffix. -/
lemma get_east_step_heights_suffix (u : ℕ) (rest : List Bool) :
    get_east_step_heights (List.replicate u true ++ [false] ++ rest) =
      u :: (get_east_step_heights rest).map (· + u) := by
  induction' u with u ih generalizing rest <;> simp_all +arith +decide [List.replicate]
  · exact get_east_step_heights_cons_false rest
  · rw [show
        get_east_step_heights (true :: (List.replicate u true ++ false :: rest)) =
          List.map (· + 1) (get_east_step_heights (List.replicate u true ++ false :: rest))
        from ?_]
    aesop
    exact get_east_step_heights_cons_true (List.replicate u true ++ false :: rest)

/-- The vertex `(1, l1)` is always a vertex of the lower path.
For the proof, take inspiration from the proof of `Polyomino.mem_upper_vertices_u1`.
-/
lemma Polyomino.mem_lower_vertices_l1 (P : Polyomino 3 n) : (1, P.l1) ∈ P.lower.vertices := by
  convert P.lower.mem_vertices_get_heights 1 (by decide) using 1
  unfold Polyomino.l1
  rw [PolyominoPath.get_heights_eq_get_east_step_heights]
  unfold Polyomino.l_heights
  aesop

/-- The vertex `(2, u2)` is always a vertex of the upper path.
For the proof, take inspiration from the proof of `Polyomino.mem_upper_vertices_u1`.
-/
lemma Polyomino.mem_upper_vertices_u2 (P : Polyomino 3 n) : (2, P.u2) ∈ P.upper.vertices := by
  have h_u2 : P.u2 = P.upper.get_heights[1]! := by
    unfold Polyomino.u2
    rw [PolyominoPath.get_heights_eq_get_east_step_heights]
    rw [show P.u_heights = get_east_step_heights P.upper.steps from rfl]
    cases h : get_east_step_heights P.upper.steps <;> aesop
  convert PolyominoPath.mem_vertices_get_heights_succ P.upper 1 (by norm_num) using 1
  aesop

/-- The vertex `(2, l2)` is always a vertex of the lower path.
For the proof, take inspiration from the proof of `Polyomino.mem_upper_vertices_u1`.
-/
lemma Polyomino.mem_lower_vertices_l2 (P : Polyomino 3 n) : (2, P.l2) ∈ P.lower.vertices := by
  convert PolyominoPath.mem_vertices_get_heights P.lower 2 (by norm_num) using 1
    -- By definition of `l2`, we have `P.l2 = (get_east_step_heights P.lower.steps).get! 2`.
  simp [Polyomino.l2]
  rw [PolyominoPath.get_heights_eq_get_east_step_heights]
  rfl

/-- Two polyomino paths are equal if their height lists are equal. -/
lemma PolyominoPath.ext_heights {p q : PolyominoPath m n} (h : p.get_heights = q.get_heights) :
    p = q := by
  contrapose! h with h
  have h_steps_eq : ∀ (p q : PolyominoPath m n), p.get_heights = q.get_heights → p = q := by
    intro p q h_eq_heights
    have h_le : ∀ (p : PolyominoPath m n), p.get_heights = get_east_step_heights p.steps := by
      exact fun p ↦ get_heights_eq_get_east_step_heights p
    have h_eq :
      ∀ (p q : PolyominoPath m n),
        get_east_step_heights p.steps = get_east_step_heights q.steps → p.steps = q.steps := by
      intros p q h_eq_heights
      have h_eq_steps :
        ∀ (p q : List Bool),
          (List.length p = List.length q) →
            (p.count true = q.count true) →
              (p.count false = q.count false) →
                (get_east_step_heights p = get_east_step_heights q) → p = q := by
        intros p q hpq hpq_true hpq_false hpq_heights
        induction' p with p_head p_tail hp generalizing q <;> induction' q with q_head q_tail hq <;>
          simp_all +decide [List.count_cons]
        by_cases hp_head : p_head = true <;> by_cases hq_head : q_head = true <;>
          simp_all +decide [get_east_step_heights_cons_true, get_east_step_heights_cons_false]
        · exact hp q_tail rfl (by simp) (by simp)
              (by simpa using List.map_injective_iff.mpr (add_left_injective 1) hpq_heights)
        · replace hpq_heights := congr_arg List.head? hpq_heights
          simp_all +decide
        · replace hpq_heights := congr_arg List.toFinset hpq_heights
          rw [Finset.ext_iff] at hpq_heights
          specialize hpq_heights 0
          aesop
        · grind
      apply h_eq_steps
      · have := p.count_north
        have := q.count_north
        have := p.count_east
        have := q.count_east
        simp_all +decide [List.count]
        have h_len :
          ∀ (l : List Bool),
            List.length l = List.countP (fun x ↦ x) l + List.countP (fun x ↦ !x) l := by
          intro l
          induction l <;> simp +arith +decide [*]
          grind
        grind
      · exact p.count_north.trans q.count_north.symm
      · have := p.count_east
        have := q.count_east
        aesop
      · exact h_eq_heights
    specialize h_eq p q
    aesop
  exact fun h' ↦ h <| h_steps_eq p q h'

/-- The heights of the upper path of a `Poly3` are `[u1, u2, n]`. -/
lemma Poly3.upper_heights (p : Poly3 n) : get_east_step_heights p.upper_steps = [p.u1, p.u2, n] := by
  convert get_east_step_heights_suffix p.u1 _ using 1
  rw [Poly3.upper_steps]
  rotate_right
  exact List.replicate (p.u2 - p.u1) true ++ [false] ++ (List.replicate (n - p.u2) true ++ [false])
  · simp +arith +decide [List.append_assoc]
  · rw [get_east_step_heights_suffix]
    rw [show get_east_step_heights (List.replicate (n - p.u2) true ++ [false]) = [n - p.u2] from ?_]
    simp +arith +decide [p.u_sorted]
    · linarith [Nat.sub_add_cancel (show p.u1 ≤ p.u2 from p.u_sorted),
        Nat.sub_add_cancel (show p.u2 ≤ n from p.u2_le_n)]
    · induction n - p.u2 <;> simp_all +decide [List.replicate]
      simp_all +decide [get_east_step_heights_cons_true]

/-- The heights of the lower path of a `Poly3` are `[0, l1, l2]`. -/
lemma Poly3.lower_heights (p : Poly3 n) : get_east_step_heights p.lower_steps = [0, p.l1, p.l2] := by
  -- Apply `get_east_step_heights_suffix` to simplify the expression.
  have h_lower_heights :
    get_east_step_heights
        (List.replicate p.l1 true ++ [false] ++ List.replicate (p.l2 - p.l1) true ++ [false] ++
          List.replicate (n - p.l2) true) =
      [p.l1, p.l2] := by
    have h_lower_heights :
      get_east_step_heights
          (List.replicate (p.l2 - p.l1) true ++ [false] ++ List.replicate (n - p.l2) true) =
        [(p.l2 - p.l1)] := by
      convert get_east_step_heights_suffix (p.l2 - p.l1) (List.replicate (n - p.l2) true) using 1
      induction n - p.l2 <;> simp_all +decide [List.replicate]
      rw [get_east_step_heights_cons_true]
      aesop
    convert get_east_step_heights_suffix p.l1
        (List.replicate (p.l2 - p.l1) true ++ [false] ++ List.replicate (n - p.l2) true) using 1
    aesop
    rw [h_lower_heights]
    norm_num [add_comm]
    rw [Nat.add_sub_of_le p.l_sorted]
  convert congr_arg (fun x : List ℕ ↦ 0 :: x) h_lower_heights using 1
  convert get_east_step_heights_cons_false _ using 1

lemma get_east_step_heights_append_false (steps : List Bool) :
    get_east_step_heights (steps ++ [false]) = get_east_step_heights steps ++ [steps.count true] := by
  induction steps <;> simp_all +arith +decide
  cases ‹Bool› <;>
    simp_all +arith +decide [get_east_step_heights_cons_false, get_east_step_heights_cons_true]

lemma PolyominoPath.last_height_eq_n {m n : ℕ} (p : PolyominoPath m n)
    (h_end : p.steps.getLast? = some false) : (get_east_step_heights p.steps).getLast? = some n := by
  -- Since `p.steps.getLast? = some false`, we can write `p.steps = init ++ [false]`.
  obtain ⟨init, hinit⟩ : ∃ init, p.steps = init ++ [false] := List.getLast?_eq_some_iff.mp h_end
  have h_add_false :
    get_east_step_heights (init ++ [false]) = get_east_step_heights init ++ [init.count true] :=
    get_east_step_heights_append_false init
  have := p.count_north
  aesop

lemma vertices_aux_coord_sum_get? (x0 y0 : ℕ) (steps : List Bool) :
    ∀ {k x y : ℕ},
      (PolyominoPath.vertices.aux x0 y0 steps)[k]? = some (x, y) → x + y = k + x0 + y0 := by
  induction steps generalizing x0 y0 with
  | nil =>
    intro k x y hk
    cases k with
    | zero =>
      simp [PolyominoPath.vertices.aux] at hk
      rcases hk with ⟨rfl, rfl⟩
      simp
    | succ k => simp [PolyominoPath.vertices.aux] at hk
  | cons b bs ih =>
    intro k x y hk
    cases k with
    | zero =>
      simp [PolyominoPath.vertices.aux] at hk
      rcases hk with ⟨rfl, rfl⟩
      simp
    | succ k =>
      simp [PolyominoPath.vertices.aux] at hk
      have h' :=
        ih (x0 := if b then x0 else x0 + 1) (y0 := if b then y0 + 1 else y0) (by simpa using hk)
      cases b <;> simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'

lemma vertex_coord_sum_get? (p : PolyominoPath m n) {k x y : ℕ}
    (hk : p.vertices[k]? = some (x, y)) : x + y = k := by
  have hk' : (PolyominoPath.vertices.aux 0 0 p.steps)[k]? = some (x, y) := by
    simpa [PolyominoPath.vertices] using hk
  simpa using (vertices_aux_coord_sum_get? 0 0 p.steps hk')

lemma vertices_aux_y_le_get? (x0 y0 : ℕ) (steps : List Bool) :
    ∀ {k x y : ℕ},
      (PolyominoPath.vertices.aux x0 y0 steps)[k]? = some (x, y) → y ≤ y0 + steps.count true := by
  induction steps generalizing x0 y0 with
  | nil =>
    intro k x y hk
    cases k with
    | zero =>
      simp [PolyominoPath.vertices.aux] at hk
      rcases hk with ⟨rfl, rfl⟩
      simp
    | succ k => simp [PolyominoPath.vertices.aux] at hk
  | cons b bs ih =>
    intro k x y hk
    cases k with
    | zero =>
      simp [PolyominoPath.vertices.aux] at hk
      rcases hk with ⟨rfl, rfl⟩
      simp
    | succ k =>
      simp [PolyominoPath.vertices.aux] at hk
      cases b with
      | false =>
        -- y0 unchanged
        have h' := ih (x0 := x0 + 1) (y0 := y0) (by simpa using hk)
        simpa using h'
      | true =>
        -- y0 increases by 1, and count true increases by 1
        have h' := ih (x0 := x0) (y0 := y0 + 1) (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'

lemma vertex_y_le (p : PolyominoPath m n) {x y} (h : (x, y) ∈ p.vertices) : y ≤ n := by
  rcases (List.mem_iff_getElem?.1 h) with ⟨k, hk⟩
  have hk' : (PolyominoPath.vertices.aux 0 0 p.steps)[k]? = some (x, y) := by
    simpa [PolyominoPath.vertices] using hk
  have hy := vertices_aux_y_le_get? 0 0 p.steps hk'
  simpa [p.count_north] using hy

lemma vertex_x_step (p : PolyominoPath m n) (k : ℕ) (hk : k < m + n) :
    (p.vertices.getD (k + 1) (0, 0)).1 = (p.vertices.getD k (0, 0)).1 ∨
      (p.vertices.getD (k + 1) (0, 0)).1 = (p.vertices.getD k (0, 0)).1 + 1 := by
  let xk := (p.vertices.getD k (0, 0)).1
  let yk := (p.vertices.getD k (0, 0)).2
  let xk1 := (p.vertices.getD (k + 1) (0, 0)).1
  let yk1 := (p.vertices.getD (k + 1) (0, 0)).2
  have hk_len : k < p.vertices.length := by
    have hlen := vertices_length p
    omega
  have hk1_len : k + 1 < p.vertices.length := by
    have hlen := vertices_length p
    omega
      -- Show that the `getD` vertices are the actual vertices at indices `k` and `k+1`.
  have hk_some : p.vertices[k]? = some (xk, yk) := by
    have hget? : p.vertices[k]? = some (p.vertices[k]) :=
      List.getElem?_eq_getElem (l := p.vertices) (i := k) hk_len
    have hk_eq : (xk, yk) = p.vertices[k] := by simp [xk, yk, List.getD, hget?]
    simp [hk_eq]
  have hk1_some : p.vertices[k + 1]? = some (xk1, yk1) := by
    have hget? : p.vertices[k + 1]? = some (p.vertices[k + 1]) :=
      List.getElem?_eq_getElem (l := p.vertices) (i := k + 1) hk1_len
    have hk_eq : (xk1, yk1) = p.vertices[k + 1] := by simp [xk1, yk1, List.getD, hget?]
    simp [hk_eq]
  have h_sum_k : xk + yk = k := by
    -- use the coordinate-sum lemma on the `get?` view
    simpa [xk, yk] using (vertex_coord_sum_get? p hk_some)
  have h_sum_k1 : xk1 + yk1 = k + 1 := by simpa [xk1, yk1] using (vertex_coord_sum_get? p hk1_some)
  have h_y_step : yk1 = yk ∨ yk1 = yk + 1 := by
    -- use the step lemma for `get!` and rewrite via `get?`
    have hstep := PolyominoPath.y_coords_step p hk
    have hk_get! : p.vertices[k]! = (xk, yk) := by simp [hk_some]
    have hk1_get! : p.vertices[k + 1]! = (xk1, yk1) := by simp [hk1_some]
    simpa [hk_get!, hk1_get!] using hstep
  cases h_y_step with
  | inl h =>
    -- y stays the same, x increases by 1
    right
    have h1 : xk1 + yk = k + 1 := by simpa [xk1, yk1, xk, yk, h] using h_sum_k1
    have h2 : xk + yk + 1 = k + 1 := by
      simpa [xk, yk, Nat.add_assoc] using congrArg (fun t ↦ t + 1) h_sum_k
    have h3 : xk1 + yk = (xk + 1) + yk := by
      calc
        xk1 + yk = k + 1 := h1
        _ = xk + yk + 1 := by simpa [xk, yk] using h2.symm
        _ = (xk + 1) + yk := by simp [Nat.add_left_comm, Nat.add_comm]
    have h3' : yk + xk1 = yk + (xk + 1) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h3
    exact Nat.add_left_cancel h3'
  | inr h =>
    -- y increases by 1, x stays the same
    left
    have h1 : xk1 + (yk + 1) = k + 1 := by simpa [xk1, yk1, xk, yk, h, Nat.add_assoc] using h_sum_k1
    have h2 : xk + (yk + 1) = k + 1 := by
      have h2' : xk + yk + 1 = k + 1 := by
        simpa [xk, yk, Nat.add_assoc] using congrArg (fun t ↦ t + 1) h_sum_k
      simpa [Nat.add_assoc] using h2'
    have h3 : xk1 + (yk + 1) = xk + (yk + 1) := h1.trans h2.symm
    have h3' : (yk + 1) + xk1 = (yk + 1) + xk := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h3
    exact Nat.add_left_cancel h3'

lemma vertex_x_mono (p : PolyominoPath m n) {i j : ℕ} (hij : i ≤ j) (hj : j < m + n + 1) :
    (p.vertices.getD i (0, 0)).1 ≤ (p.vertices.getD j (0, 0)).1 := by
  -- Induction from `i` to `j`, keeping the upper bound `j` in the motive.
  have hmono : ∀ k, i ≤ k → k ≤ j → (p.vertices.getD i (0, 0)).1 ≤ (p.vertices.getD k (0, 0)).1 := by
    refine Nat.le_induction (m := i) ?base ?step
    · intro hk_le_j
      exact le_rfl
    · intro k hk ih hk1_le_j
      have hk_le_j : k ≤ j := by omega
      have hprev : (p.vertices.getD i (0, 0)).1 ≤ (p.vertices.getD k (0, 0)).1 := ih hk_le_j
      have hk' : k < m + n := by omega
      have hstep := vertex_x_step p k hk'
      cases hstep with
      | inl h => exact le_trans hprev (le_of_eq h.symm)
      | inr h =>
        have : (p.vertices.getD k (0, 0)).1 ≤ (p.vertices.getD (k + 1) (0, 0)).1 := by omega
        exact le_trans hprev this
  exact hmono j hij (le_rfl)

/-- If `(x, y)` is on the upper path and `(x, y')` is on the lower path of a polyomino
and `0 < x < m`, then `y' < y`. -/
lemma Polyomino.lt_of_mem_upper_of_mem_lower {P : Polyomino m n} {x y y' : ℕ} (hx0 : 0 < x)
    (hxm : x < m) (hl : (x, y) ∈ P.upper.vertices) (hu : (x, y') ∈ P.lower.vertices) : y' < y := by
  by_cases hn0 : n = 0
  · -- If `n = 0`, all vertices have height `0`, contradicting the touch condition.
    have hy : y = 0 := by
      have hy_le : y ≤ n := vertex_y_le P.upper hl
      have hy_le0 : y ≤ 0 := by simpa [hn0] using hy_le
      exact le_antisymm hy_le0 (Nat.zero_le _)
    have hy' : y' = 0 := by
      have hy_le : y' ≤ n := vertex_y_le P.lower hu
      have hy_le0 : y' ≤ 0 := by simpa [hn0] using hy_le
      exact le_antisymm hy_le0 (Nat.zero_le _)
    have hmem : (x, 0) ∈ P.upper.vertices ∩ P.lower.vertices := by
      apply List.mem_inter_iff.mpr
      constructor
      · simpa [hy] using hl
      · simpa [hy'] using hu
    have hmem' : (x, 0) ∈ [(0, 0), (m, n)] := by simpa [P.touch_only_at_ends, hn0] using hmem
    simp at hmem'
    rcases hmem' with ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩ <;> omega
  · -- Main case: `n > 0`.
    have hm : m > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hxm
    rcases (List.mem_iff_getElem?.1 hl) with ⟨i, hi⟩
    rcases (List.mem_iff_getElem?.1 hu) with ⟨j, hj⟩
    have hi_sum : x + y = i := vertex_coord_sum_get? P.upper hi
    have hj_sum : x + y' = j := vertex_coord_sum_get? P.lower hj
    have hi_pos : 0 < i := by omega
    have hy_le : y ≤ n := vertex_y_le P.upper hl
    have hi_lt : i < m + n := by
      -- x < m and y ≤ n imply x + y < m + n
      omega
        -- Use `y_diff_pos` at index `i` to show the lower path is below at that time.
    have hdiff : y_diff P i > 0 := y_diff_pos P hi_pos hi_lt
    let li := P.lower.vertices.getD i (0, 0)
    have hdiff' : (y : ℤ) - (li.2 : ℤ) > 0 := by simpa [y_diff, List.getD, hi, li] using hdiff
    have hli2_lt : li.2 < y := by
      -- Convert the integer inequality back to naturals.
      have : (li.2 : ℤ) < y := by linarith
      exact_mod_cast this
    have hli_get? : P.lower.vertices[i]? = some li := by
      -- `i` is in range, so `getD` coincides with `getElem?`.
      have hi_len : i < P.lower.vertices.length := by
        have hlen := vertices_length P.lower
        omega
      have hget? : P.lower.vertices[i]? = some (P.lower.vertices[i]) :=
        List.getElem?_eq_getElem (l := P.lower.vertices) (i := i) hi_len
      have hli_eq : li = P.lower.vertices[i] := by simp [li, hget?]
      simp [hli_eq]
    have hli_sum : li.1 + li.2 = i := vertex_coord_sum_get? P.lower hli_get?
    have hli1_gt : x < li.1 := by
      -- Compare `x + y` with `li.1 + li.2`.
      have : x + y = li.1 + li.2 := by
        -- From `hi_sum` and `hli_sum`.
        omega
      omega
        -- The lower x-coordinate is nondecreasing along the path.
    have hj_len : j < m + n + 1 := by
      have hlen := vertices_length P.lower
      have hj_len' : j < P.lower.vertices.length := by
        -- `hj` witnesses that `j` is in range.
        have hnone : P.lower.vertices[j]? ≠ none := by simp [hj]
        by_contra hge
        exact hnone (List.getElem?_eq_none (le_of_not_gt hge))
      simpa [hlen] using hj_len'
    have hj_lt : j < i := by
      by_contra hji
      have hji' : i ≤ j := le_of_not_gt hji
      have hmono := vertex_x_mono P.lower hji' hj_len
      have : li.1 ≤ x := by
        -- Unfold `getD` and rewrite with the `get?` witnesses.
        simpa [List.getD, hli_get?, hj] using hmono
      have : x < x := lt_of_lt_of_le hli1_gt this
      exact (lt_irrefl _ this)
          -- Translate the index inequality into `y' < y`.
    have hsum_lt : x + y' < x + y := by simpa [hi_sum, hj_sum] using hj_lt
    exact Nat.lt_of_add_lt_add_left hsum_lt

/-- **Forward Direction**: From `Polyomino` to `Poly3`.

PROVIDED SOLUTION:
To prove `l1_lt_u1`, it is sufficient to show that every vertex of the lower
path is strictly below every vertex of the upper path on the same vertical line
(except the endpoints). Then we can show that the vertices `(1, l1)` and
`(1, u1)` are always vertices of the lower and upper paths respectively.
A similar proof can be used for `l2_lt_u2`.
-/
def Polyomino.toPoly3 (P : Polyomino 3 n) : Poly3 n where
  u1 := P.u1
  u2 := P.u2
  l1 := P.l1
  l2 := P.l2
  u_sorted := u1_le_u2 P
  l_sorted := l1_le_l2 P
  l1_lt_u1 :=
    P.lt_of_mem_upper_of_mem_lower (by decide) (by decide) P.mem_upper_vertices_u1
      P.mem_lower_vertices_l1
  l2_lt_u2 :=
    P.lt_of_mem_upper_of_mem_lower (by decide) (by decide) P.mem_upper_vertices_u2
      P.mem_lower_vertices_l2
  u2_le_n := u2_le_n P

lemma Polyomino.upper_ends_east (P : Polyomino 3 n) [NeZero n] :
    P.upper.steps.getLast? = some false := by
  have hn : n > 0 := Nat.pos_of_ne_zero (NeZero.ne n)
  have := @PolyominoPath.mem_vertices_last_north
  by_cases h : P.upper.steps.getLast? = some true <;> simp_all +decide
  · have h_lower : (3 - 1, n) ∈ P.lower.vertices := by
      have h_last_step : P.lower.steps.getLast? = some false := by
        have h_last_step : P.upper.steps.getLast? ≠ P.lower.steps.getLast? := by
          haveI : NeZero n := ⟨by omega⟩
          exact P.ends_differ
        cases h' : P.upper.steps.getLast? <;> cases h'' : P.lower.steps.getLast? <;>
          simp_all +decide
        · grind
        · have := P.lower.count_east
          aesop
        · grind
      have h_last_step :
        ∀ {x y : ℕ} {steps : List Bool},
          steps ≠ [] →
            steps.getLast? = some false →
              (x + steps.count false - 1, y + steps.count true) ∈ vertices_aux x y steps := by
        intros x y steps hsteps hlast
        induction' steps using List.reverseRecOn with steps ih generalizing x y
        aesop
        by_cases h : steps = [] <;> simp_all +decide [List.getLast?]
        · exact List.mem_of_mem_head? rfl
        · cases ih <;> simp_all +decide [List.count]
          · simp +decide [vertices_aux_append, List.count]
            exact Or.inr (by simp +decide [vertices_aux])
          · cases steps <;> aesop
      convert h_last_step _ ‹_› using 1
      exact vertices_eq_vertices_aux _
      · have := P.lower.count_east
        have := P.lower.count_north
        aesop
      · aesop
    have h_contradiction : (2, n) ∈ P.lower.vertices → (2, P.u2) ∈ P.upper.vertices → False := by
      intros h_lower h_upper
      have h_contradiction : n < P.u2 :=
        P.lt_of_mem_upper_of_mem_lower (by decide) (by decide) h_upper h_lower
      exact h_contradiction.not_ge (u2_le_n P)
    exact False.elim <| h_contradiction h_lower <| by simpa using Polyomino.mem_upper_vertices_u2 P
  · -- Since `P.upper` is a `PolyominoPath`, its last step must be either `true` or `false`.
    have h_last_step :
      P.upper.steps.getLast? = some true ∨
        P.upper.steps.getLast? = some false ∨ P.upper.steps.getLast? = none :=
      by cases h : P.upper.steps.getLast? <;> aesop
    have := P.upper.count_east
    aesop

lemma Polyomino.lower_starts_east (P : Polyomino 3 n) [NeZero n] :
    P.lower.steps.head? = some false := by
  have hn : n > 0 := Nat.pos_of_ne_zero (NeZero.ne n)
  by_contra! h_neg_contra
  refine h_neg_contra ?_
  haveI : NeZero n := ⟨by omega⟩
  have := P.starts_differ (m := 3)
  cases h : P.upper.steps.head? <;> cases h' : P.lower.steps.head? <;>
    simp_all (config := { decide := true }) only []
  · have := P.upper.count_east
    aesop
  · have := P.lower.count_east
    aesop
  · have h_lower_start_false : (1, 0) ∈ P.upper.vertices := by
      rcases h : P.upper.steps with (_ | ⟨_, _ | h⟩) <;> simp_all +decide
      · have := P.upper.count_east
        simp_all +decide
      · convert PolyominoPath.mem_vertices_cons_false _
        convert vertices_eq_vertices_aux P.upper
        exact h.symm
    have := P.mem_lower_vertices_l1
    have := P.mem_lower_vertices_l2
    have := P.mem_upper_vertices_u1
    have := P.mem_upper_vertices_u2
    have := P.mem_lower_vertices_l1
    have := P.mem_lower_vertices_l2
    have := P.mem_upper_vertices_u1
    have := P.mem_upper_vertices_u2
    simp_all
    have :=
      P.lt_of_mem_upper_of_mem_lower (by decide) (by linarith) h_lower_start_false
        ‹(1, P.l1) ∈ P.lower.vertices›
    aesop

theorem Polyomino.toPoly3_toPolyomino (P : Polyomino 3 n) : P.toPoly3.toPolyomino = P := by
  -- By definition of `toPoly3` and `toPolyomino`, we know that their upper and
    -- lower paths are equal.
  have h_upper : P.upper = (P.toPoly3.toPolyomino).upper := by
    apply PolyominoPath.ext_heights
    unfold toPoly3 Poly3.toPolyomino Poly3.upper_path
    simp [PolyominoPath.get_heights_eq_get_east_step_heights]
    convert Poly3.upper_heights _ |>.symm
    convert PolyominoPath.last_height_eq_n _ _
    any_goals exact P.upper
    · have h_upper_heights : P.u_heights = get_east_step_heights P.upper.steps := rfl
      haveI : NeZero n := ⟨P.n_pos.ne'⟩
      have h_upper_last : P.upper.steps.getLast? = some false := P.upper_ends_east
      have h_upper_last_height : (get_east_step_heights P.upper.steps).getLast? = some n := by
        apply PolyominoPath.last_height_eq_n
        exact h_upper_last
      have h_upper_heights_length : (get_east_step_heights P.upper.steps).length = 3 := by
        exact h_upper_heights ▸ P.u_heights_length
      rcases x : get_east_step_heights P.upper.steps with (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | h⟩⟩⟩) <;>
        simp_all +decide
      have h_upper_heights_def : P.u_heights = [a, b, n] := x
      unfold u1 u2 at *
      aesop
    · haveI : NeZero n := ⟨P.n_pos.ne'⟩
      convert P.upper_ends_east
  have h_lower : P.lower = (P.toPoly3.toPolyomino).lower := by
    apply PolyominoPath.ext_heights
    have h_lower_heights : P.lower.get_heights = [0, P.l1, P.l2] := by
      unfold l1 l2 l_heights
      have h_lower_heights : P.lower.get_heights = get_east_step_heights P.lower.steps :=
        PolyominoPath.get_heights_eq_get_east_step_heights P.lower
      have h_lower_heights : (get_east_step_heights P.lower.steps).length = 3 := by
        convert P.l_heights_length
      rcases x : get_east_step_heights P.lower.steps with (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | x⟩⟩⟩) <;>
        simp_all +decide
      have h_lower_start : P.lower.steps.head? = some false :=
        (haveI : NeZero n := ⟨P.n_pos.ne'⟩;
        P.lower_starts_east)
      have h_lower_start : (get_east_step_heights (false :: P.lower.steps.tail)).head? = some 0 :=
        get_east_step_heights_head_eq_zero_of_starts_with_false P.lower.steps.tail
      cases h : P.lower.steps <;> aesop
    convert h_lower_heights using 1
    convert Poly3.lower_heights _ using 1
    convert PolyominoPath.get_heights_eq_get_east_step_heights _
    rfl
  exact Polyomino.ext (id (Eq.symm h_upper)) (id (Eq.symm h_lower))

theorem Poly3.toPolyomino_toPoly3 (p : Poly3 n) : p.toPolyomino.toPoly3 = p := by
  unfold toPolyomino Polyomino.toPoly3
  congr
  · convert congr_arg (fun x : List ℕ ↦ x.getD 0 0) (upper_heights p) using 1
  · convert congr_arg (fun x : List ℕ ↦ x.getD 1 0) (upper_heights p) using 1
  · unfold Polyomino.l1 lower_path
    simp [*, Polyomino.l_heights, lower_heights]
  · unfold Polyomino.l2 Polyomino.l_heights lower_path
    simp [lower_heights]

/-- The **equivalence** between `Polyomino 3 n` and `Poly3 n`. -/
def Poly3.equivPolyomino : Polyomino 3 n ≃ Poly3 n where
  toFun := Polyomino.toPoly3
  invFun := Poly3.toPolyomino
  left_inv P := P.toPoly3_toPolyomino
  right_inv p := p.toPolyomino_toPoly3
