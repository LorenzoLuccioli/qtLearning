import Formalization.Poly.basic
import Mathlib.Algebra.BigOperators.Intervals

variable {m n k : ℕ}

/-- The length of the vertices list is `m + n + 1`. -/
lemma vertices_length (p : PolyominoPath m n) : p.vertices.length = m + n + 1 := by
  have h_vertices_length :
    ∀ (x y : ℕ) (steps : List Bool),
      (PolyominoPath.vertices.aux x y steps).length = steps.length + 1 := by
    intros x y steps
    induction' steps with b bs ih generalizing x y <;> simp +arith [*]
    · rfl
    · exact Nat.succ_inj.mpr (ih (if b = true then x else x + 1) (if b = true then y + 1 else y))
  convert h_vertices_length 0 0 p.steps using 1
  have := p.count_north
  have := p.count_east
  simp_all +arith
  grind

/-- The y-coordinate increases by `0` or `1` at each step. -/
lemma PolyominoPath.y_coords_step (p : PolyominoPath m n) {k : ℕ} (hk : k < m + n) :
    (p.vertices[k + 1]!).2 = (p.vertices[k]!).2 ∨ (p.vertices[k + 1]!).2 = (p.vertices[k]!).2 + 1 := by
  have hh : k < p.vertices.length - 1 := by
    rw [vertices_length p]
    omega
  have h_vertex_y :
    ∀ i < p.vertices.length - 1,
      (p.vertices[i + 1]!.2 : ℕ) = (p.vertices[i]!.2 : ℕ) + (if p.steps[i]! then 1 else 0) := by
    have h_vertex_y :
      ∀ i < p.vertices.length - 1,
        (p.vertices[i + 1]!.1 : ℕ) = (p.vertices[i]!.1 : ℕ) + (if p.steps[i]! then 0 else 1) ∧
          (p.vertices[i + 1]!.2 : ℕ) = (p.vertices[i]!.2 : ℕ) + (if p.steps[i]! then 1 else 0) := by
      intro i hi
      have h_vertex_y :
        ∀ {xs : List Bool} {x y : ℕ} {i : ℕ},
          i < (List.length (PolyominoPath.vertices.aux x y xs)) - 1 →
            ((PolyominoPath.vertices.aux x y xs)[i + 1]!).1 =
                ((PolyominoPath.vertices.aux x y xs)[i]!).1 + (if xs[i]! then 0 else 1) ∧
              ((PolyominoPath.vertices.aux x y xs)[i + 1]!).2 =
                ((PolyominoPath.vertices.aux x y xs)[i]!).2 + (if xs[i]! then 1 else 0) := by
        intros xs x y i hi'
        induction' xs with xs l h generalizing x y i
        · simp [PolyominoPath.vertices.aux] at hi'
        simp_all only [List.getElem!_eq_getElem?_getD, Bool.default_bool, vertices.aux,
          List.length_cons, add_tsub_cancel_right, add_lt_add_iff_right, getElem!_pos,
          List.getElem_cons_succ]
        rcases i with (_ | i)
        · cases l <;> cases xs <;> simp [vertices.aux]
        · split_ifs with hh
          · subst hh
            simp only [↓reduceIte] at hi'
            have : i < (vertices.aux x (y + 1) l).length - 1 := by omega
            specialize h this
            grind
          · simp at hh
            subst hh
            simp at hi'
            have : i < (vertices.aux (x + 1) y l).length - 1 := by omega
            specialize h this
            simp_all
      exact h_vertex_y hi
    exact fun i hi ↦ h_vertex_y i hi |>.2
  rw [h_vertex_y k hh]
  split_ifs <;> grind

section GetVerticals

/-- Helper definition for `get_verticals`. -/
def get_verticals_list (l : List Bool) : List ℕ :=
  match l with
  | [] => []
  | true :: bs => 0 :: get_verticals_list bs
  | false :: bs => (get_verticals_list bs).map (· + 1)

/-- Global definition of the auxiliary function for `get_verticals`. -/
def get_verticals_aux (x : ℕ) (acc : List ℕ) (l : List Bool) : List ℕ :=
  match l with
  | [] => acc.reverse
  | true :: bs => get_verticals_aux x (x :: acc) bs
  | false :: bs => get_verticals_aux (x + 1) acc bs

/-- Helper lemma: `get_verticals_aux` is equivalent to appending the mapped list. -/
lemma get_verticals_list_eq_aux_global (l : List Bool) (x : ℕ) (acc : List ℕ) :
    get_verticals_aux x acc l = acc.reverse ++ (get_verticals_list l).map (· + x) := by
  induction' l with b l ih generalizing x acc
  · simp [get_verticals_aux, get_verticals_list]
  · cases b <;> simp_all [get_verticals_aux, get_verticals_list]
    exact fun _ _ ↦ add_comm _ _

end GetVerticals

section AreaUnder

/-- Redefining `areaUnder_list` using a global auxiliary function. -/
def areaUnder_list_aux (l : List Bool) (y : ℕ) : ℕ :=
  match l with
  | [] => 0
  | b :: bs => if b then areaUnder_list_aux bs (y + 1) else y + areaUnder_list_aux bs y

/-- Helper definition for area calculation. -/
def areaUnder_list (l : List Bool) : ℕ :=
  let rec aux (y : ℕ) : List Bool → ℕ
    | [] => 0
    | b :: bs => if b then aux (y + 1) bs else y + aux y bs
  aux 0 l

lemma areaUnder_list_eq_aux (l : List Bool) : areaUnder_list l = areaUnder_list_aux l 0 := by
  have h_eq : ∀ (y : ℕ) (l : List Bool), areaUnder_list.aux y l = areaUnder_list_aux l y := by
    intro y l
    induction' l with b l ih generalizing y <;> simp [*, areaUnder_list.aux, areaUnder_list_aux]
  exact h_eq _ _

/-- Helper lemma for area calculation: shifting the y-coordinate adds
`k * count_false` to the area.
-/
lemma areaUnder_list_aux_add (l : List Bool) (y k : ℕ) :
    areaUnder_list_aux l (y + k) = areaUnder_list_aux l y + k * l.count false := by
  induction' l with b l ih generalizing y
  · rfl
  · cases b <;> simp [areaUnder_list_aux]
    · rw [ih y]
      ring
    · rw [show y + k + 1 = y + 1 + k from by ring]
      rw [ih (y + 1)]

end AreaUnder

/-- The list of y-coordinates of the vertices of the path. -/
def PolyominoPath.y_coords (p : PolyominoPath m n) : List ℕ :=
  p.vertices.map Prod.snd

/-- The y-coordinates of a `PolyominoPath` are sorted.
-/
lemma PolyominoPath.y_coords_mono (p : PolyominoPath m n) : p.y_coords.Pairwise (· ≤ ·) := by
  have h_monotone :
    ∀ (l : List Bool) (x y : ℕ),
      List.Pairwise (fun x1 x2 ↦ x1 ≤ x2) (List.map Prod.snd (PolyominoPath.vertices.aux x y l)) := by
    intros l x y
    induction' l with b l ih generalizing x y <;> simp_all +decide [vertices.aux]
    have h_monotone :
      ∀ (l : List Bool) (x y : ℕ), ∀ p ∈ PolyominoPath.vertices.aux x y l, y ≤ p.snd := by
      intros l x y p hp
      induction' l with b l ih generalizing x y p <;> simp_all +decide [vertices.aux]
      grind
    grind
  exact h_monotone _ _ _

/-- The sum of the coordinates of the `k`-th vertex is `k`.
-/
lemma vertex_coord_sum (p : PolyominoPath m n) {k : ℕ} (hk : k < p.vertices.length) :
    (p.vertices[k]!).1 + (p.vertices[k]!).2 = k := by
  have h_aux :
    ∀ (x y : ℕ) (l : List Bool) (k : ℕ) (hk : k < (PolyominoPath.vertices.aux x y l).length),
      (PolyominoPath.vertices.aux x y l)[k]!.1 + (PolyominoPath.vertices.aux x y l)[k]!.2 =
        x + y + k := by
    intros x y l k hk
    induction' l with l ih generalizing x y k <;>
      simp_all +arith +decide [PolyominoPath.vertices.aux]
    grind +splitIndPred
  simpa using h_aux 0 0 p.steps k hk

/-- For any intermediate step `k`, the vertices of the upper and lower paths are distinct. -/
lemma vertex_ne_of_touch_only_at_ends (P : Polyomino m n) (hk : 0 < k) (hkn : k < m + n) :
    P.lower.vertices[k]! ≠ P.upper.vertices[k]! := by
  have vertex_coord_sum :
    ∀ k < m + n + 1,
      (P.upper.vertices[k]!).1 + (P.upper.vertices[k]!).2 = k ∧
        (P.lower.vertices[k]!).1 + (P.lower.vertices[k]!).2 = k :=
    by refine fun k hk ↦ ⟨vertex_coord_sum _ ?_, vertex_coord_sum _ ?_⟩ <;> grind [vertices_length]
  have := P.touch_only_at_ends.symm
  simp_all
  intro h
  have := congr_arg List.toFinset this
  norm_num [Finset.ext_iff] at this
  grind

/-- A discrete function with step size `1` that is non-zero in an interval
must have constant sign. -/
lemma int_sign_persistence (f : ℕ → ℤ) (n : ℕ) (hstep : ∀ k < n, |f (k + 1) - f k| ≤ 1)
    (hnz : ∀ k, 0 < k → k < n → f k ≠ 0) :
    (∀ k, 0 < k → k < n → f k > 0) ∨ (∀ k, 0 < k → k < n → f k < 0) := by
  cases' em (∃ k, 0 < k ∧ k < n ∧ 0 < f k) with hk0 hk0
  · obtain ⟨k, hk_pos, hk_lt_n, hk_pos_f⟩ : ∃ k, 0 < k ∧ k < n ∧ 0 < f k := hk0
    have h_pos : ∀ j, 0 < j → j ≤ k → 0 < f j := by
      intro j hj_pos hj_le_k
      induction' hj_pos with j hj ih
      · contrapose! hk_pos_f
        induction' hj_le_k with j hj ih
        · exact hk_pos_f
        · cases lt_or_gt_of_ne (hnz j hj (Nat.lt_of_succ_lt hk_lt_n)) <;>
            linarith [ih hj (by omega), abs_le.mp (hstep j (by omega))]
      · refine lt_of_le_of_ne ?_ (Ne.symm (hnz _ (by omega) (by omega)))
        linarith [abs_le.mp (hstep j (by omega)), ih (by omega)]
    have h_pos : ∀ j, k ≤ j → j < n → 0 < f j := by
      intros j hj_le_k hj_lt_n
      induction' hj_le_k with j hj ih
      · omega
      · refine lt_of_le_of_ne ?_ (Ne.symm (hnz _ (Nat.succ_pos _) hj_lt_n))
        linarith [abs_le.mp (hstep j (Nat.lt_of_succ_lt hj_lt_n)), ih (Nat.lt_of_succ_lt hj_lt_n)]
    exact
      Or.inl fun j hj hj' ↦ if hjk : j ≤ k then by solve_by_elim else h_pos j (le_of_not_ge hjk) hj'
  · exact Or.inr fun k hk hk' ↦
        lt_of_le_of_ne (le_of_not_gt fun hk'' ↦ hk0 ⟨k, hk, hk', hk''⟩) (hnz k hk hk')

section YDiff

/-- The difference between the y-coordinates of the upper and lower paths at step `k`. -/
def y_diff (P : Polyomino m n) (k : ℕ) : ℤ :=
  let u := P.upper.vertices.getD k (0, 0)
  let l := P.lower.vertices.getD k (0, 0)
  (u.2 : ℤ) - (l.2 : ℤ)

/-- `y_diff` at `0` is `0`. -/
lemma y_diff_zero (P : Polyomino m n) : y_diff P 0 = 0 := by
  have h_first_vertex : P.upper.vertices[0]? = some (0, 0) ∧ P.lower.vertices[0]? = some (0, 0) := by
    unfold PolyominoPath.vertices
    exact ⟨by cases P.upper.steps <;> aesop, by cases P.lower.steps <;> aesop⟩
  unfold y_diff
  aesop

/-- `y_diff` at `m + n` is `0`. -/
lemma y_diff_last (P : Polyomino m n) : y_diff P (m + n) = 0 := by
  have h_vertices_end :
    P.upper.vertices.getLast? = some (m, n) ∧ P.lower.vertices.getLast? = some (m, n) := by
    have h_vertices : ∀ (p : PolyominoPath m n), p.vertices.getLast? = some (m, n) := by
      intro p
      have h_last_vertex : ∀ (p : PolyominoPath m n), p.vertices.getLast? = some (m, n) := by
        intro p
        have h_last_vertex :
          ∀ (x y : ℕ) (steps : List Bool),
            (PolyominoPath.vertices.aux x y steps).getLast? =
              some (x + steps.count false, y + steps.count true) := by
          intro x y steps
          induction' steps with b steps ih generalizing x y <;>
            simp_all [PolyominoPath.vertices.aux]
          cases b <;> simp_all [List.count] <;> grind
        convert h_last_vertex 0 0 p.steps using 1
        simp [p.count_east, p.count_north]
      exact h_last_vertex p
    exact ⟨h_vertices _, h_vertices _⟩
  have h_vertices_end :
    P.upper.vertices[m + n]? = some (m, n) ∧ P.lower.vertices[m + n]? = some (m, n) := by
    have h_vertices_end : ∀ (p : PolyominoPath m n), p.vertices.length = m + n + 1 :=
      vertices_length
    grind
  unfold y_diff
  aesop

/-- The step size of `y_diff` is at most `1`. -/
lemma y_diff_step (P : Polyomino m n) {k : ℕ} (hk : k < m + n) :
    |y_diff P (k + 1) - y_diff P k| ≤ 1 := by
  have h_diff :
    y_diff P (k + 1) - y_diff P k =
      ((P.upper.vertices[k + 1]!.2 : ℤ) - (P.lower.vertices[k + 1]!.2 : ℤ)) -
        ((P.upper.vertices[k]!.2 : ℤ) - (P.lower.vertices[k]!.2 : ℤ)) := by
    unfold y_diff
    simp_all only [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    rfl
  have h_step :
    ∀ p : PolyominoPath m n,
      ∀ k < m + n,
        (p.vertices[k + 1]!).2 = (p.vertices[k]!).2 ∨
          (p.vertices[k + 1]!).2 = (p.vertices[k]!).2 + 1 :=
    fun p k a ↦ p.y_coords_step a
  cases h_step P.upper k hk <;> cases h_step P.lower k hk <;> simp_all

/-- `y_diff` is non-zero for intermediate steps. -/
lemma y_diff_nonzero (P : Polyomino m n) (hk : 0 < k) (hkn : k < m + n) : y_diff P k ≠ 0 := by
  have h_not_equal : ∀ k, 0 < k → k < m + n → P.upper.vertices[k]! ≠ P.lower.vertices[k]! :=
    fun k a a_1 ↦ Ne.symm (vertex_ne_of_touch_only_at_ends P a a_1)
  have h_y_neq : (P.upper.vertices[k]!).2 ≠ (P.lower.vertices[k]!).2 := by
    refine fun h ↦ h_not_equal k hk hkn <| Prod.ext ?_ h
    grind [vertices_length, vertex_coord_sum]
  exact sub_ne_zero_of_ne <| by simpa using h_y_neq

/-- Definition of `y_coords` for a list of steps. -/
def y_coords_list (l : List Bool) : List ℕ :=
  (PolyominoPath.vertices.aux 0 0 l).map Prod.snd

/-- Recurrence relation for `y_coords_list` with a North step. -/
lemma y_coords_list_cons_true (bs : List Bool) :
    y_coords_list (true :: bs) = 0 :: (y_coords_list bs).map (· + 1) := by
  simp [y_coords_list, PolyominoPath.vertices.aux]
  have h_aux :
    ∀ (x y : ℕ) (bs : List Bool),
      PolyominoPath.vertices.aux x (y + 1) bs =
        (PolyominoPath.vertices.aux x y bs).map (fun p ↦ (p.1, p.2 + 1)) := by
    intros x y bs
    induction' bs with b bs ih generalizing x y <;> simp_all [PolyominoPath.vertices.aux]
    grind
  aesop

/-- Recurrence for sum of `y_coords` with a North step. -/
lemma sum_y_coords_list_cons_true (bs : List Bool) :
    (y_coords_list (true :: bs)).sum = (y_coords_list bs).sum + (y_coords_list bs).length := by
  have h_y_coords_list_true : y_coords_list (true :: bs) = 0 :: (y_coords_list bs).map (· + 1) :=
    y_coords_list_cons_true bs
  simp [h_y_coords_list_true, List.sum_map_add]

/-- The difference between sum of y-coordinates and area for a list of steps.
-/
lemma sum_y_coords_sub_areaUnder_list (l : List Bool) :
    ((y_coords_list l).sum : ℤ) - areaUnder_list l = (l.count true) * (l.count true + 1) / 2 := by
  induction' l with b bs ih
  · decide
  cases b
  · simp_all [y_coords_list, areaUnder_list]
    simp [PolyominoPath.vertices.aux, areaUnder_list.aux]
    have h_vertices_shift :
      ∀ (bs : List Bool) (x y : ℕ),
        (PolyominoPath.vertices.aux (x + 1) y bs).map Prod.snd =
          (PolyominoPath.vertices.aux x y bs).map Prod.snd := by
      intro bs x y
      induction' bs with b bs ih generalizing x y <;> simp_all [PolyominoPath.vertices.aux]
      cases b <;> simp_all
    have h := congrArg (List.map (fun (n : ℕ) ↦ (↑n : ℤ))) (h_vertices_shift bs 0 0)
    simp only [List.map_map] at h
    have h2 := congrArg List.sum h
    simp only at h2 ⊢
    linarith
  · simp_all [y_coords_list, areaUnder_list]
    have h_split :
      ((PolyominoPath.vertices.aux 0 0 (true :: bs)).map (Nat.cast ∘ Prod.snd)).sum =
          ((PolyominoPath.vertices.aux 0 0 bs).map (Nat.cast ∘ Prod.snd)).sum +
            (PolyominoPath.vertices.aux 0 0 bs).length ∧
        (areaUnder_list.aux 0 (true :: bs)) = (areaUnder_list.aux 0 bs) + (bs.count false) := by
      apply And.intro
      · convert sum_y_coords_list_cons_true bs using 1
        unfold y_coords_list
        aesop
      · have h_split :
          ∀ y bs, areaUnder_list.aux (y + 1) bs = areaUnder_list.aux y bs + bs.count false := by
          intros y bs
          induction bs generalizing y <;> simp_all [areaUnder_list.aux]
          grind
        exact h_split 0 bs
    have h_vertices_length :
      ∀ (steps : List Bool), (PolyominoPath.vertices.aux 0 0 steps).length = steps.length + 1 := by
      intro steps
      induction steps <;> simp [*, PolyominoPath.vertices.aux]
      have h_vertices_length :
        ∀ (x y : ℕ) (steps : List Bool),
          (PolyominoPath.vertices.aux x y steps).length = steps.length + 1 := by
        intros x y steps
        induction' steps with b bs ih generalizing x y <;> simp [*, PolyominoPath.vertices.aux]
      exact h_vertices_length _ _ _
    simp_all [add_assoc, add_comm, add_left_comm, sub_eq_iff_eq_add]
    rw [← @Int.cast_inj ℚ] at *
    norm_num at *
    rw [Int.cast_div] at * <;> norm_num at *
    · convert congr_arg (fun x : ℚ ↦ x + List.length bs + 1) ih using 1
      · convert h_split.1 using 1
        norm_num [add_comm, add_left_comm, add_assoc, List.sum_map_mul_right, ← @Nat.cast_inj ℚ]
        convert Iff.rfl
      · have : (bs.length : ℚ) = bs.count true + bs.count false := by
          norm_cast
          rw [List.length_eq_countP_add_countP]
          congr
          ext x
          by_cases h : x = true <;> simp [h]
        rw [this]
        ring
    · exact Int.two_dvd_mul_add_one ↑(bs.count true)
    · exact_mod_cast Nat.dvd_of_mod_eq_zero (by norm_num [Nat.add_mod, Nat.mod_two_of_bodd])

/-- The difference between the sum of y-coordinates and the area is `n(n+1)/2`. -/
lemma sum_y_sub_area_eq (p : PolyominoPath m n) :
    (p.y_coords.sum : ℤ) - p.areaUnder = n * (n + 1) / 2 := by
  convert sum_y_coords_sub_areaUnder_list p.steps using 1
  · unfold PolyominoPath.areaUnder areaUnder_list
    congr
    convert rfl
    funext y l
    induction' l with b bs ih generalizing y
    aesop
    cases b <;> simp [*, areaUnder_list.aux, PolyominoPath.areaUnder.aux]
  · rw [p.count_north]

/-- The sum of `y_diff` equals the area of the polyomino. -/
lemma sum_y_diff_eq_area (P : Polyomino m n) :
    ((List.range (m + n + 1)).map (y_diff P)).sum = (P.area' : ℤ) := by
  have h_diff :
    ((List.range (m + n + 1)).map (y_diff P)).sum =
      (P.upper.vertices.map (fun v ↦ v.2 : ℕ × ℕ → ℤ)).sum -
        (P.lower.vertices.map (fun v ↦ v.2 : ℕ × ℕ → ℤ)).sum := by
    have h_split_sum :
      ((List.range (m + n + 1)).map
            (fun k ↦ (P.upper.vertices[k]!.2 : ℤ) - (P.lower.vertices[k]!.2 : ℤ))).sum =
        (P.upper.vertices.map (fun v ↦ v.2 : ℕ × ℕ → ℤ)).sum -
          (P.lower.vertices.map (fun v ↦ v.2 : ℕ × ℕ → ℤ)).sum := by
      have h_split_sum :
        ∀ (l : List (ℕ × ℕ)) (l' : List (ℕ × ℕ)),
          l.length = l'.length →
            ((List.range l.length).map (fun (k : ℕ) ↦ (l[k]!.2 : ℤ) - (l'[k]!.2 : ℤ))).sum =
              (l.map (fun (v : ℕ × ℕ) ↦ (v.2 : ℤ))).sum -
                (l'.map (fun (v : ℕ × ℕ) ↦ (v.2 : ℤ))).sum := by
        intros l l' h_len
        induction' l with hd tl ih generalizing l'
        · cases l' <;> trivial
        · rcases l' with (_ | ⟨hd', tl'⟩) <;> norm_num [List.range_succ_eq_map] at *
          convert congr_arg (fun x : ℤ ↦ (hd.2 : ℤ) - hd'.2 + x) (ih tl' h_len) using 1
          ring
      convert h_split_sum P.upper.vertices P.lower.vertices _
      · exact (vertices_length P.upper).symm
      · rw [vertices_length, vertices_length]
    unfold y_diff
    aesop
  have h_sum_y_sub_area_eq :
    (P.upper.vertices.map (fun v ↦ v.2 : ℕ × ℕ → ℤ)).sum = P.upper.areaUnder + n * (n + 1) / 2 ∧
      (P.lower.vertices.map (fun v ↦ v.2 : ℕ × ℕ → ℤ)).sum = P.lower.areaUnder + n * (n + 1) / 2 := by
    have h_sum_y_sub_area_eq :
      ∀ (p : PolyominoPath m n),
        (p.vertices.map (fun v ↦ v.2 : ℕ × ℕ → ℤ)).sum - p.areaUnder = n * (n + 1) / 2 := by
      intro p
      convert sum_y_sub_area_eq p using 1
      unfold PolyominoPath.y_coords
      aesop
    grind
  rw [h_diff, h_sum_y_sub_area_eq.1, h_sum_y_sub_area_eq.2]
  ring_nf
  refine sub_eq_of_eq_add ?_
  rw [show P.area' = P.upper.areaUnder - P.lower.areaUnder from rfl]
  have := P.upper_above_lower
  omega

/-- The upper path is strictly above the lower path for all intermediate steps.
No separate positivity hypothesis on `m` or `n` is needed: the bounds
`0 < k < m + n` already give the required nonempty intermediate range. -/
lemma y_diff_pos (P : Polyomino m n) (hk : 0 < k) (hkn : k < m + n) : y_diff P k > 0 := by
  have h_sign : (∀ k > 0, k < m + n → y_diff P k > 0) ∨ (∀ k > 0, k < m + n → y_diff P k < 0) :=
    int_sign_persistence _ _ (fun k a ↦ y_diff_step P a) (fun k a a_1 ↦ y_diff_nonzero P a a_1)
  cases' h_sign with h_pos h_neg
  · exact h_pos k hk hkn
  · have h_sum_neg : ((List.range (m + n + 1)).map (y_diff P)).sum < 0 := by
      have h_sum_neg :
        ((List.range (m + n + 1)).map (y_diff P)).sum =
          (y_diff P 0) + (∑ k ∈ Finset.Ico 1 (m + n), y_diff P k) + (y_diff P (m + n)) := by
        rw [Finset.sum_Ico_eq_sub _] <;> norm_num [List.range_succ_eq_map]
        · induction (m + n) <;> simp_all [Finset.sum_range_succ, List.range_succ]
          omega
        · grind
      have : ∑ k ∈ Finset.Ico 1 (m + n), y_diff P k < 0 :=
        Finset.sum_neg (fun x hx ↦ h_neg x (Finset.mem_Ico.mp hx |>.1) (Finset.mem_Ico.mp hx |>.2))
          (Finset.nonempty_Ico.mpr (by omega))
      have := y_diff_zero P
      have := y_diff_last P
      omega
    refine False.elim <| h_sum_neg.not_ge ?_
    rw [sum_y_diff_eq_area]
    exact Nat.cast_nonneg _

end YDiff
