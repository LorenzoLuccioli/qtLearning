import Formalization.Poly3.toPoly

variable {n m : ℕ}

section Area

/-- The `Poly3.area` formula matches the area of the associated polyomino. -/
theorem Poly3.toPolyomino_area (p : Poly3 n) : p.toPolyomino.area = p.area := by
  unfold Poly3.area Polyomino.area Polyomino.area'
  rw [show p.toPolyomino.upper.areaUnder = p.u1 + p.u2 + n from ?_,
    show p.toPolyomino.lower.areaUnder = p.l1 + p.l2 from ?_]
  omega
  · convert Poly3.lower_area_eq p
  · convert Poly3.upper_area_eq p

/-- The `Polyomino.area` formula matches the area of the associated Poly3. -/
theorem Polyomino.toPoly3_area (P : Polyomino 3 n) : P.toPoly3.area = P.area := by
  rw [← Poly3.toPolyomino_area, toPoly3_toPolyomino]

end Area

section Bounce

/-- For any `Poly3 n`, `n` must be positive. -/
lemma Poly3.n_pos (p : Poly3 n) : n > 0 := by
  by_contra h
  cases p
  aesop  (simp_config := { decide := true })

/-- The heights of the upper path of a `Poly3` polyomino are `[u1, u2, n]`. -/
lemma Poly3.u_heights_eq (p : Poly3 n) : p.toPolyomino.upper.get_heights = [p.u1, p.u2, n] := by
  convert PolyominoPath.get_heights_eq_get_east_step_heights p.toPolyomino.upper
  rw [show
      p.toPolyomino.upper.steps =
        List.replicate p.u1 true ++ [false] ++ List.replicate (p.u2 - p.u1) true ++ [false] ++
            List.replicate (n - p.u2) true ++
          [false]
      from rfl]
    -- By definition of `get_east_step_heights`, we can compute the heights step by step.
  have h_heights :
    get_east_step_heights
        (List.replicate p.u1 true ++ [false] ++ List.replicate (p.u2 - p.u1) true ++ [false] ++
            List.replicate (n - p.u2) true ++
          [false]) =
      p.u1 ::
        (get_east_step_heights
              (List.replicate (p.u2 - p.u1) true ++ [false] ++ List.replicate (n - p.u2) true ++
                [false])).map
          (· + p.u1) := by
    convert get_east_step_heights_suffix p.u1 _ using 1
    simp [List.append_assoc]
  have h_heights2 :
    get_east_step_heights
        (List.replicate (p.u2 - p.u1) true ++ [false] ++ List.replicate (n - p.u2) true ++
          [false]) =
      (p.u2 - p.u1) ::
        (get_east_step_heights (List.replicate (n - p.u2) true ++ [false])).map
          (· + (p.u2 - p.u1)) := by
    convert get_east_step_heights_suffix (p.u2 - p.u1) _ using 1
    rw [List.append_assoc]
  have h_heights3 :
    get_east_step_heights (List.replicate (n - p.u2) true ++ [false]) =
      (n - p.u2) :: (get_east_step_heights []).map (· + (n - p.u2)) := by
    convert get_east_step_heights_suffix (n - p.u2) [] using 1
    grind
  simp_all +decide [List.map]
  have := p.u_sorted
  have := p.u2_le_n
  omega

/-- Explicit values for the heights of the upper path at each index. -/
lemma Poly3.u_heights_getD (p : Poly3 n) (i : ℕ) :
    p.toPolyomino.upper.get_heights.getD i 0 =
      if i = 0 then p.u1 else if i = 1 then p.u2 else if i = 2 then n else 0 := by
  convert congr_arg (fun l : List ℕ ↦ l.getD i 0) (Poly3.u_heights_eq p) using 1
  rcases i with (_ | _ | _ | i) <;> simp +arith

/-- A simpler, non-tail-recursive definition of `get_verticals` and its
equivalence to the original. -/
def get_verticals_simple (x : ℕ) : List Bool → List ℕ
  | [] => []
  | true :: bs => x :: get_verticals_simple x bs
  | false :: bs => get_verticals_simple (x + 1) bs

lemma PolyominoPath.get_verticals_eq_simple (p : PolyominoPath m n) :
    p.get_verticals = get_verticals_simple 0 p.steps := by
  have h_get_verticals :
    ∀ (x : ℕ) (acc : List ℕ) (steps : List Bool),
      get_verticals.aux x acc steps = acc.reverse ++ get_verticals_simple x steps := by
    -- We'll use induction on the steps list to prove the equality.
    intro x acc steps
    induction' steps with b bs ih generalizing x acc
    · simp [PolyominoPath.get_verticals.aux, get_verticals_simple]
    · cases b <;> simp_all [get_verticals_simple]
      · convert ih (x + 1) (acc) using 1
      · convert ih x (x :: acc) using 1
        simp [List.reverse_cons]
  convert h_get_verticals 0 [] p.steps using 1

/-- `get_verticals_simple` distributes over list append, adjusting the starting x-coordinate by
the number of East steps in the first list.
-/
lemma get_verticals_simple_append (x : ℕ) (l1 l2 : List Bool) :
    get_verticals_simple x (l1 ++ l2) =
      get_verticals_simple x l1 ++ get_verticals_simple (x + l1.count false) l2 := by
  induction' l1 with b l1 ih generalizing x <;> simp_all +decide [List.count_cons]
  · rfl
  · cases b <;> simp_all +decide [get_verticals_simple]
    ac_rfl

/-- `get_verticals_simple` on a list of `true`s returns a list of the current
x-coordinate repeated. -/
lemma get_verticals_simple_replicate_true (x k : ℕ) :
    get_verticals_simple x (List.replicate k true) = List.replicate k x := by
  induction k <;> simp [List.replicate] at *
  aesop
  expose_names
  exact (List.ext_getElem? (congrFun (congrArg getElem? (congrArg (List.cons x) h.symm)))).symm

/-- Simplification lemma for `get_verticals_simple` on a block of North steps followed
by an East step. -/
lemma get_verticals_simple_step (x k : ℕ) (rest : List Bool) :
    get_verticals_simple x (List.replicate k true ++ [false] ++ rest) =
      List.replicate k x ++ get_verticals_simple (x + 1) rest := by
  induction k <;> simp_all [List.replicate]
  · exact rfl
  · expose_names
    exact (List.ext_getElem? (congrFun (congrArg getElem? (congrArg (List.cons x) h.symm)))).symm

/-- The vertical steps of the lower path of a `Poly3` polyomino are `1`s, then `2`s, then `3`s. -/
lemma Poly3.l_verticals_eq (p : Poly3 n) :
    p.toPolyomino.lower.get_verticals =
      List.replicate p.l1 1 ++ List.replicate (p.l2 - p.l1) 2 ++ List.replicate (n - p.l2) 3 := by
  erw [PolyominoPath.get_verticals_eq_simple]
  convert get_verticals_simple_step 1 p.l1 _ using 1
  convert get_verticals_simple_step 0 0 _ using 1
  simp +zetaDelta at *
  congr! 1
  induction p.l2 - p.l1 <;> simp_all [List.replicate]
  · induction n - p.l2 <;> simp_all +decide [List.replicate]
    exact rfl
  · exact rfl

/-- Explicit values for the vertical steps of the lower path at each index `y`. -/
lemma Poly3.l_verticals_getD (p : Poly3 n) (y : ℕ) :
    p.toPolyomino.lower.get_verticals.getD y 0 =
      if y < p.l1 then 1 else if y < p.l2 then 2 else if y < n then 3 else 0 := by
  convert congr_arg (fun l ↦ l.getD y 0) (Poly3.l_verticals_eq p) using 1
  split_ifs <;> simp_all
  · grind
  · grind
  · grind
  · rw [List.getElem?_eq_none] <;> norm_num
    have := p.u2_le_n
    have := p.l2_lt_u2
    have := p.l_sorted
    omega

/-- The x-coordinate of the first bounce step depends on whether `u1 > l2`. -/
lemma Poly3.bounce_step1_next_x (p : Poly3 n) :
    let next_y := p.u1
    let next_x :=
      if next_y > 0 ∧ next_y - 1 < n then p.toPolyomino.lower.get_verticals.getD (next_y - 1) 0
      else 1
    next_x = if p.u1 > p.l2 then 3 else 2 := by
  have := p.u_sorted
  have := p.l_sorted
  have := p.l1_lt_u1
  have := p.l2_lt_u2
  have := p.u2_le_n
  convert Poly3.l_verticals_getD p (p.u1 - 1) using 1
  · have h_pos : 0 < p.u1 := by omega
    have h_lt_n : p.u1 - 1 < n := by omega
    aesop
  · split_ifs <;> omega

/-- Helper lemma: if `u1 ≤ l2`, the x-coordinate of the second bounce step is 3. -/
lemma Poly3.bounce_step2_next_x_case1 (p : Poly3 n) :
    p.toPolyomino.lower.get_verticals.getD (p.u2 - 1) 0 = 3 := by
  have := p.u_sorted
  have := p.l_sorted
  have := p.l1_lt_u1
  have := p.l2_lt_u2
  have := p.u2_le_n
  convert Poly3.l_verticals_getD p (p.u2 - 1) using 1
  rw [if_neg, if_neg, if_pos] <;> omega

/-- Helper lemma: if `u1 > l2`, the x-coordinate of the first bounce step is 3. -/
lemma Poly3.bounce_step1_next_x_case2 (p : Poly3 n) (h : p.u1 > p.l2) :
    p.toPolyomino.lower.get_verticals.getD (p.u1 - 1) 0 = 3 := by
  have := p.u_sorted
  have := p.l_sorted
  have := p.l1_lt_u1
  have := p.l2_lt_u2
  have := p.u2_le_n
  rw [Poly3.l_verticals_getD]
  split_ifs <;> omega

/-- Helper lemma: the x-coordinate of the bounce step at height `n-1` is 3. -/
lemma Poly3.bounce_step3_next_x (p : Poly3 n) :
    p.toPolyomino.lower.get_verticals.getD (n - 1) 0 = 3 := by
  have := p.u_sorted
  have := p.l_sorted
  have := p.l1_lt_u1
  have := p.l2_lt_u2
  have := p.u2_le_n
  rw [Poly3.l_verticals_getD]
  split_ifs <;> omega

/-- The bounce statistic for `Poly3` when `u1 ≤ l2`. -/
lemma Poly3.bounce_val_case1 (p : Poly3 n) (h : p.u1 ≤ p.l2) :
    p.toPolyomino.bounce' = 3 * n - p.u1 - p.u2 + 3 := by
  unfold Polyomino.bounce' Polyomino.bounce'.loop
  rcases p with ⟨u1, u2, l1, l2, h1, h2, h3, h4, h5⟩
  erw [Poly3.u_heights_eq, Poly3.l_verticals_eq] at *
  simp at h
  have : 1 ≤ u1 := by omega
  have : ¬u1 = 0 := by omega
  have : ¬n = 0 := by omega
  have : u1 - 1 < n := by omega
  have : ¬u1 - 1 < l1 := by omega
  have : u1 - 1 - l1 < l2 - l1 := by omega
  have : 1 ≤ u2 := by omega
  have : u2 - 1 < n := by omega
  have : ¬u2 - 1 < l1 := by omega
  have : ¬u2 - 1 - l1 < l2 - l1 := by omega
  have : u2 - 1 - l1 - (l2 - l1) < n - l2 := by omega
  simp [*, List.getElem?_append]
  unfold Polyomino.bounce'.loop
  simp +arith [*, List.getElem?_append]
  unfold Polyomino.bounce'.loop
  simp [*, List.getElem?_append, List.getElem?_replicate]
  split_ifs <;> try omega
  unfold Polyomino.bounce'.loop
  simp [*]
  omega

/-- The bounce statistic for `Poly3` when `u1 > l2`. -/
lemma Poly3.bounce_val_case2 (p : Poly3 n) (h : p.u1 > p.l2) :
    p.toPolyomino.bounce' = 2 * n - p.u1 + 2 := by
  have := p.u_sorted
  have := p.u2_le_n
  have h_bounce_step1 : p.toPolyomino.lower.get_verticals.getD (p.u1 - 1) 0 = 3 :=
    bounce_step1_next_x_case2 p h
  have h_bounce_step2 : p.toPolyomino.lower.get_verticals.getD (n - 1) 0 = 3 :=
    bounce_step3_next_x p
  have h_bounce_step3 :
    (if p.u1 > 0 ∧ p.u1 - 1 < n then p.toPolyomino.lower.get_verticals.getD (p.u1 - 1) 0 else 1) =
      3 := by
    have h_bounce_step1 : p.u1 - 1 < n := by omega
    aesop
  rw [Polyomino.bounce']
  unfold Polyomino.bounce'.loop
  simp_all only [gt_iff_lt, List.getD_eq_getElem?_getD, ite_eq_left_iff, not_and, not_lt,
    OfNat.one_ne_ofNat, imp_false, Classical.not_imp, not_le, OfNat.ofNat_ne_zero, false_or,
    ge_iff_le, Nat.not_ofNat_le_one, nonpos_iff_eq_zero, and_self, ↓reduceIte, zero_lt_one,
    tsub_self, Nat.ofNat_pos, ite_eq_right_iff, and_imp, Nat.reduceAdd, tsub_zero, mul_one,
    zero_add]
  rw [show p.toPolyomino.upper.get_heights = [p.u1, p.u2, n] from ?_]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos,
    getElem?_pos, List.getElem_cons_zero, Option.getD_some, h_bounce_step3, h_bounce_step1,
    OfNat.ofNat_ne_one, imp_false, not_true_eq_false, false_and, ↓reduceIte, and_self,
    Nat.add_one_sub_one]
  · unfold Polyomino.bounce'.loop
    simp [h_bounce_step2]
    unfold Polyomino.bounce'.loop
    simp
    grind
  · exact u_heights_eq p

/-- The `Poly3.bounce` formula matches the bounce of the associated polyomino. -/
theorem Poly3.toPolyomino_bounce (p : Poly3 n) : p.toPolyomino.bounce = p.bounce := by
  have := p.u_sorted
  have := p.u2_le_n
  unfold Polyomino.bounce
  by_cases h_case : p.u1 ≤ p.l2
  · rw [Poly3.bounce, Poly3.bounce_val_case1 p h_case, if_pos h_case]
    omega
  · -- By definition of `bounce`, we know that if `p.u1 > p.l2`, then `p.bounce = n - p.u1`.
    have h_bounce_gt : p.bounce = n - p.u1 := if_neg h_case
    rw [h_bounce_gt, Poly3.bounce_val_case2 p (not_le.mp h_case)]
    grind

/-- The `Polyomino.bounce` formula matches the bounce of the associated Poly3. -/
theorem Polyomino.toPoly3_bounce (P : Polyomino 3 n) : P.toPoly3.bounce = P.bounce := by
  rw [← Poly3.toPolyomino_bounce, toPoly3_toPolyomino]

end Bounce
