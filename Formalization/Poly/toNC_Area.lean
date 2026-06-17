import Formalization.Noncrossing.Stats
import Formalization.Poly.toNC

variable {m n k : ℕ}

lemma Psi_lower_minus_upper_x (P : NC (N m n) m) [NeZero m] (k : ℕ) (hk : k < n) :
    Psi_lower_x P (k + 1) - Psi_upper_x P k =
      block_max
          (P.sorted_blocks[k]'(by
              rw [sorted_blocks_length P]
              omega)) -
        ((P.sorted_blocks.take k).map Finset.card).sum := by
  unfold Psi_lower_x Psi_upper_x
  apply Nat.sub_eq_of_eq_add
  rw [show
      List.foldl (fun acc B ↦ acc + B.card) 0 (List.take k P.sorted_blocks) =
        (List.map Finset.card (List.take k P.sorted_blocks)).sum
      from ?_]
  · rw [tsub_add_tsub_cancel]
    · grind
    · have h_card_le_max :
        (List.map Finset.card (List.take (k + 1) P.sorted_blocks)).sum ≤
          block_max
            (P.sorted_blocks.get
              ⟨k, by
                rw [sorted_blocks_length P]
                exact hk⟩) := by
        convert sum_card_le_max_of_sorted_blocks P k hk using 1
        induction' (List.take (k + 1) P.sorted_blocks) using List.reverseRecOn with _ _ ih <;>
          simp +decide [*]
      grind
    · have h_card_ge_one : ∀ B ∈ P.sorted_blocks, 1 ≤ B.card := by
        exact fun B hB ↦
          Finset.card_pos.mpr <|
            P.nonempty_of_mem_parts <| by
              unfold NC.sorted_blocks at hB
              aesop
      have h_card_ge_one :
        ∀ {l : List (Finset ℕ)}, (∀ B ∈ l, 1 ≤ B.card) → l.length ≤ (List.map Finset.card l).sum :=
        by exact fun {l} hl ↦ by simpa using List.sum_le_sum fun x hx ↦ Nat.succ_le_of_lt (hl x hx)
      refine' le_trans _ (h_card_ge_one _)
      · rw [List.length_take, sorted_blocks_length P]
        omega
      · exact fun B hB ↦ ‹∀ B ∈ P.sorted_blocks, 1 ≤ B.card› B <| List.mem_of_mem_take hB
  · induction' (List.take k P.sorted_blocks) using List.reverseRecOn with _ _ ih <;>
      simp +decide [*]

lemma Psi_lower_verticals_sum (P : NC (N m n) m) [NeZero m] (hn : n > 0) :
    (Psi_lower_path P hn).get_verticals.sum =
      ((List.range n).map (fun k ↦ Psi_lower_x P (k + 1))).sum := by
  refine' congr_arg _ (List.ext_get _ _)
  · unfold Psi_lower_path
    simp +decide [PolyominoPath.get_verticals]
    have h_length :
      (PolyominoPath.get_verticals.aux 0 [] (Psi_lower_steps P)).length =
        (Psi_lower_steps P).count true := by
      induction' Psi_lower_steps P using List.reverseRecOn with steps ih <;> simp_all +decide
      cases ih <;> simp_all +decide
      · have h_append_false :
          ∀ (x : ℕ) (acc : List ℕ) (steps : List Bool),
            (PolyominoPath.get_verticals.aux x acc (steps ++ [false])).length =
              (PolyominoPath.get_verticals.aux x acc steps).length := by
          intros x acc steps
          induction' steps with steps ih generalizing x acc <;>
            simp_all +decide [PolyominoPath.get_verticals.aux]
          cases steps <;> simp_all +decide [PolyominoPath.get_verticals.aux]
        rw [h_append_false,
          ‹(PolyominoPath.get_verticals.aux 0 [] steps).length = List.count true steps›]
      · have h_append_true :
          ∀ (steps : List Bool) (x : ℕ) (acc : List ℕ),
            (PolyominoPath.get_verticals.aux x acc (steps ++ [true])).length =
              (PolyominoPath.get_verticals.aux x acc steps).length + 1 := by
          intros steps x acc
          induction' steps with steps ih generalizing x acc <;>
            simp_all +decide [PolyominoPath.get_verticals.aux]
          cases steps <;> simp_all +decide [PolyominoPath.get_verticals.aux]
        rw [h_append_true,
          ‹(PolyominoPath.get_verticals.aux 0 [] steps).length = List.count true steps›]
    rw [h_length, Psi_lower_steps_count_north]
  · intros k hk₁ hk₂
    have := Psi_lower_get_verticals_eq P hn k ?_ <;> simp_all +decide

lemma Psi_upper_verticals_sum (P : NC (N m n) m) [NeZero m] :
    (Psi_upper_path P).get_verticals.sum = ((List.range n).map (fun k ↦ Psi_upper_x P k)).sum := by
  refine' congr_arg _ (List.ext_get _ _)
  · have h_count_true : (Psi_upper_path P).steps.count true = n := by grind +suggestions
    convert PolyominoPath_get_verticals_eq_list (Psi_upper_path P) using 1
    constructor <;> intro h <;> simp_all +decide [PolyominoPath_get_verticals_eq_list]
    have h_get_verticals_list_length :
      ∀ (l : List Bool), (get_verticals_list l).length = l.count true := by
      intro l
      induction' l with b l ih
      · rfl
      · cases b <;> simp +decide [*, get_verticals_list]
    rw [h_get_verticals_list_length, h_count_true]
  · intros k hk₁ hk₂
    have := Psi_upper_get_verticals_eq P k (by simpa using hk₂)
    aesop

lemma Psi_area'_eq_sum_diff (P : NC (N m n) m) [NeZero m] (hn : n > 0) :
    (Psi P).area' = ((List.range n).map (fun k ↦ Psi_lower_x P (k + 1) - Psi_upper_x P k)).sum := by
  have h_area :
    (Psi P).area' =
      (Psi_lower_path P hn).get_verticals.sum - (Psi_upper_path P).get_verticals.sum := by
    unfold Polyomino.area'
    conv_lhs => rw [show Psi P = ⟨Psi_upper_path P, Psi_lower_path P hn, _, _⟩ from dif_pos hn]
    grind +suggestions
  rw [h_area, Psi_lower_verticals_sum P hn, Psi_upper_verticals_sum P]
  rw [Nat.sub_eq_of_eq_add]
  rw [← List.sum_map_add]
  exact congr_arg _
      (List.map_congr_left fun x hx ↦ by
        rw [Nat.sub_add_cancel (Psi_upper_vertical_le_lower_vertical P x (List.mem_range.mp hx))])

lemma Psi_sum_diff_eq_sum_block_max (P : NC (N m n) m) [NeZero m] :
    ((List.range n).map (fun k ↦ Psi_lower_x P (k + 1) - Psi_upper_x P k)).sum =
      (List.ofFn
          (fun (i : Fin n) ↦
            block_max
                (P.sorted_blocks[i.val]'(by
                    rw [sorted_blocks_length P]
                    exact i.isLt)) -
              ((P.sorted_blocks.take i.val).map Finset.card).sum)).sum := by
  refine' congr_arg _ (List.ext_get _ _) <;> simp +decide
  convert Psi_lower_minus_upper_x P using 1
  aesop

lemma NC_area'_sum_eq (P : NC (N m n) m) [NeZero m] :
    (List.ofFn
          (fun (i : Fin n) ↦
            block_max
                (P.sorted_blocks[i.val]'(by
                    rw [sorted_blocks_length P]
                    exact i.isLt)) -
              ((P.sorted_blocks.take i.val).map Finset.card).sum)).sum =
      NC.area' P + N m n := by
  unfold NC.area'
  rw [tsub_add_cancel_of_le]
  · refine' congr_arg List.sum (List.ext_get _ _)
    · simp +decide [sorted_blocks_length P]
    · simp +decide [block_max]
  · have := P.FP.sum_card_parts
    simp_all +decide [NC.sorted_blocks]
    have h_sum_ge_N :
      ∀ B ∈ P.sorted_blocks,
        (if h : B.Nonempty then B.max' h else 0) -
            ((P.sorted_blocks.take (List.idxOf B P.sorted_blocks)).map Finset.card |>.sum) ≥
          B.card := by
      intro B hB
      have h_max_ge_card :
        (if h : B.Nonempty then B.max' h else 0) ≥
          B.card + ((P.sorted_blocks.take (List.idxOf B P.sorted_blocks)).map Finset.card |>.sum) := by
        have h_max_ge_card :
          (if h : B.Nonempty then B.max' h else 0) ≥
            B.card +
              (Finset.sum (P.sorted_blocks.take (List.idxOf B P.sorted_blocks) |>.toFinset)
                Finset.card) := by
          have h_max_ge_card :
            Finset.card
                (B ∪ (P.sorted_blocks.take (List.idxOf B P.sorted_blocks) |>.toFinset).biUnion id) ≤
              (if h : B.Nonempty then B.max' h else 0) := by
            have h_max_ge_card :
              ∀
                x ∈
                  B ∪ (P.sorted_blocks.take (List.idxOf B P.sorted_blocks) |>.toFinset).biUnion id,
                x ≤ (if h : B.Nonempty then B.max' h else 0) := by
              intro x hx
              by_cases hx_B : x ∈ B
              · split_ifs <;> simp_all +decide [Finset.le_max']
              · have h_max_ge_card :
                  ∀ B' ∈ P.sorted_blocks.take (List.idxOf B P.sorted_blocks),
                    ∀ x ∈ B', x < (if h : B.Nonempty then B.max' h else 0) := by
                  intros B' hB' x hx'
                  have h_max_ge_card : block_max B' < block_max B := by
                    have h_max_ge_card :
                      ∀ {l : List (Finset ℕ)},
                        List.Pairwise (fun B B' ↦ block_max B < block_max B') l →
                          ∀ B' ∈ l,
                            ∀ B ∈ l,
                              List.idxOf B' l < List.idxOf B l → block_max B' < block_max B := by
                      intros l hl B' hB' B hB hidx
                      induction' l with hd tl ih generalizing B' B <;>
                        simp_all +decide [List.pairwise_cons]
                      grind
                    apply h_max_ge_card
                    any_goals exact P.sorted_blocks
                    · convert sorted_blocks_maxima_sorted P using 1
                      rw [List.pairwise_map]
                    · exact List.mem_of_mem_take hB'
                    · assumption
                    · have := List.idxOf_lt_length_iff.mpr hB'
                      simp_all +decide
                      rw [← List.take_append_drop (List.idxOf B P.sorted_blocks) P.sorted_blocks,
                        List.idxOf_append]
                      aesop
                  have h_max_ge_card : x ≤ block_max B' := by
                    have h_max_ge_card : ∀ x ∈ B', x ≤ block_max B' := by
                      intros x hx'
                      have h_max_ge_card : x ≤ Finset.max' B' (by exact ⟨_, hx'⟩) := by
                        exact Finset.le_max' _ _ hx'
                      generalize_proofs at *
                      unfold block_max
                      aesop
                    exact h_max_ge_card x hx'
                  exact lt_of_le_of_lt h_max_ge_card ‹_›
                exact le_of_lt
                    (h_max_ge_card _
                      (List.mem_toFinset.mp
                        (Finset.mem_biUnion.mp
                              (Finset.mem_union.mp hx |> Or.resolve_left <| by aesop) |>
                            Classical.choose_spec |>
                          And.left))
                      _
                      (Finset.mem_biUnion.mp
                            (Finset.mem_union.mp hx |> Or.resolve_left <| by aesop) |>
                          Classical.choose_spec |>
                        And.right))
            have h_max_ge_card :
              (B ∪ (P.sorted_blocks.take (List.idxOf B P.sorted_blocks) |>.toFinset).biUnion id) ⊆
                Finset.Icc 1 (if h : B.Nonempty then B.max' h else 0) := by
              intros x hx
              have hx_le : x ≤ (if h : B.Nonempty then B.max' h else 0) := h_max_ge_card x hx
              have hx_ge : 1 ≤ x := by
                have hx_ge : ∀ B ∈ P.parts, ∀ x ∈ B, 1 ≤ x := by
                  intros B hB x hx
                  exact (by
                      exact Finset.mem_Icc.mp
                            (P.FP.nonempty_of_mem_parts hB |> fun h ↦
                              Finset.mem_of_subset (P.FP.subset hB) hx) |>.1)
                simp_all +decide [NC.sorted_blocks]
                exact hx.elim (fun hx ↦ hx_ge B hB x hx) fun ⟨a, ha, hx⟩ ↦
                    hx_ge a (by simpa using List.mem_of_mem_take ha |> fun h ↦ by simpa using h) x
                      hx
              exact Finset.mem_Icc.mpr ⟨hx_ge, hx_le⟩
            exact le_trans (Finset.card_le_card h_max_ge_card) (by simp)
          rw [Finset.card_union_of_disjoint] at h_max_ge_card
          · refine le_trans ?_ h_max_ge_card
            rw [Finset.card_biUnion]
            · rfl
            · intros x hx y hy hxy
              exact (by
                  have := P.FP.disjoint
                  simp_all +decide [Finset.disjoint_left]
                  have h_disjoint : x ∈ P.parts ∧ y ∈ P.parts := by
                    have h_disjoint :
                      ∀ {l : List (Finset ℕ)}, l ⊆ P.sorted_blocks → ∀ x ∈ l, x ∈ P.parts := by
                      intros l hl x hx
                      exact (by
                          have := hl hx
                          simp_all +decide [NC.sorted_blocks])
                    exact ⟨h_disjoint (List.take_subset _ _) x hx,
                        h_disjoint (List.take_subset _ _) y hy⟩
                  exact fun a ha hb ↦
                    Finset.disjoint_left.mp (this h_disjoint.1 h_disjoint.2 hxy) ha hb)
          · have h_disjoint : ∀ B' ∈ P.sorted_blocks, B' ≠ B → Disjoint B B' := by
              intros B' hB' hB'_ne_B
              have h_disjoint :
                ∀ B₁ B₂ : Finset ℕ, B₁ ∈ P.parts → B₂ ∈ P.parts → B₁ ≠ B₂ → Disjoint B₁ B₂ := by
                exact fun B₁ B₂ hB₁ hB₂ hB₁B₂ ↦ P.FP.disjoint hB₁ hB₂ hB₁B₂
              exact h_disjoint _ _ (by exact Finset.mem_sort (α := Finset ℕ) (blockRel) |>.1 hB) (by
                    exact Finset.mem_sort (α := Finset ℕ) (blockRel) |>.1 hB' |> fun h ↦ by
                        simpa using h)
                  (Ne.symm hB'_ne_B)
            refine' Finset.disjoint_left.mpr _
            intro x hx hx'
            obtain ⟨B', hB', hx'⟩ := Finset.mem_biUnion.mp hx'
            specialize h_disjoint B'
            simp_all +decide [Finset.disjoint_left]
            exact h_disjoint (List.mem_of_mem_take hB') (by
                  rintro rfl
                  exact absurd (List.idxOf_lt_length_iff.mpr hB') (by simp +decide [List.idxOf]))
                hx hx'
        convert h_max_ge_card using 1
        rw [List.sum_toFinset]
        have h_nodup : List.Nodup P.sorted_blocks := by exact Finset.sort_nodup _ _
        exact h_nodup.sublist (List.take_sublist _ _)
      exact le_tsub_of_add_le_right h_max_ge_card
    have h_sum_ge_N :
      (P.sorted_blocks.map
            (fun B ↦
              (if h : B.Nonempty then B.max' h else 0) -
                ((P.sorted_blocks.take (List.idxOf B P.sorted_blocks)).map
                    Finset.card |>.sum))).sum ≥
        (P.sorted_blocks.map Finset.card).sum :=
      by exact List.sum_le_sum h_sum_ge_N
    convert h_sum_ge_N.le using 1
    · convert this.symm using 1
      have h_sum_eq :
        List.sum (List.map Finset.card P.sorted_blocks) =
          Finset.sum (P.parts : Finset (Finset ℕ)) Finset.card := by
        have h_perm : List.Perm P.sorted_blocks (P.parts.toList) := by grind +suggestions
        grind +splitImp
      exact h_sum_eq
    · congr! 1
      refine' List.ext_get _ _ <;> simp +decide [NC.sorted_blocks]

/-- `Psi` preserves area.  No `n > 0` hypothesis; the `n = 0` edge case
    is trivial because both sides equal `0`. -/
theorem NC.Psi_area (P : NC (N m n) m) [NeZero m] : (Psi P).area = P.area := by
  by_cases hn : 0 < n
  · have hm : m > 0 := Nat.pos_of_ne_zero (NeZero.ne m)
    have h_area : (Psi P).area' = NC.area' P + N m n := by
      convert NC_area'_sum_eq P using 1
      convert Psi_area'_eq_sum_diff P hn using 1
      convert Psi_sum_diff_eq_sum_block_max P |> Eq.symm using 1
    exact Nat.sub_eq_of_eq_add <|
        h_area.trans <| by
          unfold N
          linarith [NC.area_eq_area' P]
  · -- n = 0 ⇒ m = 1 and both types are singletons; both areas are 0
    have hn0 : n = 0 := by omega
    subst hn0
    have hm1 : m = 1 := NC_m_eq_one_of_n_zero P
    subst hm1
    have h1 : (Psi P).area = 0 := by
      simp only [Psi, dif_neg (by omega : ¬(0 < 0))]
      decide
    have h2 : NC.area P = 0 := by
      have h := P.blocks_card
      unfold N at h
      have hcard : P.parts.card = 0 := by omega
      have hempty : P.parts = ∅ := Finset.card_eq_zero.mp hcard
      simp [NC.area, hempty, N]
    omega

/-- `Phi` preserves area.  No `n > 0` hypothesis; the `n = 0` edge case
    is handled by `NC.Psi_area`. -/
theorem Polyomino.Phi_area (P : Polyomino m n) [NeZero m] : (Phi P).area = P.area := by
  have h_area_eq : (Psi (Phi P)).area = (Phi P).area := NC.Psi_area _
  rw [← h_area_eq, Polyomino.Phi_Psi]
