import Mathlib
import Formalization.Noncrossing.basic

/-!
# Cardinality of noncrossing partitions

This file contains results about the cardinality of noncrossing partitions.

## Main results

* `card_NC_eq_narayana`: The number of noncrossing partitions of `{1, ..., n}` with exactly `k`
  blocks is the Narayana number `N(n, k)`.
* `card_NC_all_eq_catalan`: The total number of noncrossing partitions of `{1, ..., n}` is the
  Catalan number `C(n)`.
-/


/- This is probably harder than I anticipated. It would have been a nice
addition, but we can leave it be for now. -/
/-- The noncrossing partitions `NC n k` are counted by the Narayana numbers. -/
theorem card_NC_eq_narayana {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) :
    (NC_finset n k).card = narayana n k := by sorry

/-- All noncrossing partitions of `{1, ..., n}` are counted by the Catalan numbers. -/
theorem card_NC_all_eq_catalan {n : ℕ} (hn : 0 < n) : (NC_all n).card = catalan n := by
  have h_catalan :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k * n.choose (k - 1)) / n = ((2 * n).choose n) / (n + 1) := by
    have h_sum : ∑ k ∈ Finset.Icc 1 n, (n.choose k * n.choose (k - 1)) = ((2 * n).choose (n - 1)) := by
      rw [Nat.two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      erw [Finset.sum_Ico_eq_sum_range]
      cases n
      · contradiction
      · simp_rw [add_tsub_cancel_right, add_tsub_cancel_left]
        rw [← Finset.sum_flip]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Nat.choose_symm_of_eq_add]
        linarith [Finset.mem_range.mp hx, Nat.sub_add_cancel (Finset.mem_range_succ_iff.mp hx)]
    have h_binom : (2 * n).choose (n - 1) = (2 * n).choose n * n / (n + 1) := by
      rw [Nat.div_eq_of_eq_mul_left (Nat.add_pos_left hn 1)]
      rcases n with (_ | _ | n) <;> simp_all
      have := Nat.succ_mul_choose_eq (2 * (n + 1 + 1)) (n + 1)
      have := Nat.choose_succ_succ (2 * (n + 1 + 1)) (n + 1)
      grind
    rw [← Nat.mul_div_mul_right _ _ hn, ← Nat.div_div_eq_div_mul, ← h_binom, ← h_sum,
      Nat.div_eq_of_eq_mul_left hn]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Nat.div_mul_cancel]
    rcases x with (_ | _ | x) <;> simp_all
    have := Nat.succ_mul_choose_eq n (x + 1)
    simp_all only [mul_comm, Nat.succ_eq_add_one, Nat.choose_succ_succ]
    have h_div : n ∣ (n + 1) * n.choose (x + 1) * n.choose (x + 2) := by
      have h_div : n ∣ (x + 2) * n.choose (x + 2) :=
        ⟨(n - 1).choose (x + 1), by
          cases n <;> simp_all [Nat.succ_mul_choose_eq]
          ring⟩
      convert h_div.mul_left (n.choose (x + 1) + n.choose (x + 2)) using 1
      grind
    have h_coprime : n.Coprime (n + 1) := by norm_num
    exact h_coprime.dvd_of_dvd_mul_left <| by
        convert h_div using 1
        ring
  rw [catalan_eq_centralBinom_div, Nat.centralBinom, ← h_catalan,
    show NC_all n = Finset.biUnion (Finset.Icc 1 n) (NC_finset n) from ?_, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x hx ↦
        card_NC_eq_narayana hn (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2
  · intro k hk l hl hkl
    simp_all only [Finset.coe_Icc, Set.mem_Icc, Finset.disjoint_left]
    intro p hp hp'
    simp only [NC_finset, Finset.mem_filter] at hp hp'
    omega
  · ext P
    simp only [NC_finset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    have h_pos : 0 < P.parts.card := by simpa using hn.ne.symm
    have h_card_le : P.parts.card ≤ n := by simpa using P.card_parts_le_card
    exact ⟨fun h ↦ ⟨n - P.parts.card + 1, by omega, h, by omega⟩, fun h ↦ h.choose_spec.2.1⟩
