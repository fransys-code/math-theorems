module

public import Perkins.Data.All
public import Perkins.Data.Exceptions

/-!
# The strong induction, the bounds for all `n`, and the reduction from the square
-/

@[expose] public section

namespace Perkins

/-- For all `N ≥ 1` and `1 ≤ j ≤ 4`, outside the finite list `exc j`, some tiling of `N × (N+j)` satisfies the bound
with potential. -/
theorem good_all (N : ℕ) : 1 ≤ N → ∀ j, 1 ≤ j → j ≤ 4 → N ∉ exc j → Good N j := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro hN j hj hj4 hx
    have hr : N % Q < Q := Nat.mod_lt _ (by norm_num [Q])
    have hst : ∃ it mv, stateOK j (N % Q) it mv = true := by
      have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact states1_exist _ hr
      · exact states2_exist _ hr
      · exact states3_exist _ hr
      · exact states4_exist _ hr
    obtain ⟨it, mv, ok⟩ := hst
    exact stateOK_spec hj hj4 hN rfl hx ok IH

/-- Upper bound for the potential: `Φ ≤ 5.13192`. -/
theorem phi_table_le : phiTable.all (fun l => l.all fun v => Nat.ble v 5131920) = true := by
  decide +kernel

theorem phi_le (j r : ℕ) : phi j r ≤ 5131920 := by
  have h := phi_table_le
  simp only [List.all_eq_true, Nat.ble_eq] at h
  unfold phi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases h1 : phiTable[j - 1]? with
  | none => simp
  | some l =>
    simp only [Option.getD_some]
    cases h2 : l[r]? with
    | none => simp
    | some v => exact h l (List.mem_of_getElem? h1) v (List.mem_of_getElem? h2)

/-- The bounds `Weak` hold for all `n`, exceptional or not. -/
theorem weak_all (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) : Weak n i := by
  by_cases hx : n ∈ exc i
  · have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact excRowOK_spec excTilings1_ok n hx
    · exact excRowOK_spec excTilings2_ok n hx
    · exact excRowOK_spec excTilings3_ok n hx
    · exact excRowOK_spec excTilings4_ok n hx
  · obtain ⟨L, hL, hlen⟩ := good_all n hn i hi hi4 hx
    have h1 : (phi i (n % Q) : ℝ) ≤ 5131920 := by exact_mod_cast phi_le i (n % Q)
    have h2 : (phi i (n % Q) : ℝ) / D ≤ 5131920 / 1000000 := by
      norm_num only [D, Nat.cast_ofNat]
      linarith
    have h3 : (Cst : ℝ) / D = 269280 / 1000000 := by norm_num [Cst, D]
    rw [h3] at hlen
    exact ⟨L, hL, by linarith, by linarith⟩

/-- `sideGcd L` divides every side. -/
theorem sideGcd_dvd {L : List Square} {q : Square} (hq : q ∈ L) : sideGcd L ∣ q.side := by
  induction L with
  | nil => simp at hq
  | cons p l ih =>
    rcases List.mem_cons.1 hq with rfl | h
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih h)

/-- The four blocks that cut the square of side `a + b`. -/
theorem four_blocks {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : List Square} (hL : IsTiling a b L) :
    IsTiling (a + b) (a + b)
      (⟨0, 0, a⟩ :: ⟨a, a, b⟩ ::
        (L.map (Square.shift 0 a) ++ (L.map Square.swap).map (Square.shift a 0))) := by
  rw [isTiling_iff] at hL ⊢
  have h1 := hL.shift 0 a
  have h2 := hL.swap.shift a 0
  refine ⟨?_, fun x y => ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | rfl | h | h
    · exact ha
    · exact hb
    · exact h1.1 q h
    · exact h2.1 q h
  · have e1 := h1.2 x y
    have e2 := h2.2 x y
    unfold cnt at *
    rw [List.countP_cons, List.countP_cons, List.countP_append, e1, e2]
    simp only [decide_eq_true_eq]
    simp only [Square.Contains, Rect.Contains]
    split_ifs <;> omega

/-- Choice of the gap: `N = 2a + i` with `i ∈ {1, 2, 4}` and `gcd(a, a+i) = 1`. -/
theorem split_coprime (N : ℕ) (hN : 3 ≤ N) :
    ∃ a i, 1 ≤ a ∧ 1 ≤ i ∧ i ≤ 4 ∧ a + (a + i) = N ∧ Nat.gcd a (a + i) = 1 := by
  have key : ∀ a i, a % 2 = 1 → i ∣ 4 → Nat.gcd a (a + i) = 1 := by
    intro a i ha hi
    have h2 : Nat.Coprime a 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 ha)
    have h4 : Nat.Coprime a 4 := by simpa using h2.pow_right 2
    have : Nat.Coprime a i := h4.coprime_dvd_right hi
    simpa [Nat.gcd_add_self_right] using this
  have hc : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hc with h | h | h | h
  · exact ⟨N / 2 - 1, 2, by omega, by omega, by omega, by omega, key _ _ (by omega) (by norm_num)⟩
  · exact ⟨N / 2, 1, by omega, by omega, by omega, by omega, by simp⟩
  · exact ⟨N / 2 - 2, 4, by omega, by omega, by omega, by omega, key _ _ (by omega) (by norm_num)⟩
  · exact ⟨N / 2, 1, by omega, by omega, by omega, by omega, by simp⟩

end Perkins
