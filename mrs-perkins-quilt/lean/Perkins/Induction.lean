module

public import Perkins.Data.All

/-!
# The strong induction and the reduction from the square
-/

@[expose] public section

namespace Perkins

/-- For all `N ≥ 1` and `1 ≤ j ≤ 4`, some tiling of `N × (N+j)` satisfies the bound with potential. -/
theorem good_all (N : ℕ) : 1 ≤ N → ∀ j, 1 ≤ j → j ≤ 4 → Good N j := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro hN j hj hj4
    rcases Nat.lt_or_ge N N0 with hlt | hge
    · exact base_good N hN hlt j hj hj4
    · have hr : N % Q < Q := Nat.mod_lt _ (by norm_num [Q])
      have hmv : ∃ mv, moveOK j (N % Q) mv = true := by
        have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact moves1_exist _ hr
        · exact moves2_exist _ hr
        · exact moves3_exist _ hr
        · exact moves4_exist _ hr
      obtain ⟨mv, ok⟩ := hmv
      exact moveOK_spec hj hj4 hge rfl ok IH

/-- Upper bound for the potential: `Φ ≤ 2719985 / 10⁶ = 543997 / 200000`. -/
theorem phi_table_le : phiTable.all (fun l => l.all fun v => Nat.ble v 2719985) = true := by
  decide +kernel

theorem phi_le (j r : ℕ) : phi j r ≤ 2719985 := by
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
