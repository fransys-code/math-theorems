import PerkinsV4.Defs

/-! Énoncés visés, sans preuve (les `sorry` sont voulus). Les preuves sont dans `Solution.lean`. -/

namespace Perkins

/-- Rectangles presque carrés, forme existentielle. -/
theorem theorem_A (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    ∃ L : List Square, IsTiling n (n + i) L ∧
      (L.length : ℝ) ≤ 15623 / 10000 * Real.logb 2 n + 680033 / 100000 := sorry

/-- Mrs Perkins, forme existentielle. -/
theorem perkins_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 15623 / 5000 * Real.logb 2 N + 623803 / 50000 := sorry

/-- Rectangles presque carrés, pour le nombre minimal `h`. -/
theorem h_le (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    (h n (n + i) : ℝ) ≤ 15623 / 10000 * Real.logb 2 n + 680033 / 100000 := sorry

/-- Mrs Perkins, pour le nombre minimal `f`. -/
theorem f_le (N : ℕ) (hN : 2 ≤ N) :
    (f N : ℝ) ≤ 15623 / 5000 * Real.logb 2 N + 623803 / 50000 := sorry

end Perkins
