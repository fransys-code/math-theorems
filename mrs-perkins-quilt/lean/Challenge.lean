import Perkins.Defs

/-! The target statements, without proof (the `sorry`s are intended). The proofs are in `Solution.lean`. -/

namespace Perkins

/-- Theorem 2 for near-square rectangles, existential form. -/
theorem theorem_A (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    ∃ L : List Square, IsTiling n (n + i) L ∧
      (L.length : ℝ) ≤ 9 / 5 * Real.logb 2 n + 1343997 / 200000 := sorry

/-- Theorem 2 for squares (Mrs Perkins's quilt), existential form. -/
theorem perkins_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 18 / 5 * Real.logb 2 N + 1183997 / 100000 := sorry

/-- Theorem 2 for near-square rectangles, for the minimal number `h`. -/
theorem h_le (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    (h n (n + i) : ℝ) ≤ 9 / 5 * Real.logb 2 n + 1343997 / 200000 := sorry

/-- Theorem 2 for squares, for the minimal number `f`. -/
theorem f_le (N : ℕ) (hN : 2 ≤ N) :
    (f N : ℝ) ≤ 18 / 5 * Real.logb 2 N + 1183997 / 100000 := sorry

end Perkins
