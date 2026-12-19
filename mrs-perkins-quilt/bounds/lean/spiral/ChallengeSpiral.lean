import PerkinsV4.Defs
import Mathlib

/-! Énoncés visés, sans preuve (les `sorry` sont voulus). Les preuves sont dans `SolutionSpiral.lean`. -/

namespace Perkins.Spiral
open Filter Perkins

/-- Pour tout `ε > 0`, une infinité de `N` ont un pavage de pgcd 1 en au plus `(π ln 2 / G + ε) log₂ N` carrés. -/
theorem infinitely_many (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ (Real.pi * Real.log 2 / (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2) + ε) * Real.logb 2 N := sorry

/-- `liminf f(N)/log₂ N ≤ π ln 2 / G`, la liminf étant prise dans `[-∞, +∞]` : aucune valeur par défaut n'intervient
si le quotient n'est pas borné. -/
theorem liminf_le :
    liminf (fun N : ℕ => (((f N : ℝ) / Real.logb 2 N : ℝ) : EReal)) atTop
      ≤ ((Real.pi * Real.log 2 / (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2) : ℝ) : EReal) := sorry

/-- Version chiffrée : pour chaque `n ≥ 2`, un carré de côté `N` avec un nombre de pièces et une taille explicites. -/
theorem explicit_square (n : ℕ) (hn : 2 ≤ n) : ∃ N : ℕ, 2 ≤ N ∧
    (∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 4 * n ^ 2 + 2 * n * (15623 / 10000 * Real.logb 2 (n ^ 3 + 1) + 680033 / 100000) + 2) ∧
    4 * (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2) / Real.pi * n ^ 2 - (2 * Real.arsinh 1 + Real.log 2) * n
      - n * Real.log (2 ^ 19 * n ^ 3) ≤ Real.log N := sorry

end Perkins.Spiral
