import PerkinsSpirale.Assemblage

/-! Preuves des énoncés de `ChallengeSpiral.lean` (mêmes noms, mêmes énoncés). -/

namespace Perkins.Spiral
open Filter Perkins

/-- Pour tout `ε > 0`, une infinité de `N` ont un pavage de pgcd 1 en au plus `(π ln 2 / G + ε) log₂ N` carrés. -/
theorem infinitely_many (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ (Real.pi * Real.log 2 / (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2) + ε) * Real.logb 2 N := by
  obtain ⟨N, h1, -, h2⟩ := infinite_bons ε hε N₀
  exact ⟨N, h1, h2⟩

/-- `liminf f(N)/log₂ N ≤ π ln 2 / G`, la liminf étant prise dans `[-∞, +∞]` : aucune valeur par défaut n'intervient
si le quotient n'est pas borné. -/
theorem liminf_le :
    liminf (fun N : ℕ => (((f N : ℝ) / Real.logb 2 N : ℝ) : EReal)) atTop
      ≤ ((Real.pi * Real.log 2 / (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2) : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  have hz' := EReal.coe_lt_coe_iff.1 hz
  refine liminf_le_of_frequently_le' ?_
  rw [frequently_atTop]
  intro N₀
  obtain ⟨N, h1, h2, h3⟩ := Perkins.f_le_infinite _ (sub_pos.2 hz') N₀
  refine ⟨N, h1, EReal.coe_le_coe_iff.2 ?_⟩
  rw [div_le_iff₀ (Real.logb_pos one_lt_two (by exact_mod_cast h2))]
  refine h3.trans (le_of_eq ?_)
  change (Real.pi * Real.log 2 / Perkins.catalanG + (z - Real.pi * Real.log 2 / Perkins.catalanG)) * _ = _
  ring

/-- Version chiffrée : pour chaque `n ≥ 2`, un carré de côté `N` avec un nombre de pièces et une taille explicites. -/
theorem explicit_square (n : ℕ) (hn : 2 ≤ n) : ∃ N : ℕ, 2 ≤ N ∧
    (∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 4 * n ^ 2 + 2 * n * (15623 / 10000 * Real.logb 2 (n ^ 3 + 1) + 680033 / 100000) + 2) ∧
    4 * (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2) / Real.pi * n ^ 2 - (2 * Real.arsinh 1 + Real.log 2) * n
      - n * Real.log (2 ^ 19 * n ^ 3) ≤ Real.log N := pour_n n hn

end Perkins.Spiral

#print axioms Perkins.Spiral.infinitely_many
#print axioms Perkins.Spiral.liminf_le
#print axioms Perkins.Spiral.explicit_square
