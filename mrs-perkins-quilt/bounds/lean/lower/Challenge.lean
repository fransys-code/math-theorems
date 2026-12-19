import PerkinsInf.Defs

/-! Énoncés visés, sans preuve (les `sorry` sont voulus). Les preuves sont dans `Solution.lean`. -/

namespace Perkins

/-- Tout pavage du carré `N × N` par `k` carrés entiers de pgcd `1` vérifie `N² < 2^k`. -/
theorem sq_lt_two_pow_length (N : ℕ) (hN : 2 ≤ N) (L : List Square) (hL : IsTiling N N L)
    (hg : sideGcd L = 1) : N ^ 2 < 2 ^ L.length := sorry

/-- Le minimum `f N` est atteint (`sInf ∅ = 0` est donc exclu). -/
theorem f_attained (N : ℕ) (hN : 2 ≤ N) :
    ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧ L.length = f N := sorry

/-- Borne inférieure pour le nombre minimal `f`. -/
theorem two_logb_lt_f (N : ℕ) (hN : 2 ≤ N) : 2 * Real.logb 2 N < f N := sorry

end Perkins
