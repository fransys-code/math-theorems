import PerkinsInf.Pavage

/-! Preuves des énoncés de `Challenge.lean` (mêmes noms, mêmes énoncés). -/

namespace Perkins

/-- Tout pavage du carré `N × N` par `k` carrés entiers de pgcd `1` vérifie `N² < 2^k`. -/
theorem sq_lt_two_pow_length (N : ℕ) (hN : 2 ≤ N) (L : List Square) (hL : IsTiling N N L)
    (hg : sideGcd L = 1) : N ^ 2 < 2 ^ L.length := by
  obtain ⟨c, hc⟩ := sideGcd_bezout L
  rw [hg] at hc
  have := tiling_bound N (by omega) L.get (fun i => hL.1 _ (List.get_mem L i))
    (fun a ha b hb => by
      obtain ⟨i, hi, hu⟩ := exists_unique_index _ L (hL.2 a ha b hb)
      exact ⟨i, by simpa using hi, fun j hj => hu j (by simpa using hj)⟩)
    c (by exact_mod_cast hc)
  simpa using this

/-- Le minimum `f N` est atteint (`sInf ∅ = 0` est donc exclu). -/
theorem f_attained (N : ℕ) (hN : 2 ≤ N) :
    ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧ L.length = f N := by
  obtain ⟨L, hL, hg⟩ := exists_unit_tiling N (by omega)
  exact Nat.sInf_mem (s := {k | ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧ L.length = k}) ⟨_, L, hL, hg, rfl⟩

/-- Borne inférieure pour le nombre minimal `f`. -/
theorem two_logb_lt_f (N : ℕ) (hN : 2 ≤ N) : 2 * Real.logb 2 N < f N := by
  obtain ⟨L, hL, hg, hk⟩ := f_attained N hN
  have h := sq_lt_two_pow_length N hN L hL hg
  rw [hk] at h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h' : (N : ℝ) ^ 2 < 2 ^ ((f N : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast h
  have h2 := (Real.logb_lt_iff_lt_rpow (b := 2) (by norm_num) (by positivity)).2 h'
  rwa [Real.logb_pow] at h2

end Perkins

#print axioms Perkins.sq_lt_two_pow_length
#print axioms Perkins.f_attained
#print axioms Perkins.two_logb_lt_f
