import PerkinsV4.Defs
import PerkinsV4.Recurrence
import PerkinsV4.Data.Tout

/-! Preuves des énoncés de `Challenge.lean` (mêmes noms, mêmes énoncés). -/

namespace Perkins

/-- Rectangles presque carrés, forme existentielle. -/
theorem theorem_A (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    ∃ L : List Square, IsTiling n (n + i) L ∧
      (L.length : ℝ) ≤ 15623 / 10000 * Real.logb 2 n + 680033 / 100000 := by
  obtain ⟨L, hL, hlen⟩ := rect_bound Cert.valide Cert.phi_le n hn i hi hi4
  refine ⟨L, hL, ?_⟩
  norm_num only [Cert.P, Cert.phiMax, Nat.cast_ofNat] at hlen
  linarith

/-- Mrs Perkins, forme existentielle. -/
theorem perkins_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 15623 / 5000 * Real.logb 2 N + 623803 / 50000 := by
  obtain ⟨L, hL, hg, hlen⟩ := carre_bound Cert.valide Cert.phi_le (by decide) (by decide) N hN
  refine ⟨L, hL, hg, ?_⟩
  norm_num only [Cert.P, Cert.phiMax, Nat.cast_ofNat] at hlen
  linarith

/-- Rectangles presque carrés, pour le nombre minimal `h`. -/
theorem h_le (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    (h n (n + i) : ℝ) ≤ 15623 / 10000 * Real.logb 2 n + 680033 / 100000 := by
  obtain ⟨L, hL, hlen⟩ := theorem_A n hn i hi hi4
  have : h n (n + i) ≤ L.length := Nat.sInf_le ⟨L, hL, rfl⟩
  exact le_trans (by exact_mod_cast this) hlen

/-- Mrs Perkins, pour le nombre minimal `f`. -/
theorem f_le (N : ℕ) (hN : 2 ≤ N) :
    (f N : ℝ) ≤ 15623 / 5000 * Real.logb 2 N + 623803 / 50000 := by
  obtain ⟨L, hL, hg, hlen⟩ := perkins_bound N hN
  have : f N ≤ L.length := Nat.sInf_le ⟨L, hL, hg, rfl⟩
  exact le_trans (by exact_mod_cast this) hlen

/-! ## Les minima `h` et `f` sont atteints

`sInf ∅ = 0` dans `ℕ` : ces deux lemmes excluent cette valeur parasite. -/

theorem h_attained (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    ∃ L, IsTiling n (n + i) L ∧ L.length = h n (n + i) := by
  obtain ⟨L, hL, _⟩ := theorem_A n hn i hi hi4
  exact Nat.sInf_mem (s := {k | ∃ L, IsTiling n (n + i) L ∧ L.length = k}) ⟨_, L, hL, rfl⟩

theorem f_attained (N : ℕ) (hN : 2 ≤ N) :
    ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧ L.length = f N := by
  obtain ⟨L, hL, hg, _⟩ := perkins_bound N hN
  exact Nat.sInf_mem (s := {k | ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧ L.length = k}) ⟨_, L, hL, hg, rfl⟩

end Perkins

#print axioms Perkins.theorem_A
#print axioms Perkins.perkins_bound
#print axioms Perkins.h_le
#print axioms Perkins.f_le
#print axioms Perkins.h_attained
#print axioms Perkins.f_attained
