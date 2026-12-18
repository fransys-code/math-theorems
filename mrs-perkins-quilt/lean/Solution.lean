import Perkins.Defs
import Perkins.Induction

/-! Proofs of the statements of `Challenge.lean` (same names, same statements). -/

namespace Perkins

/-- Theorem 2 for near-square rectangles, existential form. -/
theorem theorem_A (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    ∃ L : List Square, IsTiling n (n + i) L ∧
      (L.length : ℝ) ≤ 9 / 5 * Real.logb 2 n + 1343997 / 200000 := by
  obtain ⟨L, hL, hlen⟩ := good_all n hn i hi hi4
  refine ⟨L, hL, hlen.trans ?_⟩
  have h1 : (phi i (n % Q) : ℝ) ≤ 2719985 := by exact_mod_cast phi_le i (n % Q)
  have h2 : (phi i (n % Q) : ℝ) / D ≤ 2719985 / 1000000 := by
    norm_num only [D, Nat.cast_ofNat]
    linarith
  linarith

/-- Theorem 2 for squares (Mrs Perkins's quilt), existential form. -/
theorem perkins_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 18 / 5 * Real.logb 2 N + 1183997 / 100000 := by
  rcases Nat.eq_or_lt_of_le hN with rfl | h3
  · refine ⟨[⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩], tilingOK_spec (by decide), by decide, ?_⟩
    norm_num [Real.logb_self_eq_one]
  · obtain ⟨a, i, ha, hi, hi4, hsum, hgcd⟩ := split_coprime N h3
    obtain ⟨L, hL, hlen⟩ := theorem_A a ha i hi hi4
    have ht := four_blocks ha (by omega : 0 < a + i) hL
    rw [hsum] at ht
    refine ⟨_, ht, ?_, ?_⟩
    · apply Nat.eq_one_of_dvd_one
      rw [← hgcd]
      exact Nat.dvd_gcd (sideGcd_dvd (q := ⟨0, 0, a⟩) (by simp))
        (sideGcd_dvd (q := ⟨a, a, a + i⟩) (by simp))
    · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have h2a : (2 : ℝ) * a ≤ N := by
        have : 2 * a ≤ N := by omega
        exact_mod_cast this
      have hlog : 1 + Real.logb 2 a ≤ Real.logb 2 N := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2a
        rwa [Real.logb_mul (by norm_num) ha'.ne', Real.logb_self_eq_one (by norm_num)] at this
      simp only [List.length_cons, List.length_append, List.length_map]
      push_cast
      linarith

/-- Theorem 2 for near-square rectangles, for the minimal number `h`. -/
theorem h_le (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    (h n (n + i) : ℝ) ≤ 9 / 5 * Real.logb 2 n + 1343997 / 200000 := by
  obtain ⟨L, hL, hlen⟩ := theorem_A n hn i hi hi4
  have : h n (n + i) ≤ L.length := Nat.sInf_le ⟨L, hL, rfl⟩
  exact le_trans (by exact_mod_cast this) hlen

/-- Theorem 2 for squares, for the minimal number `f`. -/
theorem f_le (N : ℕ) (hN : 2 ≤ N) :
    (f N : ℝ) ≤ 18 / 5 * Real.logb 2 N + 1183997 / 100000 := by
  obtain ⟨L, hL, hg, hlen⟩ := perkins_bound N hN
  have : f N ≤ L.length := Nat.sInf_le ⟨L, hL, hg, rfl⟩
  exact le_trans (by exact_mod_cast this) hlen

/-! ## The minima `h` and `f` are attained

`sInf ∅ = 0` in `ℕ`: these two lemmas rule out that junk value. -/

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
#print axioms Perkins.f_attained
