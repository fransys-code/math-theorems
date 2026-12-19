import PerkinsV4.Verif

/-!
# Du certificat valide aux bornes sur `h` et `f`

Toujours paramétré par `P`. On majore le potentiel par `M`, puis on découpe le carré en quatre blocs (A0).
-/

namespace Perkins

/-- Borne pour les rectangles presque carrés, constante `(M + Cst) / D`. -/
theorem rect_bound {P : Params} (hP : P.Valide) {M : ℕ}
    (hM : ∀ j, 1 ≤ j → j ≤ P.J → (P.arbre j).maj M 0 1 1 0 0 = true)
    (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hiJ : i ≤ P.J) :
    ∃ L : List Square, IsTiling n (n + i) L ∧
      (L.length : ℝ) ≤ (P.cn : ℝ) / P.cd * Real.logb 2 n + ((M : ℝ) + P.Cst) / P.D := by
  obtain ⟨L, hL, hlen⟩ := good_all hP n hn i hi hiJ
  have hv := (P.arbre i).maj_spec.1 (hP i hi hiJ).1 1 0 0 n (hM i hi hiJ) (by simp [Nat.mod_one])
  have hd : (0 : ℝ) < P.D := by exact_mod_cast P.hD
  have h4 : (((P.arbre i).val 0 n : ℕ) : ℝ) / P.D ≤ (M : ℝ) / P.D :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv) hd.le
  refine ⟨L, hL, ?_⟩
  rw [add_div]
  linarith

/-- `sideGcd L` divise chaque côté. -/
theorem sideGcd_dvd {L : List Square} {q : Square} (hq : q ∈ L) : sideGcd L ∣ q.side := by
  induction L with
  | nil => simp at hq
  | cons p l ih =>
    rcases List.mem_cons.1 hq with rfl | h
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih h)

/-- Les quatre blocs du découpage A0 du carré de côté `a + b`. -/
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

/-- A0 (choix de l'écart) : `N = 2a + i` avec `i ∈ {1, 2, 4}` et `pgcd(a, a+i) = 1`. -/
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

/-- Borne pour le carré `N × N`, avec des carrés de pgcd `1` (Mrs Perkins). -/
theorem carre_bound {P : Params} (hP : P.Valide) {M : ℕ}
    (hM : ∀ j, 1 ≤ j → j ≤ P.J → (P.arbre j).maj M 0 1 1 0 0 = true) (hJ : 4 ≤ P.J) (hD : P.D ≤ M + P.Cst)
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 2 * ((P.cn : ℝ) / P.cd) * Real.logb 2 N
        + (2 + 2 * (((M : ℝ) + P.Cst) / P.D) - 2 * ((P.cn : ℝ) / P.cd)) := by
  have hc : (0 : ℝ) ≤ (P.cn : ℝ) / P.cd := by positivity
  rcases Nat.eq_or_lt_of_le hN with rfl | h3
  · refine ⟨[⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1, 1, 1⟩], tilingOK_spec (by decide), by decide, ?_⟩
    have hd : (0 : ℝ) < P.D := by exact_mod_cast P.hD
    have h1 : (1 : ℝ) ≤ ((M : ℝ) + P.Cst) / P.D := by
      rw [le_div_iff₀ hd, one_mul]; exact_mod_cast hD
    have h2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_ofNat]; exact Real.logb_self_eq_one (by norm_num)
    rw [h2]
    simp only [List.length_cons, List.length_nil]
    push_cast
    linarith
  · obtain ⟨a, i, ha, hi, hi4, hsum, hgcd⟩ := split_coprime N h3
    obtain ⟨L, hL, hlen⟩ := rect_bound hP hM a ha i hi (hi4.trans hJ)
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
      have h5 := mul_le_mul_of_nonneg_left hlog hc
      rw [mul_add, mul_one] at h5
      simp only [List.length_cons, List.length_append, List.length_map]
      push_cast
      linarith

end Perkins
