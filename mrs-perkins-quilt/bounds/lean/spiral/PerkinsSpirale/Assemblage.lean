import Solution
import PerkinsSpirale.DeuxCopies
import PerkinsSpirale.Raccord

/-! # Théorème : `liminf f(N)/log₂ N ≤ π ln 2 / G`, sans hypothèse. -/

namespace Perkins
open Filter Topology Finset

/-- Constante de Catalan `G = ∑ (-1)^k/(2k+1)²`. -/
noncomputable abbrev catalanG : ℝ := Spirale.catalanG

/-- Pour chaque `n ≥ 2`, un carré de côté `N` explicite en `n`. -/
theorem pour_n (n : ℕ) (hn : 2 ≤ n) : ∃ N : ℕ, 2 ≤ N ∧
    (∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 4 * n ^ 2 + 2 * n * (15623 / 10000 * Real.logb 2 (n ^ 3 + 1) + 680033 / 100000) + 2) ∧
    4 * catalanG / Real.pi * n ^ 2 - (2 * Real.arsinh 1 + Real.log 2) * n
      - n * Real.log (2 ^ 19 * n ^ 3) ≤ Real.log N := by
  have hn0 : 0 < n := by omega
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = n * n := ⟨n * n - 1, by have : 0 < n * n := by positivity
                                                        omega⟩
  have hnm : n ≤ m := by nlinarith
  let s : Fin (m + 1) := 0
  let J : Finset (Fin (m + 1)) := univ.filter fun i => 0 < (i:ℕ) ∧ (i:ℕ) < n
  obtain ⟨u, hu, hA, hB, hg⟩ := BlocA.blocM n (m + 1) hn (by rw [hm]; ring) s rfl J rfl
  have hcr := Final.croissance n (m + 1) hn hn0 hm s rfl J rfl u fun j hj => (hu j hj).1.le
  set A' := BlocA.cg (BlocA.lapS n (m + 1) hn0) u J {s} with hA'
  set B' := BlocA.cg (BlocA.lapS n (m + 1) hn0) u J ∅ with hB'
  have hmem : ∀ i : Fin (m + 1), i ∈ J ↔ 0 < (i:ℕ) ∧ (i:ℕ) < n := fun i => by simp [J]
  let U : ℕ → ℕ := fun j => if h : j < m + 1 then (if (⟨j, h⟩ : Fin (m+1)) ∈ J then u ⟨j, h⟩ else 1) else 1
  have hU : ∀ j, 1 ≤ U j ∧ U j ≤ n ^ 3 + 1 := by
    intro j
    simp only [U]
    split_ifs with h1 h2
    · have := hu _ h2; omega
    · constructor <;> omega
    · constructor <;> omega
  have hUJ : ∀ i ∈ J, U i = u i := fun i hi => by
    have := i.2
    simp only [U, this, Fin.eta, hi, dite_true, ite_true]
  have hdetA : detA n m (fun j => U j + 1) U = A' := by
    rw [hA', detA, Final.lapB_eq n m hn hn0, BlocA.cg]
    change (BlocA.net _ _ _).det = _
    congr 2 <;> funext i
    · by_cases hi0 : (i:ℕ) = 0
      · have : i = s := Fin.ext hi0
        simp [dia, this, s]
      · have his : i ≠ s := fun h => hi0 (by rw [h]; rfl)
        by_cases hin : (i:ℕ) < n
        · have hi := (hmem i).2 ⟨Nat.pos_of_ne_zero hi0, hin⟩
          simp [dia, hi0, hin, hi, his, hUJ i hi]
        · have hi : i ∉ J := fun h => hin ((hmem i).1 h).2
          simp [dia, hi0, hin, hi, his]
    · by_cases hi0 : (i:ℕ) = 0
      · have : i = s := Fin.ext hi0
        simp [fac, this, s]
      · have his : i ≠ s := fun h => hi0 (by rw [h]; rfl)
        by_cases hin : (i:ℕ) < n
        · have hi := (hmem i).2 ⟨Nat.pos_of_ne_zero hi0, hin⟩
          simp [fac, hi0, hin, hi, his, hUJ i hi]
        · have hi : i ∉ J := fun h => hin ((hmem i).1 h).2
          simp [fac, hi0, hin, hi, his]
  have hdetB : detB n m (fun j => U j + 1) U = B' := by
    rw [hB', detB, Final.lapB_eq n m hn hn0, BlocA.cg]
    change (BlocA.net _ _ _).det = _
    congr 2 <;> funext i
    · by_cases hi0 : (i:ℕ) = 0
      · have hi : i ∉ J := fun h => by have := ((hmem i).1 h).1; omega
        simp [dia, hi0, hi]
      · by_cases hin : (i:ℕ) < n
        · have hi := (hmem i).2 ⟨Nat.pos_of_ne_zero hi0, hin⟩
          simp [dia, hi0, hin, hi, hUJ i hi]
        · have hi : i ∉ J := fun h => hin ((hmem i).1 h).2
          simp [dia, hi0, hin, hi]
    · by_cases hi0 : (i:ℕ) = 0
      · have hi : i ∉ J := fun h => by have := ((hmem i).1 h).1; omega
        simp [fac, hi0, hi]
      · by_cases hin : (i:ℕ) < n
        · have hi := (hmem i).2 ⟨Nat.pos_of_ne_zero hi0, hin⟩
          simp [fac, hi0, hin, hi, hUJ i hi]
        · have hi : i ∉ J := fun h => hin ((hmem i).1 h).2
          simp [fac, hi0, hin, hi]
  set κ : ℝ := 15623 / 10000 * Real.logb 2 (n ^ 3 + 1) + 680033 / 100000 with hκ
  have hT : ∀ j, ∃ L, IsTiling (U j + 1) (U j) L ∧ (L.length : ℝ) ≤ κ := by
    intro j
    obtain ⟨L, hL, hlen⟩ := theorem_A (U j) (hU j).1 1 le_rfl (by norm_num)
    refine ⟨L.map Square.swap, hL.swap, ?_⟩
    rw [List.length_map]
    have h1 : (0:ℝ) < U j := by exact_mod_cast (hU j).1
    have h2 : (U j : ℝ) ≤ n ^ 3 + 1 := by exact_mod_cast (hU j).2
    have h3 := Real.logb_le_logb_of_le one_lt_two h1 h2
    rw [hκ]; linarith
  choose Tl hTl hTlen using hT
  obtain ⟨c, L, hc, hL, hgL, hlen⟩ := spirale_rectangle n m (by omega) hnm (fun j => U j + 1) U Tl
    (fun j _ _ => by positivity) (fun j _ _ => (hU j).1) (fun j _ _ => hTl j) A'.natAbs B'.natAbs
    (Int.natAbs_pos.2 hA.ne') (Int.natAbs_pos.2 hB.ne')
    (by rw [hdetA]; exact (Int.natAbs_of_nonneg hA.le).symm)
    (by rw [hdetB]; exact (Int.natAbs_of_nonneg hB.le).symm)
  set A := A'.natAbs with hAdef
  set B := B'.natAbs with hBdef
  have hA0 : 0 < A := Int.natAbs_pos.2 hA.ne'
  have hB0 : 0 < B := Int.natAbs_pos.2 hB.ne'
  set g := Nat.gcd A B with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hA0
  have e1 : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have e2 : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have hA1 : 0 < A / g := Nat.div_pos (Nat.gcd_le_left _ hA0) hg0
  have hB1 : 0 < B / g := Nat.div_pos (Nat.gcd_le_right _ hB0) hg0
  have hcB : 0 < c * (B / g) := Nat.mul_pos hc hB1
  have hcA : 0 < c * (A / g) := Nat.mul_pos hc hA1
  obtain ⟨L', hL', hg', hl'⟩ := deux_copies hcB hcA hL hgL
  refine ⟨c * (B / g) + c * (A / g), by omega, ⟨L', hL', hg', ?_⟩, ?_⟩
  · have h1 : (L.length : ℝ) ≤ 2 * n ^ 2 + n * κ := by
      have h2 : (L.length : ℝ) ≤ (m + (m + 1 - n) : ℕ) + ∑ j ∈ range (n - 1), ((Tl (j + 1)).length : ℝ) := by
        exact_mod_cast hlen
      have h3 : ∑ j ∈ range (n - 1), ((Tl (j + 1)).length : ℝ) ≤ n * κ := by
        refine (sum_le_sum fun j _ => hTlen (j + 1)).trans ?_
        rw [sum_const, card_range, nsmul_eq_mul]
        have hκ0 : 0 ≤ κ := (Nat.cast_nonneg _).trans (hTlen 0)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hκ0
      have h4 : ((m + (m + 1 - n) : ℕ) : ℝ) ≤ 2 * n ^ 2 := by
        have : m + (m + 1 - n) ≤ 2 * n ^ 2 := by rw [sq, ← hm]; omega
        exact_mod_cast this
      linarith
    rw [hl']; push_cast
    linarith
  · set N := c * (B / g) + c * (A / g) with hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hAB : A + B ≤ g * N := by
      calc A + B = g * (1 * (B / g) + 1 * (A / g)) := by rw [one_mul, one_mul, mul_add, e1, e2, add_comm]
        _ ≤ g * N := by rw [hN]; gcongr <;> omega
    have hgle : g ≤ (2 ^ 19 * n ^ 3) ^ n := by
      refine (show g ≤ _ from hg).trans (Nat.pow_le_pow_right (by positivity) (Nat.sub_le n 1))
    have hcast : ((A' + B' : ℤ) : ℝ) ≤ (2 ^ 19 * (n:ℝ) ^ 3) ^ n * N := by
      have h1 : A' + B' = ((A + B : ℕ) : ℤ) := by
        push_cast
        rw [hAdef, hBdef, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hA, abs_of_pos hB]
      rw [h1]
      have h2 : A + B ≤ (2 ^ 19 * n ^ 3) ^ n * N := hAB.trans (Nat.mul_le_mul_right _ hgle)
      exact_mod_cast h2
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    have h5 := (Real.le_log_iff_exp_le (by positivity)).2 (hcr.trans hcast)
    rw [Real.log_mul (by positivity) hN0.ne', Real.log_pow] at h5
    change _ - _ - _ ≤ _
    linarith

/-- Passage à la limite, avec deux termes d'erreur `o(n²)`. -/
theorem limite_generale (K N : ℕ → ℕ) (g e : ℕ → ℝ)
    (hg : Tendsto (fun n => g n / (n:ℝ) ^ 2) atTop (𝓝 0))
    (he : Tendsto (fun n => e n / (n:ℝ) ^ 2) atTop (𝓝 0))
    (hK : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ 4 * n ^ 2 + g n)
    (hN : ∀ᶠ n : ℕ in atTop, 4 * catalanG / Real.pi * n ^ 2 - e n ≤ Real.log (N n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (K n : ℝ) ≤ (Real.pi * Real.log 2 / catalanG + ε) * Real.logb 2 (N n)) ∧
    Tendsto (fun n => Real.log (N n)) atTop atTop := by
  have hG : 0 < catalanG := Spirale.catalanG_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set γ := 4 * catalanG / Real.pi with hγ
  have hγ0 : 0 < γ := by have := Real.pi_pos; positivity
  set c := Real.pi * Real.log 2 / catalanG with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  have hcγ : c * γ = 4 * Real.log 2 := by
    have := Real.pi_pos.ne'
    rw [hc, hγ]; field_simp
  constructor
  · intro ε hε
    -- `(4 + g/n²) ln 2 ≤ (c + ε)(γ - e/n²)` pour `n` grand
    have h1 : Tendsto (fun n : ℕ => (c + ε) * (γ - e n / (n:ℝ) ^ 2) - (4 + g n / (n:ℝ) ^ 2) * Real.log 2)
        atTop (𝓝 ((c + ε) * (γ - 0) - (4 + 0) * Real.log 2)) :=
      ((he.const_sub γ).const_mul (c + ε)).sub ((hg.const_add 4).mul_const _)
    have h2 := h1.eventually_const_lt (u := 0) (by
      have : 0 < ε * γ := by positivity
      linarith)
    filter_upwards [hK, hN, h2, eventually_gt_atTop 0] with n k1 k2 k3 k4
    have hn : (0:ℝ) < (n:ℝ) ^ 2 := by have : (0:ℝ) < n := by exact_mod_cast k4
                                      positivity
    have k5 : (4 * (n:ℝ) ^ 2 + g n) * Real.log 2 ≤ (c + ε) * (γ * n ^ 2 - e n) := by
      have h3 := mul_le_mul_of_nonneg_left (sub_pos.1 k3).le hn.le
      have e1 : (n:ℝ) ^ 2 * (g n / (n:ℝ) ^ 2) = g n := mul_div_cancel₀ _ hn.ne'
      have e2 : (n:ℝ) ^ 2 * (e n / (n:ℝ) ^ 2) = e n := mul_div_cancel₀ _ hn.ne'
      calc _ = (n:ℝ) ^ 2 * ((4 + g n / (n:ℝ) ^ 2) * Real.log 2) := by
            linear_combination (-Real.log 2) * e1
        _ ≤ _ := h3
        _ = _ := by linear_combination (-(c + ε)) * e2
    have k6 : (c + ε) * (γ * n ^ 2 - e n) ≤ (c + ε) * Real.log (N n) :=
      mul_le_mul_of_nonneg_left k2 (by positivity)
    have k7 := mul_le_mul_of_nonneg_right k1 hl2.le
    have k8 : (c + ε) * Real.logb 2 (N n) = (c + ε) * Real.log (N n) / Real.log 2 := by
      rw [Real.logb]; ring
    rw [k8, le_div_iff₀ hl2]
    linarith
  · have h1 := he.eventually_lt_const (u := γ / 2) (by positivity)
    have h2 : Tendsto (fun n : ℕ => γ / 2 * (n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [hN, h1, eventually_ge_atTop 1] with n k1 k2 k3
    have hn : (1:ℝ) ≤ n := by exact_mod_cast k3
    have hn2 : (0:ℝ) < (n:ℝ) ^ 2 := by positivity
    rw [div_lt_iff₀ hn2] at k2
    have : γ / 2 * n ≤ γ / 2 * n ^ 2 := by
      have : (n:ℝ) ≤ n ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith

/-- Forme existentielle, sans `sInf` : une infinité de `N` ont un bon pavage. -/
theorem infinite_bons (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ 2 ≤ N ∧ ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ (Real.pi * Real.log 2 / catalanG + ε) * Real.logb 2 N := by
  choose! N hN2 hL hlog using pour_n
  choose! L hL1 hL2 hL3 using hL
  have hlogn : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)) atTop (𝓝 0) := by
    exact Tendsto.comp (g := fun x : ℝ => Real.log x / id x) (f := fun n : ℕ => (n:ℝ))
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  -- erreurs explicites
  let g : ℕ → ℝ := fun n => 2 * n * (15623 / 10000 * (4 * Real.log n / Real.log 2) + 680033 / 100000) + 2
  let e : ℕ → ℝ := fun n => (2 * Real.arsinh 1 + Real.log 2) * n + n * (19 * Real.log 2 + 3 * Real.log n)
  have hg : Tendsto (fun n => g n / (n:ℝ) ^ 2) atTop (𝓝 0) := by
    have h := ((hlogn.const_mul (2 * (15623 / 10000) * 4 / Real.log 2)).add
      (hinv.const_mul (2 * 680033 / 100000))).add ((hinv.mul hinv).const_mul 2)
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    simp only [g]; field_simp
  have he : Tendsto (fun n => e n / (n:ℝ) ^ 2) atTop (𝓝 0) := by
    have h := (hinv.const_mul (2 * Real.arsinh 1 + Real.log 2 + 19 * Real.log 2)).add
      (hlogn.const_mul 3)
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [e]; field_simp; ring
  obtain ⟨h1, h2⟩ := limite_generale (fun n => (L n).length) N g e hg he (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine (hL3 n hn).trans ?_
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h3 : Real.logb 2 ((n:ℝ) ^ 3 + 1) ≤ 4 * Real.log n / Real.log 2 := by
      rw [Real.logb]
      have h4 : Real.log ((n:ℝ) ^ 3 + 1) ≤ 4 * Real.log n := by
        have e4 : 4 * Real.log n = Real.log ((n:ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
        rw [e4]
        apply Real.log_le_log (by positivity)
        have : (1:ℝ) ≤ n ^ 3 := one_le_pow₀ (by linarith)
        nlinarith
      exact div_le_div_of_nonneg_right h4 (Real.log_pos one_lt_two).le
    have h5 : 2 * (n:ℝ) * (15623 / 10000 * Real.logb 2 (n ^ 3 + 1) + 680033 / 100000)
        ≤ 2 * n * (15623 / 10000 * (4 * Real.log n / Real.log 2) + 680033 / 100000) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    simp only [g]; linarith) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine le_trans (le_of_eq ?_) (hlog n hn)
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    simp only [e]; push_cast; ring)
  obtain ⟨n, k1, k2, k3⟩ := ((h1 ε hε).and ((h2.eventually_ge_atTop (Real.log (N₀ + 1))).and
    (eventually_ge_atTop 2))).exists
  have hNpos : (0:ℝ) < N n := by exact_mod_cast (by have := hN2 n k3; omega : 0 < N n)
  have k4 := (Real.log_le_log_iff (by positivity) hNpos).1 k2
  have k5 : N₀ + 1 ≤ N n := by exact_mod_cast k4
  exact ⟨N n, by omega, hN2 n k3, L n, hL1 n k3, hL2 n k3, k1⟩

/-- Pour tout `ε > 0`, une infinité de `N` vérifient `f N ≤ (π ln 2 / G + ε) log₂ N`. -/
theorem f_le_infinite (ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ 2 ≤ N ∧ (f N : ℝ) ≤ (Real.pi * Real.log 2 / catalanG + ε) * Real.logb 2 N := by
  obtain ⟨N, h1, h2, L, hL, hg, hlen⟩ := infinite_bons ε hε N₀
  refine ⟨N, h1, h2, le_trans ?_ hlen⟩
  have : f N ≤ L.length := Nat.sInf_le ⟨L, hL, hg, rfl⟩
  exact_mod_cast this

/-- **Théorème.** `liminf f(N)/log₂ N ≤ π ln 2 / G`. -/
theorem liminf_f_le :
    liminf (fun N : ℕ => (f N : ℝ) / Real.logb 2 N) atTop
      ≤ Real.pi * Real.log 2 / ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2 := by
  change _ ≤ Real.pi * Real.log 2 / catalanG
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine liminf_le_of_frequently_le ?_ ?_
  · rw [frequently_atTop]
    intro N₀
    obtain ⟨N, h1, h2, h3⟩ := f_le_infinite ε hε N₀
    refine ⟨N, h1, ?_⟩
    rwa [div_le_iff₀ (Real.logb_pos one_lt_two (by exact_mod_cast h2))]
  · refine isBoundedUnder_of_eventually_ge (a := 0) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_two (by exact_mod_cast hN))

end Perkins
