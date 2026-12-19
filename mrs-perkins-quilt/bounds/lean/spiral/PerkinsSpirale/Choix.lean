import PerkinsSpirale.Algebre

/-! Lemme 2 avec les conductances `(m+1)/m` (au lieu de `u/q`, `q` fixe). -/

namespace BlocA
open Finset Matrix

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficient du monôme `R`, conductance `(u j + 1)/u j` aux sommets de `J`. -/
def cg (L : Matrix ι ι ℤ) (u : ι → ℕ) (J R : Finset ι) : ℤ :=
  (net L (fun i => if i ∈ R then 1 else if i ∈ J then (u i : ℤ) + 1 else 0)
    (fun i => if i ∈ R then 0 else if i ∈ J then (u i : ℤ) else 1)).det

theorem cg_empty (L : Matrix ι ι ℤ) (u : ι → ℕ) (R : Finset ι) : cg L u ∅ R = cf L 0 1 ∅ R := by
  simp [cg, cf]

theorem cg_bound (L : Matrix ι ι ℤ) (u : ι → ℕ) (M Λ : ℕ) (J R : Finset ι)
    (hΛ : ∀ i k, |L i k| ≤ Λ) (hu : ∀ j ∈ J, u j ≤ 1 + M) :
    |cg L u J R| ≤ (Fintype.card ι).factorial * (((1 + M) * Λ + (2 + M) : ℕ) : ℤ) ^ Fintype.card ι := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (x := (((1 + M) * Λ + (2 + M) : ℕ) : ℤ))
    (A := net L (fun i => if i ∈ R then 1 else if i ∈ J then (u i : ℤ) + 1 else 0)
    (fun i => if i ∈ R then 0 else if i ∈ J then (u i : ℤ) else 1)) (fun i k => by
      simp only [AbsoluteValue.abs_apply, net, of_apply]
      have h1 := hΛ i k
      have hΛ0 : (0:ℤ) ≤ Λ := Nat.cast_nonneg Λ
      have hM0 : (0:ℤ) ≤ M := Nat.cast_nonneg M
      refine (abs_add_le _ _).trans ?_
      push_cast
      refine add_le_add ?_ ?_
      · rw [abs_mul]
        refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
        split_ifs with h1 h2
        · simp; positivity
        · rw [Nat.abs_cast]; exact_mod_cast hu i h2
        · simp
      · split_ifs with h1 h2 h3
        · simp; omega
        · have := hu i h3
          rw [abs_of_nonneg (by positivity)]; push_cast; omega
        all_goals simp
        all_goals positivity)
  simpa [cg, nsmul_eq_mul] using this

theorem cg_step (L : Matrix ι ι ℤ) (u : ι → ℕ) (J R : Finset ι) (j : ι) (x : ℕ)
    (hj : j ∉ J) (hR : j ∉ R) :
    cg L (Function.update u j x) (insert j J) R = cg L u J (insert j R) * (x + 1) + cg L u J R * x := by
  have := net_affine L (fun i => if i ∈ R then 1 else if i ∈ J then (u i : ℤ) + 1 else 0)
    (fun i => if i ∈ R then 0 else if i ∈ J then (u i : ℤ) else 1) j (x + 1) x
  rw [mul_comm (cg L u J (insert j R)), mul_comm (cg L u J R)]
  convert this using 3 <;> unfold cg <;> congr 2 <;> funext i <;> by_cases hi : i = j <;>
    simp [hi, hj, hR]

theorem cg_insert (L : Matrix ι ι ℤ) (u : ι → ℕ) (J R : Finset ι) (j : ι) (hj : j ∉ J) (hR : j ∉ R) :
    cg L u (insert j J) R = cg L u J (insert j R) * (u j + 1) + cg L u J R * u j := by
  simpa using cg_step L u J R j (u j) hj hR

theorem choixM (L : Matrix ι ι ℤ) (hL : IsLap L) (s : ι) (B : Finset ι) (hs : s ∈ B)
    (h1 : ∀ p : ℕ, p.Prime → ∃ R ⊆ B, ¬ (p:ℤ) ∣ cf L 0 1 ∅ R)
    (M Λ : ℕ) (hM : 0 < M) (hΛ : ∀ i k, |L i k| ≤ Λ) (J : Finset ι) (hJ : J ⊆ B.erase s) :
    ∃ u : ι → ℕ, (∀ j ∈ J, 1 < u j ∧ u j ≤ 1 + M) ∧ ∃ h : ℕ, 0 < h ∧
      (∀ m d : ℕ, (∀ R ⊆ B \ J, (d:ℤ) ∣ m * cg L u J R) → d ∣ m * h) ∧
      h ^ M ≤ (2 * ((Fintype.card ι).factorial * ((1 + M) * Λ + (2 + M)) ^ Fintype.card ι) ^ 2
        * (M-1).factorial) ^ J.card := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, 1, one_pos, fun m d hd => ?_, by simp⟩
    have hg : (B.powerset.gcd (cf L 0 1 ∅)).natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      obtain ⟨R, hR, hnd⟩ := h1 p hp
      exact hnd ((Int.natCast_dvd.2 hpd).trans (Finset.gcd_dvd (mem_powerset.2 hR)))
    have := Finset.dvd_gcd (s := B.powerset) (f := fun R => (m:ℤ) * cf L 0 1 ∅ R) (a := (d:ℤ))
      fun R hR => by rw [← cg_empty L 0]; exact hd R (by simpa using hR)
    rw [Finset.gcd_mul_left, Int.normalize_of_nonneg (by positivity)] at this
    have := Int.natAbs_dvd_natAbs.2 this
    rw [Int.natAbs_mul, hg] at this
    simpa using this
  | insert j J hj ih =>
    obtain ⟨u, hu, h, hpos, hprop, hbound⟩ := ih ((subset_insert _ _).trans hJ)
    have hjB := mem_erase.1 (hJ (mem_insert_self j J))
    have hsJ : s ∉ J := fun h => (mem_erase.1 (hJ (mem_insert_of_mem h))).1 rfl
    let T := {R : Finset ι // R ∈ (B \ insert j J).powerset}
    have hT : ∀ R : T, R.1 ⊆ B \ insert j J := fun R => mem_powerset.1 R.2
    have hjT : ∀ R : T, j ∉ R.1 := fun R h => by simpa using hT R h
    let I0 : T := ⟨∅, by simp⟩
    let I1 : T := ⟨{s}, by simp [hs, hsJ, hjB.1.symm]⟩
    have hupos : ∀ i ∈ J, (0:ℤ) < u i := fun i hi => by
      have := (hu i hi).1
      exact_mod_cast (by omega : 0 < u i)
    have hD0 : cg L u J (insert j I0.1) * cg L u J I1.1 -
        cg L u J I0.1 * cg L u J (insert j I1.1) ≠ 0 := by
      have := hL.minor_ne (fun i => if i ∈ J then (u i : ℤ) + 1 else 0)
        (fun i => if i ∈ J then (u i : ℤ) else 1) s j hjB.1.symm
        (fun i _ _ => by split_ifs <;> positivity)
        (fun i _ _ => by split_ifs with h; exacts [hupos i h, one_pos])
      convert this using 4 <;> unfold cg <;> congr 2 <;> funext i <;> by_cases hi : i = j <;>
        by_cases hi' : i = s <;> simp [hi, hi', hj, hsJ, hjB.1, hjB.1.symm, I0, I1] <;> grind
    have hDe : (cg L u J (insert j I0.1) + cg L u J I0.1) * cg L u J (insert j I1.1) -
        cg L u J (insert j I0.1) * (cg L u J (insert j I1.1) + cg L u J I1.1)
        = -(cg L u J (insert j I0.1) * cg L u J I1.1 - cg L u J I0.1 * cg L u J (insert j I1.1)) := by
      ring
    obtain ⟨x, hx1, hx2, h', hpos', hprop', hb'⟩ := content_step
      (fun R : T => cg L u J (insert j R.1) + cg L u J R.1) (fun R : T => cg L u J (insert j R.1)) I0 I1
      (by rw [hDe]; exact neg_ne_zero.2 hD0) 1 M one_pos hM h
      (fun m d hd1 hd2 => hprop m d fun R hR => by
        by_cases hjR : j ∈ R
        · have := hd2 ⟨R.erase j, mem_powerset.2 fun i hi => by
            have h1 := mem_erase.1 hi
            have h2 := mem_sdiff.1 (hR h1.2)
            simp [h1.1, h2.1, h2.2]⟩
          simpa only [insert_erase hjR] using this
        · have hm : R ∈ (B \ insert j J).powerset := mem_powerset.2 fun i hi => by
            have h2 := mem_sdiff.1 (hR hi)
            have : i ≠ j := fun e => hjR (e ▸ hi)
            simp [this, h2.1, h2.2]
          have := dvd_sub (hd1 ⟨R, hm⟩) (hd2 ⟨R, hm⟩)
          simpa only [← mul_sub, add_sub_cancel_left] using this) hpos
    refine ⟨Function.update u j x, fun i hi => ?_, h', hpos', fun m d hd => hprop' m d fun R => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; simpa using ⟨hx1, hx2⟩
      · simpa [hij] using hu i ((mem_insert.1 hi).resolve_left hij)
    · have := hd R.1 (hT R)
      rw [cg_step L u J R.1 j x hj (hjT R)] at this
      convert this using 2
      push_cast; ring
    · refine hb'.trans ?_
      rw [card_insert_of_notMem hj, pow_succ, one_pow, mul_one]
      refine mul_le_mul' hbound ?_
      refine mul_le_mul_left ?_ _
      have hcf := fun R => cg_bound L u M Λ J R hΛ fun j hj => (hu j hj).2
      set X := (Fintype.card ι).factorial * ((1 + M) * Λ + (2 + M)) ^ Fintype.card ι with hX
      have hcf' : ∀ R, (cg L u J R).natAbs ≤ X := fun R => by
        have := hcf R
        rw [Int.abs_eq_natAbs] at this
        exact_mod_cast this
      rw [hDe, Int.natAbs_neg]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      nlinarith [Nat.mul_le_mul (hcf' (insert j I0.1)) (hcf' I1.1),
        Nat.mul_le_mul (hcf' I0.1) (hcf' (insert j I1.1))]

theorem cg_mono (L : Matrix ι ι ℤ) (u : ι → ℕ) (h0 : ∀ R, 0 ≤ cf L 0 1 ∅ R) (J : Finset ι) :
    (∀ j ∈ J, 1 ≤ u j) → ∀ R, Disjoint J R → cf L 0 1 ∅ R ≤ cg L u J R := by
  induction J using Finset.induction_on with
  | empty => intro _ R _; rw [cg_empty]
  | insert j J hj ih =>
    intro hu R hR
    rw [disjoint_insert_left] at hR
    rw [cg_insert L u J R j hj hR.1]
    have ih := ih fun i hi => hu i (mem_insert_of_mem hi)
    have h1 := ih R hR.2
    have h2 := ih (insert j R) (by rw [disjoint_insert_right]; exact ⟨hj, hR.2⟩)
    have h3 : (1:ℤ) ≤ u j := by exact_mod_cast hu j (mem_insert_self _ _)
    have h4 := mul_nonneg ((h0 _).trans h2) (by positivity : (0:ℤ) ≤ (u j : ℤ) + 1)
    nlinarith [h0 R]
end

theorem majorationM (n : ℕ) (hn : 2 ≤ n) :
    2 * ((n^2).factorial * ((1 + n^3) * n^2 + (2 + n^3)) ^ (n^2)) ^ 2 * (n^3-1).factorial
      ≤ (2 ^ 19 * n ^ 3) ^ (n^3) := by
  have h2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hV : 0 < n^2 := by positivity
  have hM : 0 < n^3 := by positivity
  have a1 : (n^2).factorial ≤ (n^2) ^ (n^2) := Nat.factorial_le_pow _
  have a2 : (1 + n^3) * n^2 + (2 + n^3) ≤ 4 * n^5 := by
    have h3 : n^3 ≤ n^5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4 : 2 * n^2 ≤ n^5 := by
      calc 2 * n^2 ≤ n * n^2 := Nat.mul_le_mul_right _ hn
        _ = n^3 := by ring
        _ ≤ n^5 := h3
    have h5 : 2 ≤ n^2 := by nlinarith
    have e : (1 + n^3) * n^2 = n^2 + n^5 := by ring
    omega
  have a3 : n^2 * (4 * n^5) ≤ 2 ^ (9*n) := by
    calc n^2 * (4 * n^5) = 2^2 * n^7 := by ring
      _ ≤ 2^(2*n) * (2^n)^7 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_left h2.le 7)
      _ = 2 ^ (9*n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have a4 : (n^2).factorial * ((1 + n^3) * n^2 + (2 + n^3)) ^ (n^2) ≤ 2 ^ (9 * n^3) := by
    calc _ ≤ (n^2) ^ (n^2) * (4 * n^5) ^ (n^2) := Nat.mul_le_mul a1 (Nat.pow_le_pow_left a2 _)
      _ = (n^2 * (4 * n^5)) ^ (n^2) := (mul_pow _ _ _).symm
      _ ≤ (2 ^ (9*n)) ^ (n^2) := Nat.pow_le_pow_left a3 _
      _ = 2 ^ (9 * n^3) := by rw [← pow_mul]; congr 1; ring
  have a5 : (n^3-1).factorial ≤ (n^3) ^ (n^3) :=
    (Nat.factorial_le (Nat.sub_le _ _)).trans (Nat.factorial_le_pow _)
  calc _ ≤ 2 ^ (n^3) * (2 ^ (9 * n^3)) ^ 2 * (n^3) ^ (n^3) := by
        gcongr
        exact Nat.le_self_pow hM.ne' 2
    _ = (2 ^ 19 * n ^ 3) ^ (n^3) := by
        have : (2:ℕ) ^ (9 * n^3) = (2^9)^(n^3) := pow_mul _ _ _
        rw [this, ← pow_mul, mul_comm (n^3) 2, pow_mul, ← mul_pow, ← mul_pow]
        congr 1

/-- Conductances `(u j + 1)/u j`, `2 ≤ u j ≤ n^3 + 1`. -/
theorem blocM (n V : ℕ) (hn : 2 ≤ n) (hV : V = n^2) (s : Fin V) (hs : (s:ℕ) = 0) (J : Finset (Fin V))
    (hJ : J = univ.filter fun i : Fin V => 0 < (i:ℕ) ∧ (i:ℕ) < n) :
    ∃ u : Fin V → ℕ, (∀ j ∈ J, 1 < u j ∧ u j ≤ 1 + n^3) ∧
      0 < cg (lapS n V (by omega)) u J {s} ∧ 0 < cg (lapS n V (by omega)) u J ∅ ∧
      Int.gcd (cg (lapS n V (by omega)) u J {s}) (cg (lapS n V (by omega)) u J ∅)
        ≤ (2 ^ 19 * n ^ 3) ^ (n-1) := by
  have hn0 : 0 < n := by omega
  set L := lapS n V hn0 with hLdef
  have hnn : n ≤ n^2 := Nat.le_self_pow (by norm_num) n
  have hM : 0 < n^3 := by positivity
  have hsJ : s ∉ J := by simp [hJ, hs]
  have hlem : ∀ p : ℕ, p.Prime → ∃ R ⊆ insert s J, ¬ (p:ℤ) ∣ cf L 0 1 ∅ R := by
    intro p hp
    obtain ⟨R, hR, hd⟩ := lemme1 n L (isLap_lapS n _ hn0).symm
      (fun i k h => by
        rw [hLdef, lapS_ne hn0 (by rintro rfl; omega), ite_eq_right]
        intro h'
        rcases h' with h' | h' | h' | h' <;> omega)
      (fun i k h => by
        rw [hLdef, lapS_ne hn0 (by rintro rfl; omega), ite_eq_left (show (spirale n V hn0).Adj i k from Or.inr (Or.inr (Or.inl h)))]) p hp
    refine ⟨R, fun i hi => ?_, by simpa [cf] using hd⟩
    have := hR i hi
    by_cases h0 : (i:ℕ) = 0
    · exact mem_insert.2 (Or.inl (Fin.ext (h0.trans hs.symm)))
    · exact mem_insert_of_mem (by simp only [hJ, mem_filter, mem_univ, true_and]; omega)
  have herase : (insert s J).erase s = J := erase_insert hsJ
  obtain ⟨u, hu, h, hpos, hprop, hb⟩ := choixM L (isLap_lapS n _ hn0) s (insert s J)
    (mem_insert_self _ _) hlem (n^3) (n^2) hM (fun i k => by
      have := lapS_bound n V hn0 i k
      exact this.trans (by exact_mod_cast hV.le)) J herase.ge
  have hcard : J.card = n - 1 := by
    have : J.map Fin.valEmbedding = Ioo 0 n := by
      ext x
      simp only [hJ, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ioo]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rw [← card_map, this, Nat.card_Ioo]; omega
  have h0 := cf_base_nonneg n V hn0
  have hu1 : ∀ j ∈ J, 1 ≤ u j := fun j hj => (hu j hj).1.le
  have hApos := (cf_single_pos n V hn0 s).trans_le (cg_mono L u h0 J hu1 {s} (by simpa using hsJ))
  have hBpos : 0 < cg L u J ∅ := by
    let j : Fin V := ⟨1, by omega⟩
    have hj : j ∈ J := by simp only [hJ, j, mem_filter, mem_univ, true_and]; omega
    rw [← insert_erase hj, cg_insert L u (J.erase j) ∅ j (by simp) (by simp)]
    have hu2 : ∀ i ∈ J.erase j, 1 ≤ u i := fun i hi => hu1 i (mem_of_mem_erase hi)
    have e1 := cg_mono L u h0 (J.erase j) hu2 (insert j ∅) (by simp)
    have e2 := cg_mono L u h0 (J.erase j) hu2 ∅ (by simp)
    have e3 : 0 < cf L 0 1 ∅ (insert j ∅) := by simpa using cf_single_pos n V hn0 j
    have e5 := mul_pos (e3.trans_le e1) (by positivity : (0:ℤ) < (u j : ℤ) + 1)
    have e6 := mul_nonneg ((h0 ∅).trans e2) (Nat.cast_nonneg (u j) : (0:ℤ) ≤ (u j : ℤ))
    linarith
  refine ⟨u, hu, hApos, hBpos, ?_⟩
  have hgh : Int.gcd (cg L u J {s}) (cg L u J ∅) ∣ h := by
    have := hprop 1 (Int.gcd (cg L u J {s}) (cg L u J ∅)) fun R hR => by
      have hR' : R ⊆ {s} := fun i hi => by
        have := mem_sdiff.1 (hR hi)
        rcases mem_insert.1 this.1 with h | h
        · simp [h]
        · exact absurd h this.2
      rw [Nat.cast_one, one_mul]
      rcases subset_singleton_iff.1 hR' with rfl | rfl
      · exact Int.gcd_dvd_right _ _
      · exact Int.gcd_dvd_left _ _
    simpa using this
  refine (Nat.le_of_dvd hpos hgh).trans ?_
  rw [hcard, Fintype.card_fin, hV] at hb
  have := hb.trans (Nat.pow_le_pow_left (majorationM n hn) (n-1))
  rw [← pow_mul, mul_comm (n^3), pow_mul] at this
  exact (Nat.pow_le_pow_iff_left hM.ne').1 this

end BlocA
