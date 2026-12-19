import Mathlib
open Real MeasureTheory Set intervalIntegral

namespace Spirale

/-- Constante de Catalan. -/
noncomputable def catalanG : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2

lemma int_da (s : ℝ) : ∫ a in (0:ℝ)..1, s / √(1 + a ^ 2 * s ^ 2) = arsinh s := by
  have h : ∀ a ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun a : ℝ => arsinh (a * s)) (s / √(1 + a ^ 2 * s ^ 2)) a := by
    intro a _
    have := ((hasDerivAt_id a).mul_const s).arsinh
    have e : (√(1 + (a * s) ^ 2))⁻¹ * (1 * s) = s / √(1 + a ^ 2 * s ^ 2) := by
      rw [mul_pow, one_mul, div_eq_inv_mul]
    rw [← e]; exact this
  rw [integral_eq_sub_of_hasDerivAt h]
  · simp
  · apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) fun a => ?_
    positivity

lemma int_dt {a : ℝ} (ha : 0 < a) :
    ∫ t in (0:ℝ)..(π / 2), sin t / √(1 + a ^ 2 * sin t ^ 2) = arctan a / a := by
  have h : ∀ t ∈ uIcc (0:ℝ) (π / 2),
      HasDerivAt (fun t : ℝ => -(1 / a) * arctan (a * cos t / √(1 + a ^ 2 * sin t ^ 2)))
        (sin t / √(1 + a ^ 2 * sin t ^ 2)) t := by
    intro t _
    have hp : 0 < 1 + a ^ 2 * sin t ^ 2 := by positivity
    have hw : 0 < √(1 + a ^ 2 * sin t ^ 2) := sqrt_pos.2 hp
    have h1 : HasDerivAt (fun t : ℝ => 1 + a ^ 2 * sin t ^ 2) (a ^ 2 * (2 * sin t * cos t)) t := by
      have := (((hasDerivAt_sin t).pow 2).const_mul (a ^ 2)).const_add 1
      convert this using 1
      simp
    have h2 := h1.sqrt hp.ne'
    have h3 := (((hasDerivAt_cos t).const_mul a).div h2 hw.ne').arctan.const_mul (-(1 / a))
    convert h3 using 1
    have hsq := sq_sqrt hp.le
    have hc := sin_sq_add_cos_sq t
    set w := √(1 + a ^ 2 * sin t ^ 2)
    have h4 : 1 + (a * cos t / w) ^ 2 = (1 + a ^ 2) / w ^ 2 := by
      field_simp
      rw [hsq]; linear_combination a ^ 2 * hc
    have h5 : (a * -sin t * w - a * cos t * (a ^ 2 * (2 * sin t * cos t) / (2 * w))) / w ^ 2
        = - a * sin t * (1 + a ^ 2) / w ^ 3 := by
      have h6 : 1 + a ^ 2 = w ^ 2 + a ^ 2 * cos t ^ 2 := by
        rw [hsq]; linear_combination (- a ^ 2) * hc
      rw [h6]
      field_simp
      ring
    simp only [Pi.div_apply] at *
    rw [h4, h5]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt h]
  · simp; ring
  · apply Continuous.intervalIntegrable
    refine continuous_sin.div (by fun_prop) fun a => ?_
    positivity

lemma int_arctan : ∫ a in (0:ℝ)..1, arctan a / a = catalanG := by
  have hi : ∀ k : ℕ, ∫ a in (0:ℝ)..1, a ^ (2 * k) / (2 * k + 1) = 1 / (2 * (k:ℝ) + 1) ^ 2 := by
    intro k
    rw [intervalIntegral.integral_div, integral_pow]
    push_cast
    simp
    field_simp
  have hs : Summable fun k : ℕ => 1 / (2 * (k:ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine this.of_nonneg_of_le (fun k => by positivity) fun k => ?_
    push_cast
    gcongr
    have : (0:ℝ) ≤ k := k.cast_nonneg
    linarith
  have H := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioc (0:ℝ) 1))
    (F := fun (k : ℕ) (a : ℝ) => (-1) ^ k * (a ^ (2 * k) / (2 * k + 1))) ?_ ?_
  · rw [intervalIntegral.integral_of_le zero_le_one]
    have e : ∀ k : ℕ, ∫ a in Ioc (0:ℝ) 1, (-1) ^ k * (a ^ (2 * k) / (2 * k + 1))
        = (-1 : ℝ) ^ k / (2 * k + 1) ^ 2 := by
      intro k
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one, hi]
      ring
    simp only [e] at H
    rw [catalanG, H.tsum_eq]
    apply MeasureTheory.integral_congr_ae
    have h1 : ∀ᵐ a ∂(volume.restrict (Ioc (0:ℝ) 1)), a ≠ 1 :=
      ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with a h1 h2
    have hlt : a < 1 := lt_of_le_of_ne h2.2 h1
    have := (Real.hasSum_arctan (x := a) (by rw [norm_eq_abs, abs_of_pos h2.1]; exact hlt)).div_const a
    rw [← this.tsum_eq]
    congr 1; ext k
    have := h2.1.ne'
    push_cast
    field_simp
    ring
  · intro k
    exact (Continuous.integrableOn_Ioc (by fun_prop))
  · refine hs.congr fun k => ?_
    rw [← hi k, intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro a ha
    have := ha.1
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]

/-- L'intégrale simple qui remplace l'intégrale double. -/
theorem int_arsinh_sin : ∫ t in (0:ℝ)..(π / 2), arsinh (sin t) = catalanG := by
  simp only [← int_da]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
  · rw [← int_arctan]
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [uIoc_of_le zero_le_one] at ha
    exact int_dt ha.1
  · have hc : Continuous (Function.uncurry fun t a : ℝ => sin t / √(1 + a ^ 2 * sin t ^ 2)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
      positivity
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
end Spirale
