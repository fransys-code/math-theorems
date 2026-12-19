import Mathlib
import PerkinsSpirale.Integrale
import PerkinsSpirale.Determinant
open Real Matrix
open scoped Kronecker MatrixOrder

namespace Spirale

/-! ### 5. La spirale -/
/-- Laplacien de la spirale : arêtes `i ~ i+1` et `i ~ i+n` sur `0..n²-1`. -/
def spirale (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin (n * n)) (Fin (n * n)) R :=
  ∑ i : Fin (n * n), ((if h : i.1 + 1 < n * n then arete i ⟨i.1 + 1, h⟩ else 0)
    + (if h : i.1 + n < n * n then arete i ⟨i.1 + n, h⟩ else 0))

/-- `diag(x_0, …, x_{n-1}, 0, …, 0)`. -/
def terre {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) : Matrix (Fin (n * n)) (Fin (n * n)) R :=
  diagonal fun i => if h : i.1 < n then x ⟨i.1, h⟩ else 0

/-- Grille `n × n`, première ligne reliée à la terre. -/
noncomputable def grille (n : ℕ) (hn : 0 < n) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (chemin ℝ n + single ⟨0, hn⟩ ⟨0, hn⟩ 1) ⊗ₖ 1 + 1 ⊗ₖ chemin ℝ n

section quad
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma arete_quad (a b : V) (v : V → ℝ) : v ⬝ᵥ arete a b *ᵥ v = (v a - v b) ^ 2 := by
  rw [arete_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_single_one, dotProduct_single_one,
    smul_eq_mul, sq]

lemma arete_symm (a b : V) : (arete a b : Matrix V V ℝ)ᵀ = arete a b := by
  rw [arete, transpose_vecMulVec]

lemma arete_dite_quad {p : Prop} [Decidable p] (a : V) (f : p → V) (v : V → ℝ) :
    v ⬝ᵥ (if h : p then arete a (f h) else 0 : Matrix V V ℝ) *ᵥ v
      = if h : p then (v a - v (f h)) ^ 2 else 0 := by
  split_ifs
  · exact arete_quad _ _ _
  · simp

lemma chemin_quad (n : ℕ) (v : Fin n → ℝ) : v ⬝ᵥ chemin ℝ n *ᵥ v
    = ∑ i : Fin n, if h : i.1 + 1 < n then (v i - v ⟨i.1 + 1, h⟩) ^ 2 else 0 := by
  rw [chemin, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact arete_quad _ _ _
  · simp

lemma chemin_symm (n : ℕ) : (chemin ℝ n)ᵀ = chemin ℝ n := by
  rw [chemin, transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact arete_symm _ _
  · simp

lemma spirale_quad (n : ℕ) (v : Fin (n * n) → ℝ) : v ⬝ᵥ spirale ℝ n *ᵥ v
    = ∑ i : Fin (n * n), ((if h : i.1 + 1 < n * n then (v i - v ⟨i.1 + 1, h⟩) ^ 2 else 0)
      + (if h : i.1 + n < n * n then (v i - v ⟨i.1 + n, h⟩) ^ 2 else 0)) := by
  rw [spirale, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact congrArg₂ _ (arete_dite_quad _ _ _) (arete_dite_quad _ _ _)

lemma spirale_symm (n : ℕ) : (spirale ℝ n)ᵀ = spirale ℝ n := by
  rw [spirale, transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_add]
  congr 1 <;> split_ifs <;> first | exact arete_symm _ _ | simp

lemma kron_un_quad {W : Type*} [Fintype W] [DecidableEq W] (T : Matrix V V ℝ) (v : V × W → ℝ) :
    v ⬝ᵥ (T ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ v = ∑ c, (fun r => v (r, c)) ⬝ᵥ T *ᵥ fun r => v (r, c) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  simp

lemma un_kron_quad {W : Type*} [Fintype W] [DecidableEq W] (T : Matrix V V ℝ) (v : W × V → ℝ) :
    v ⬝ᵥ ((1 : Matrix W W ℝ) ⊗ₖ T) *ᵥ v = ∑ r, (fun c => v (r, c)) ⬝ᵥ T *ᵥ fun c => v (r, c) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp [ite_mul, Finset.sum_ite_eq, Finset.sum_comm (γ := V)]
end quad

lemma grille_quad (n : ℕ) (hn : 0 < n) (v : Fin n × Fin n → ℝ) : v ⬝ᵥ grille n hn *ᵥ v
    = ∑ r : Fin n, ∑ c : Fin n, ((if h : c.1 + 1 < n then (v (r, c) - v (r, ⟨c.1 + 1, h⟩)) ^ 2 else 0)
      + (if h : r.1 + 1 < n then (v (r, c) - v (⟨r.1 + 1, h⟩, c)) ^ 2 else 0)
      + (if r.1 = 0 then v (r, c) ^ 2 else 0)) := by
  rw [grille, Matrix.add_mulVec, dotProduct_add, kron_un_quad, un_kron_quad]
  simp only [Matrix.add_mulVec, dotProduct_add, chemin_quad, Finset.sum_add_distrib]
  have : ∀ c : Fin n, (fun r => v (r, c)) ⬝ᵥ (single ⟨0, hn⟩ ⟨0, hn⟩ (1:ℝ)) *ᵥ (fun r => v (r, c))
      = ∑ r : Fin n, if r.1 = 0 then v (r, c) ^ 2 else 0 := by
    intro c
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [single_mulVec, sq, dotProduct, Function.update_apply]
    · intro b _ hb; rw [ite_eq_right]; intro h; exact hb (Fin.ext h)
    · simp
  simp only [this]
  rw [Finset.sum_comm (f := fun (c r : Fin n) => if r.1 = 0 then v (r, c) ^ 2 else 0),
    Finset.sum_comm (f := fun (c r : Fin n) =>
      if h : r.1 + 1 < n then (v (r, c) - v (⟨r.1 + 1, h⟩, c)) ^ 2 else 0)]
  ring

lemma grille_symm (n : ℕ) (hn : 0 < n) : (grille n hn)ᵀ = grille n hn := by
  rw [grille, transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_add,
    chemin_symm, transpose_single, transpose_one]

/-- La spirale mise à la terre domine la grille (ordre de Loewner). -/
lemma grille_le_spirale (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ j, 1 ≤ x j) :
    ((spirale ℝ n + terre n x).submatrix finProdFinEquiv finProdFinEquiv - grille n hn).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, grille_symm,
      transpose_submatrix, transpose_add, spirale_symm, terre, diagonal_transpose]
  intro v
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, grille_quad]
  set w : Fin (n * n) → ℝ := v ∘ finProdFinEquiv.symm with hw
  have hv : v = w ∘ finProdFinEquiv := by ext; simp [hw]
  have e : v ⬝ᵥ (spirale ℝ n + terre n x).submatrix finProdFinEquiv finProdFinEquiv *ᵥ v
      = w ⬝ᵥ (spirale ℝ n + terre n x) *ᵥ w := by
    rw [submatrix_mulVec_equiv, ← hw, hv, comp_equiv_dotProduct_comp_equiv]
  rw [e, Matrix.add_mulVec, dotProduct_add, spirale_quad]
  have ht : w ⬝ᵥ terre n x *ᵥ w
      = ∑ i : Fin (n * n), (if h : i.1 < n then x ⟨i.1, h⟩ else 0) * w i ^ 2 := by
    simp only [dotProduct, terre, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [ht, ← Finset.sum_add_distrib, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
  have hval : ∀ a b : Fin n, (finProdFinEquiv (a, b)).1 = b.1 + n * a.1 := fun a b => rfl
  have hvw : ∀ a b, v (a, b) = w (finProdFinEquiv (a, b)) := fun a b => by rw [hv]; rfl
  have hc := c.2
  have hr := r.2
  have hrn : n * r.1 + n ≤ n * n := by nlinarith
  refine add_le_add (add_le_add ?_ ?_) ?_
  · split_ifs with h1 h2 h2
    · rw [hvw, hvw]; apply le_of_eq; congr 3; ext; simp [hval]; omega
    · rw [hval] at h2; omega
    · positivity
    · rfl
  · split_ifs with h1 h2 h2
    · rw [hvw, hvw]; apply le_of_eq; congr 3; ext; simp [hval]; ring
    · exfalso; apply h2; rw [hval]; nlinarith
    · positivity
    · rfl
  · by_cases h : r.1 = 0
    · have : (finProdFinEquiv (r, c)).1 < n := by rw [hval, h]; omega
      simp only [h, this, ite_true, dite_true, hvw]
      nlinarith [hx ⟨_, this⟩, sq_nonneg (w (finProdFinEquiv (r, c)))]
    · simp only [h, ite_false]
      split_ifs with h3
      · exact mul_nonneg (zero_le_one.trans (hx _)) (sq_nonneg _)
      · simp

/-! ### 6. Minoration du déterminant de la grille -/
lemma det_tri_ge (n j : ℕ) (hj : j < n) :
    exp (2 * n * arsinh (sin (π * j / (2 * n)))) / 2 ≤ (tri (vp n j) n).det := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj.le
  have hs : 0 ≤ sin (π * j / (2 * n)) := by
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  set a := arsinh (sin (π * j / (2 * n))) with ha
  have ha0 : 0 ≤ a := arsinh_nonneg_iff.2 hs
  have hrq : exp (2 * a) * exp (-(2 * a)) = 1 := by rw [← exp_add]; simp
  have hvp : vp n j = exp (2 * a) + exp (-(2 * a)) - 2 := by
    have h1 : vp n j = 4 * sin (π * j / (2 * n)) ^ 2 := by
      rw [vp, show π * (j:ℝ) / n = 2 * (π * j / (2 * n)) by field_simp, cos_two_mul, cos_sq']; ring
    have h2 : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
    rw [h1, ← sinh_arsinh (sin _), ← ha, sinh_eq, show 2 * a = a + a by ring,
      show -(a + a) = -a + -a by ring, exp_add, exp_add]
    linear_combination (-2) * h2
  have hd := det_tri _ _ hrq n
  rw [← hvp] at hd
  have hr : 1 ≤ exp (2 * a) := one_le_exp (by positivity)
  have hq : 0 < exp (-(2 * a)) ^ n := by positivity
  rw [show 2 * (n:ℝ) * a = n * (2 * a) by ring, exp_natCast_mul]
  set r := exp (2 * a)
  have hrn : 0 < r ^ n := by positivity
  have : (r + 1) * (r ^ n / 2) ≤ (r + 1) * (tri (vp n j) n).det := by
    rw [hd, pow_succ]; nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

theorem det_grille_ge (n : ℕ) (hn : 0 < n) :
    ∏ j : Fin n, (exp (2 * n * arsinh (sin (π * j / (2 * n)))) / 2) ≤ (grille n hn).det := by
  obtain ⟨P, hP, h⟩ := chemin_diagonalisable n
  rw [grille, det_somme _ _ P _ hP h]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  rw [tri_eq]
  exact det_tri_ge n j j.2

lemma grille_posDef (n : ℕ) (hn : 0 < n) : (grille n hn).PosDef := by
  have h : (grille n hn).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, grille_symm], fun v => ?_⟩
    rw [star_trivial, grille_quad]
    refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => ?_
    have h1 : 0 ≤ (if h : c.1 + 1 < n then (v (r, c) - v (r, ⟨c.1 + 1, h⟩)) ^ 2 else 0) := by
      split_ifs <;> positivity
    have h2 : 0 ≤ (if h : r.1 + 1 < n then (v (r, c) - v (⟨r.1 + 1, h⟩, c)) ^ 2 else 0) := by
      split_ifs <;> positivity
    have h3 : 0 ≤ (if r.1 = 0 then v (r, c) ^ 2 else 0) := by split_ifs <;> positivity
    linarith
  rw [h.posDef_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact ((Finset.prod_pos fun _ _ => by positivity).trans_le (det_grille_ge n hn)).ne'

/-! ### 7. Somme de Riemann (fonction croissante, aucune singularité) -/
lemma riemann (n : ℕ) (hn : 0 < n) :
    2 * n / π * catalanG - arsinh 1 ≤ ∑ j : Fin n, arsinh (sin (π * j / (2 * n))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun t => arsinh (sin (π / (2 * n) * t))
  have hf : MonotoneOn f (Set.Icc (0:ℝ) (0 + n)) := by
    intro a ha b hb hab
    have hk : 0 < π / (2 * n) := by positivity
    have hb2 : π / (2 * n) * b ≤ π / 2 := by
      have : b ≤ n := by simpa using hb.2
      calc π / (2 * n) * b ≤ π / (2 * n) * n := by gcongr
        _ = π / 2 := by field_simp
    have ha0 : 0 ≤ π / (2 * n) * a := mul_nonneg hk.le ha.1
    have hab' : π / (2 * n) * a ≤ π / (2 * n) * b := by gcongr
    exact arsinh_le_arsinh.2 (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hb2 hab')
  have h1 := hf.integral_le_sum
  have h2 : ∫ t in (0:ℝ)..(0 + n), f t = 2 * n / π * catalanG := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 0 + (n:ℝ))
      (fun t => arsinh (sin t)) (c := π / (2 * n)) (by positivity)
    simp only [f]
    rw [this, mul_zero, zero_add, show π / (2 * n) * n = π / 2 by field_simp, int_arsinh_sin,
      smul_eq_mul, inv_div]
  have h3 := Finset.sum_range_succ (fun i : ℕ => f i) n
  rw [Finset.sum_range_succ'] at h3
  have h4 : f n = arsinh 1 := by
    simp only [f]; rw [show π / (2 * n) * n = π / 2 by field_simp, sin_pi_div_two]
  have h5 : f (0:ℕ) = 0 := by simp [f]
  have h6 : ∑ j : Fin n, arsinh (sin (π * j / (2 * n))) = ∑ i ∈ Finset.range n, f i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => f i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f]; congr 2; ring
  rw [h2] at h1
  simp only [zero_add] at h1
  rw [h6]; linarith

/-- **Minoration du déterminant**, explicite, pour tout `n ≥ 1`. -/
theorem det_spirale_ge (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ j, 1 ≤ x j) :
    exp (4 * catalanG / π * n ^ 2 - (2 * arsinh 1 + log 2) * n)
      ≤ (spirale ℝ n + terre n x).det := by
  have h1 := det_le_det (grille_posDef n hn) (grille_le_spirale n hn x hx)
  rw [det_submatrix_equiv_self] at h1
  refine le_trans ?_ ((det_grille_ge n hn).trans h1)
  have e : ∏ j : Fin n, (exp (2 * n * arsinh (sin (π * j / (2 * n)))) / 2)
      = exp (∑ j : Fin n, (2 * n * arsinh (sin (π * j / (2 * n))) - log 2)) := by
    rw [exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [exp_sub, exp_log two_pos]
  rw [e, exp_le_exp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left (riemann n hn) (by positivity : (0:ℝ) ≤ 2 * n)
  have h3 : 2 * (n:ℝ) * (2 * n / π * catalanG - arsinh 1)
      = 4 * catalanG / π * n ^ 2 - 2 * arsinh 1 * n := by ring
  linarith

/-- Forme utilisée en section 5 : `A' + B' = ∏ q_j · P(1, u_1/q_1, …)`. -/
theorem spirale_entiere (n : ℕ) (hn : 0 < n) (u q : Fin n → ℕ) (hq : ∀ j, 0 < q j)
    (hu : ∀ j, q j ≤ u j) (N : ℕ)
    (hN : ((∏ j, q j : ℕ) : ℝ) * (spirale ℝ n + terre n fun j => (u j / q j : ℝ)).det ≤ N) :
    4 * catalanG / π * n ^ 2 - (2 * arsinh 1 + log 2) * n ≤ log N := by
  have h := det_spirale_ge n hn (fun j => (u j / q j : ℝ)) fun j => by
    rw [one_le_div (by exact_mod_cast hq j)]; exact_mod_cast hu j
  have h1 : (1:ℝ) ≤ ((∏ j, q j : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (hq j).ne')
  have h0 := (exp_pos _).trans_le h
  have h2 : exp (4 * catalanG / π * n ^ 2 - (2 * arsinh 1 + log 2) * n) ≤ N := by
    nlinarith
  exact (le_log_iff_exp_le ((exp_pos _).trans_le h2)).2 h2

lemma catalanG_pos : 0 < catalanG := by
  rw [← int_arsinh_sin]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (continuous_arsinh.comp continuous_sin).intervalIntegrable _ _
  · intro t ht; exact arsinh_pos_iff.2 (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos]))
  · positivity

/-- Passage à la limite : `K ≤ 4n² + o(n²)` carrés et `log N ≥ (4G/π)n² - cn`. -/
theorem limite (K N : ℕ → ℕ) (g : ℕ → ℝ) (c : ℝ)
    (hg : Filter.Tendsto (fun n => g n / (n:ℝ) ^ 2) Filter.atTop (nhds 0))
    (hK : ∀ᶠ n : ℕ in Filter.atTop, (K n : ℝ) ≤ 4 * n ^ 2 + g n)
    (hN : ∀ᶠ n : ℕ in Filter.atTop, 4 * catalanG / π * n ^ 2 - c * n ≤ log (N n))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, (K n : ℝ) / logb 2 (N n) ≤ π * log 2 / catalanG + ε := by
  have hG := catalanG_pos
  have h1 : Filter.Tendsto (fun n : ℕ => (4 + g n / (n:ℝ) ^ 2) * log 2 /
      (4 * catalanG / π - c * (n:ℝ)⁻¹)) Filter.atTop (nhds (π * log 2 / catalanG)) := by
    have h2 := ((hg.const_add 4).mul_const (log 2)).div
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c |>.const_sub (4 * catalanG / π))
      (by simp; positivity)
    convert h2 using 2
    field_simp; ring
  have h3 : Filter.Tendsto (fun n : ℕ => 4 * catalanG / π - c * (n:ℝ)⁻¹) Filter.atTop
      (nhds (4 * catalanG / π - c * 0)) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c |>.const_sub (4 * catalanG / π)
  have h4 := h3.eventually_const_lt (u := 0) (by simp; positivity)
  filter_upwards [hK, hN, h4, h1.eventually_lt_const (lt_add_of_pos_right _ hε),
    Filter.eventually_gt_atTop 0] with n k1 k2 k3 k4 k5
  refine le_trans ?_ k4.le
  have hn : (0:ℝ) < n := by exact_mod_cast k5
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have e : 4 * catalanG / π * n ^ 2 - c * n = (4 * catalanG / π - c * (n:ℝ)⁻¹) * n ^ 2 := by
    field_simp
  rw [e] at k2
  have hp : 0 < (4 * catalanG / π - c * (n:ℝ)⁻¹) * n ^ 2 := by positivity
  rw [logb, div_div_eq_mul_div]
  calc (K n : ℝ) * log 2 / log (N n)
      ≤ (4 * n ^ 2 + g n) * log 2 / ((4 * catalanG / π - c * (n:ℝ)⁻¹) * n ^ 2) := by
        gcongr
        exact mul_nonneg ((Nat.cast_nonneg _).trans k1) hl2.le
    _ = _ := by
      rw [show (4 * (n:ℝ) ^ 2 + g n) = (4 + g n / (n:ℝ) ^ 2) * n ^ 2 by field_simp]
      rw [mul_right_comm, mul_div_mul_right _ _ (by positivity)]

end Spirale
