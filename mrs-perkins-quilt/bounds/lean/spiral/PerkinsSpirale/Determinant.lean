import Mathlib
open Real Matrix
open scoped Kronecker MatrixOrder

namespace Spirale

/-! ### 1. Monotonie du déterminant -/
section mono
variable {m : Type*} [Fintype m] [DecidableEq m]

lemma one_le_det_one_add {C : Matrix m m ℝ} (hC : C.PosSemidef) : 1 ≤ (1 + C).det := by
  have hA : (1 + C).IsHermitian := isHermitian_one.add hC.1
  rw [hA.det_eq_prod_eigenvalues]
  have h1 : ∀ i, 1 ≤ hA.eigenvalues i := fun i => by
    rw [hA.eigenvalues_eq i, Matrix.add_mulVec, one_mulVec, dotProduct_add, map_add]
    have h2 := hC.re_dotProduct_nonneg (hA.eigenvectorBasis i)
    have h3 : RCLike.re (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis i)) = (1:ℝ) := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hA.eigenvectorBasis.orthonormal.1 i]
      simp
    linarith
  calc (1:ℝ) = ∏ _i : m, (1:ℝ) := by simp
    _ ≤ ∏ i, hA.eigenvalues i := by gcongr with i _; exact h1 i

theorem det_le_det {G M : Matrix m m ℝ} (hG : G.PosDef) (h : (M - G).PosSemidef) :
    G.det ≤ M.det := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hB
  have hd : 0 < G.det := hG.det_pos
  have hBu : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]; rintro h0
    rw [hB, det_mul, h0, mul_zero] at hd
    exact hd.false
  have hC := h.conjTranspose_mul_mul_same B⁻¹
  have e : M = Bᴴ * (1 + B⁻¹ᴴ * (M - G) * B⁻¹) * B := by
    have h1 : B⁻¹ * B = 1 := nonsing_inv_mul _ hBu
    have h2 : Bᴴ * B⁻¹ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
    calc M = G + (M - G) := by abel
      _ = Bᴴ * B + (Bᴴ * B⁻¹ᴴ) * (M - G) * (B⁻¹ * B) := by rw [h1, h2, ← hB]; simp
      _ = _ := by noncomm_ring
  have h3 := one_le_det_one_add hC
  rw [e, det_mul, det_mul, mul_right_comm, ← det_mul, ← hB]
  nlinarith
end mono

/-! ### 2. Déterminant d'une somme de Kronecker -/
theorem det_somme {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (T : Matrix m m ℝ) (K P : Matrix n n ℝ) (lam : n → ℝ) (hP : P.det ≠ 0)
    (h : K * P = P * diagonal lam) :
    (T ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ K).det = ∏ j, (T + lam j • 1).det := by
  have e : (T ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ K) * ((1 : Matrix m m ℝ) ⊗ₖ P)
      = ((1 : Matrix m m ℝ) ⊗ₖ P) * blockDiagonal fun j => T + lam j • 1 := by
    have : (blockDiagonal fun j => T + lam j • 1)
        = T ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ diagonal lam := by
      ext ⟨a, b⟩ ⟨c, d⟩
      by_cases hbd : b = d <;> simp [blockDiagonal_apply, one_apply, diagonal_apply, hbd, mul_comm]
    rw [this, add_mul, mul_add]
    simp only [← mul_kronecker_mul, one_mul, mul_one, h]
  have h2 := congrArg det e
  rw [det_mul, det_mul, det_blockDiagonal, mul_comm] at h2
  refine mul_left_cancel₀ ?_ h2
  rw [det_kronecker]; simp [hP]

/-! ### 3. Le chemin -/
/-- Matrice `(e_a - e_b)(e_a - e_b)ᵀ` d'une arête unité. -/
def arete {V R : Type*} [DecidableEq V] [CommRing R] (a b : V) : Matrix V V R :=
  vecMulVec (Pi.single a 1 - Pi.single b 1) (Pi.single a 1 - Pi.single b 1)

/-- Laplacien du chemin à `n` sommets. -/
def chemin (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  ∑ i : Fin n, if h : i.1 + 1 < n then arete i ⟨i.1 + 1, h⟩ else 0

lemma arete_mulVec {V : Type*} [Fintype V] [DecidableEq V] (a b : V) (v : V → ℝ) :
    arete a b *ᵥ v = (v a - v b) • (Pi.single a 1 - Pi.single b 1) := by
  rw [arete, vecMulVec_mulVec]
  ext i; simp [sub_dotProduct, mul_comm]

lemma chemin_mulVec (n : ℕ) (w : ℕ → ℝ) (i : Fin n) :
    (chemin ℝ n *ᵥ fun j => w j) i
      = (if i.1 + 1 < n then w i - w (i + 1) else 0) - (if 0 < i.1 then w (i - 1) - w i else 0) := by
  rw [chemin, Matrix.sum_mulVec, Finset.sum_apply]
  have : ∀ j : Fin n, ((if h : j.1 + 1 < n then arete j ⟨j.1 + 1, h⟩ else 0 : Matrix _ _ ℝ)
      *ᵥ fun j => w j) i = (if j = i then (if i.1 + 1 < n then w i - w (i + 1) else 0) else 0)
        - (if j.1 + 1 = i.1 then w (i - 1) - w i else 0) := by
    intro j
    by_cases h : j.1 + 1 < n
    · simp only [h, dite_eq_left, arete_mulVec, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
        smul_eq_mul, Fin.ext_iff]
      by_cases h1 : i.1 = j.1
      · simp [h1, h]
      · by_cases h2 : i.1 = j.1 + 1
        · simp [h2]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    · have h2 : j.1 + 1 ≠ i.1 := by omega
      by_cases h1 : j = i
      · subst h1; simp [h]
      · simp [h, h1, h2]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib]
  congr 1
  · simp
  · split_ifs with h0
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp; omega
      · intro b _ hb
        rw [ite_eq_right]; intro h; apply hb; ext; simp; omega
      · simp
    · apply Finset.sum_eq_zero; intro j _; rw [ite_eq_right]; omega

/-- Valeurs propres du chemin. -/
noncomputable def vp (n : ℕ) (j : ℕ) : ℝ := 2 - 2 * cos (π * j / n)

lemma chemin_vecteur_propre (n : ℕ) (j : ℕ) (hn : 0 < n) :
    chemin ℝ n *ᵥ (fun i : Fin n => cos ((2 * (i : ℕ) + 1) * (π * j / (2 * n))))
      = vp n j • fun i : Fin n => cos ((2 * (i : ℕ) + 1) * (π * j / (2 * n))) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set t := π * j / (2 * n) with ht
  have hvp : vp n j = 2 - 2 * cos (2 * t) := by rw [vp, ht]; congr 3; field_simp
  ext i
  rw [chemin_mulVec n (fun i => cos ((2 * (i : ℝ) + 1) * t)) i]
  simp only [Pi.smul_apply, smul_eq_mul, hvp]
  have hp : cos ((2 * ((i.1 + 1 : ℕ) : ℝ) + 1) * t)
      = cos ((2 * (i.1:ℝ) + 1) * t) * cos (2 * t) - sin ((2 * (i.1:ℝ) + 1) * t) * sin (2 * t) := by
    rw [← cos_add]; push_cast; ring_nf
  have hm : cos ((2 * (i.1:ℝ) + 1) * t - 2 * t)
      = cos ((2 * (i.1:ℝ) + 1) * t) * cos (2 * t) + sin ((2 * (i.1:ℝ) + 1) * t) * sin (2 * t) :=
    cos_sub _ _
  have A : (if i.1 + 1 < n then cos ((2 * (i.1 : ℝ) + 1) * t)
      - cos ((2 * ((i.1 + 1 : ℕ) : ℝ) + 1) * t) else 0)
      = cos ((2 * (i.1 : ℝ) + 1) * t) - cos ((2 * ((i.1 + 1 : ℕ) : ℝ) + 1) * t) := by
    split_ifs with h
    · rfl
    · have hi : n = i.1 + 1 := by omega
      have e1 : (2 * ((i.1 + 1 : ℕ) : ℝ) + 1) * t = j * π + t := by
        rw [← hi, ht]; field_simp
      have e2 : (2 * (i.1 : ℝ) + 1) * t = j * π - t := by
        have : (i.1 : ℝ) = n - 1 := by
          have : (n : ℝ) = i.1 + 1 := by exact_mod_cast hi
          linarith
        rw [this, ht]; field_simp; ring
      rw [e1, e2, cos_add, cos_sub, sin_nat_mul_pi]; ring
  have B : (if 0 < i.1 then cos ((2 * ((i.1 - 1 : ℕ) : ℝ) + 1) * t)
      - cos ((2 * (i.1 : ℝ) + 1) * t) else 0)
      = cos ((2 * (i.1:ℝ) + 1) * t - 2 * t) - cos ((2 * (i.1 : ℝ) + 1) * t) := by
    split_ifs with h
    · rw [Nat.cast_sub h]; push_cast; ring_nf
    · have : i.1 = 0 := by omega
      rw [this]; push_cast
      rw [show (2 * 0 + 1) * t - 2 * t = -((2 * 0 + 1) * t) by ring, cos_neg]; ring
  rw [A, B, hp, hm]; ring

lemma vp_injective (n : ℕ) : Function.Injective fun j : Fin n => vp n j := by
  intro a b h
  have hn : 0 < (n : ℝ) := by exact_mod_cast a.pos
  have key : ∀ c : Fin n, π * (c.1 : ℝ) / n ∈ Set.Icc 0 π := fun c => by
    have : (c.1 : ℝ) ≤ n := by exact_mod_cast c.2.le
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hn]; gcongr
  have := injOn_cos (key a) (key b) (by simp only [vp] at h; linarith)
  have h2 : (a.1 : ℝ) = b.1 := by
    field_simp at this; exact this
  exact Fin.ext (by exact_mod_cast h2)

theorem chemin_diagonalisable (n : ℕ) : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.det ≠ 0 ∧
    chemin ℝ n * P = P * diagonal fun j : Fin n => vp n j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by simp, by ext i; exact i.elim0⟩
  let P : Matrix (Fin n) (Fin n) ℝ :=
    of fun i j => cos ((2 * (i.1 : ℝ) + 1) * (π * j.1 / (2 * n)))
  refine ⟨P, ?_, ?_⟩
  · have hli : LinearIndependent ℝ P.col := by
      refine Module.End.eigenvectors_linearIndependent' (toLin' (chemin ℝ n))
        (fun j : Fin n => vp n j) (vp_injective n) _ fun j => ?_
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
      refine ⟨by rw [Matrix.toLin'_apply]; exact chemin_vecteur_propre n j hn, fun h0 => ?_⟩
      have h1 := congrFun h0 ⟨0, hn⟩
      simp only [P, Matrix.col, transpose_apply, of_apply, Pi.zero_apply] at h1
      refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' h1
      · have : 0 ≤ (2 * ((0 : ℕ) : ℝ) + 1) * (π * j.1 / (2 * n)) := by positivity
        linarith [pi_pos]
      · have hj : (j.1 : ℝ) < n := by exact_mod_cast j.2
        have : (0:ℝ) < n := by positivity
        rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith [pi_pos]
    have := (linearIndependent_col_iff_isUnit.1 hli)
    exact ((isUnit_iff_isUnit_det _).1 this).ne_zero
  · ext i j
    have := congrFun (chemin_vecteur_propre n j hn) i
    rw [mul_diagonal, mul_comm, Matrix.mul_apply]
    exact this

/-! ### 4. Déterminant tridiagonal -/
/-- chemin + arête vers la terre au sommet 0 + `l` partout -/
def tri (l : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := of fun i j =>
  if i.1 = j.1 then (if i.1 + 1 = n then 1 + l else 2 + l)
  else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

lemma det_tri_rec (l : ℝ) (n : ℕ) :
    (tri l (n + 2)).det = (2 + l) * (tri l (n + 1)).det - (tri l n).det := by
  have h1 : (tri l (n + 2)).submatrix Fin.succ (Fin.succAbove 0) = tri l (n + 1) := by
    ext i j; simp [tri]
  have h2 : ((tri l (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det
      = - (tri l n).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · have : (((tri l (n + 2)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).submatrix
          (Fin.succAbove 0) Fin.succ) = tri l n := by
        ext i j; simp [tri, Fin.succAbove, Fin.lt_def]
      rw [this]; simp [tri, Fin.succAbove]
    · intro i _; simp [tri, Fin.succAbove]
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, h1, h2, Finset.sum_eq_zero]
  · simp [tri]; ring
  · intro i _; simp [tri]

lemma det_tri (r q : ℝ) (h : r * q = 1) (n : ℕ) :
    (r + 1) * (tri (r + q - 2) n).det = r ^ (n + 1) + q ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [tri]; linear_combination h
  | more n h1 h2 =>
    rw [det_tri_rec]
    linear_combination (r + q) * h2 - h1 + (r ^ (n + 1) + q ^ n) * h

lemma tri_eq (l : ℝ) (n : ℕ) (hn : 0 < n) :
    chemin ℝ n + single ⟨0, hn⟩ ⟨0, hn⟩ 1 + l • 1 = tri l n := by
  ext i j
  have := chemin_mulVec n (fun k => if k = j.1 then 1 else 0) i
  have e : (fun k : Fin n => if k.1 = j.1 then (1:ℝ) else 0) = Pi.single j 1 := by
    ext k; simp [Pi.single_apply, Fin.ext_iff]
  rw [e, mulVec_single_one] at this
  simp only [Matrix.col, transpose_apply] at this
  simp only [Matrix.add_apply, this, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, tri, of_apply, Fin.ext_iff,
    smul_eq_mul]
  have := i.2; have := j.2
  split_ifs <;> first | omega | norm_num

end Spirale
