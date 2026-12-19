import Mathlib

/-! # Majoration du déterminant de Gram d'une matrice d'incidence

Pour `A` de lignes `δ_p − δ_q` (arêtes) et de colonnes indexées par `W` (sommets gardés), on prouve
`0 ≤ det (Aᵀ A) ≤ C(|E|, |W|)` : c'est Cauchy-Binet, sous la seule forme utile ici. -/

open Matrix Finset

namespace Perkins

/-- Une matrice carrée de lignes `δ_p − δ_q` a un déterminant égal à `0`, `1` ou `-1`.
Les colonnes sont étiquetées par `φ`, injective ; `p i` ou `q i` peut être hors de l'image de `φ`. -/
theorem det_incidence {V : Type*} [DecidableEq V] : ∀ (n : ℕ) (φ : Fin n → V) (_ : Function.Injective φ)
    (p q : Fin n → V), (Matrix.of fun i j : Fin n =>
      ((if p i = φ j then 1 else 0) - (if q i = φ j then 1 else 0) : ℤ)).det ^ 2 ≤ 1 := by
  intro n
  induction n with
  | zero => intro φ _ p q; simp
  | succ n ih =>
    intro φ hφ p q
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j =>
      ((if p i = φ j then 1 else 0) - (if q i = φ j then 1 else 0) : ℤ) with hM
    by_cases hall : ∀ i, (∃ j, p i = φ j) ∧ (∃ j, q i = φ j)
    · have h0 : M.det = 0 := by
        apply Matrix.exists_mulVec_eq_zero_iff.1
        refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, ?_⟩
        ext i
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hall i
        simp [hM, Matrix.mulVec, dotProduct, ha, hb, hφ.eq_iff, Finset.sum_sub_distrib]
      rw [h0]; norm_num
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      -- la ligne `i` a au plus un coefficient non nul, égal à `±1`
      have key : ∃ j₀, (∀ j, j ≠ j₀ → M i j = 0) ∧ M i j₀ ^ 2 ≤ 1 := by
        by_cases hp : ∃ j, p i = φ j
        · obtain ⟨a, ha⟩ := hp
          have hq := hi ⟨a, ha⟩
          refine ⟨a, fun j hj => ?_, ?_⟩
          · simp [hM, ha, hq j, hφ.eq_iff, Ne.symm hj]
          · simp [hM, ha, hq a]
        · push Not at hp
          by_cases hq : ∃ j, q i = φ j
          · obtain ⟨a, ha⟩ := hq
            refine ⟨a, fun j hj => ?_, ?_⟩
            · simp [hM, ha, hp j, hφ.eq_iff, Ne.symm hj]
            · simp [hM, ha, hp a]
          · push Not at hq
            exact ⟨0, fun j _ => by simp [hM, hp j, hq j], by simp [hM, hp 0, hq 0]⟩
      obtain ⟨j₀, hz, hj₀⟩ := key
      rw [Matrix.det_succ_row M i, Finset.sum_eq_single j₀ (fun j _ hj => by rw [hz j hj]; ring)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hsub := ih (φ ∘ j₀.succAbove) (hφ.comp Fin.succAbove_right_injective)
        (p ∘ i.succAbove) (q ∘ i.succAbove)
      have hs : ((-1 : ℤ) ^ ((i : ℕ) + (j₀ : ℕ))) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [mul_pow, mul_pow, hs, one_mul]
      exact (mul_le_mul hj₀ hsub (sq_nonneg _) zero_le_one).trans (one_mul _).le

variable {E W : Type*} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]

omit [DecidableEq E] in
/-- Développement multilinéaire de `det (Aᵀ A)`. -/
theorem det_gram_expand (A : Matrix E W ℤ) :
    (Aᵀ * A).det = ∑ f : W → E, (∏ w, A (f w) w) * (A.submatrix f id).det := by
  have h : (Aᵀ * A) = fun w => ∑ e, A e w • A e := by
    ext w w'
    simp [Matrix.mul_apply, Finset.sum_apply]
  have h2 := (Matrix.detRowAlternating (n := W) (R := ℤ)).toMultilinearMap.map_sum
    (fun w e => A e w • A e)
  rw [h]
  refine h2.trans (Finset.sum_congr rfl fun f _ => ?_)
  exact (Matrix.detRowAlternating (n := W) (R := ℤ)).toMultilinearMap.map_smul_univ
    (fun w => A (f w) w) (fun w => A (f w))

/-- Forme utile de Cauchy-Binet : si tous les mineurs maximaux valent `0` ou `±1`, alors
`0 ≤ det (Aᵀ A) ≤ C(|E|, |W|)`. -/
theorem det_gram_le (A : Matrix E W ℤ) (hA : ∀ g : W → E, (A.submatrix g id).det ^ 2 ≤ 1) :
    0 ≤ (Aᵀ * A).det ∧ (Aᵀ * A).det ≤ (Fintype.card E).choose (Fintype.card W) := by
  set t : (W → E) → ℤ := fun f => (∏ w, A (f w) w) * (A.submatrix f id).det with ht
  have h1 : (Aᵀ * A).det = ∑ S ∈ powersetCard (Fintype.card W) (univ : Finset E),
      ∑ f ∈ univ.filter (fun f : W → E => Function.Injective f) with univ.image f = S, t f := by
    rw [det_gram_expand, Finset.sum_fiberwise_of_maps_to]
    · symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro f _ hf
      have hf : ¬ Function.Injective f := by simpa using hf
      simp only [Function.Injective, not_forall] at hf
      obtain ⟨a, b, hab, hne⟩ := hf
      have : (A.submatrix f id).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])
      simp [ht, this]
    · intro f hf
      have hf : Function.Injective f := by simpa using hf
      simp [Finset.mem_powersetCard, Finset.card_image_of_injective _ hf]
  have h2 : ∀ S ∈ powersetCard (Fintype.card W) (univ : Finset E), ∃ g : W → E,
      ∑ f ∈ univ.filter (fun f : W → E => Function.Injective f) with univ.image f = S, t f
        = (A.submatrix g id).det ^ 2 := by
    intro S hS
    have hc : Fintype.card W = Fintype.card S := by
      simpa using (Finset.mem_powersetCard.1 hS).2.symm
    let g : W ≃ S := Fintype.equivOfCardEq hc
    refine ⟨fun w => g w, ?_⟩
    have h3 : ∑ f ∈ univ.filter (fun f : W → E => Function.Injective f) with univ.image f = S, t f
        = ∑ σ : Equiv.Perm W, t (fun w => g (σ w)) := by
      symm
      refine Finset.sum_bij (fun σ _ => fun w => (g (σ w) : E)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro σ _
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun a b hab => σ.injective (g.injective (Subtype.ext hab)), ?_⟩
        ext e
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨w, rfl⟩; exact (g (σ w)).2
        · intro he; exact ⟨σ.symm (g.symm ⟨e, he⟩), by simp⟩
      · intro σ _ τ _ h
        ext w
        exact g.injective (Subtype.ext (congrFun h w))
      · intro f hf
        simp only [mem_filter, mem_univ, true_and] at hf
        obtain ⟨hinj, him⟩ := hf
        have hm : ∀ w, f w ∈ S := fun w => him ▸ mem_image_of_mem f (mem_univ w)
        have hbij : Function.Bijective (fun w => g.symm ⟨f w, hm w⟩) := by
          apply Finite.injective_iff_bijective.1
          intro a b hab
          exact hinj (congrArg Subtype.val (g.symm.injective hab))
        exact ⟨Equiv.ofBijective _ hbij, mem_univ _, by ext w; simp⟩
    rw [h3, sq]
    nth_rewrite 1 [Matrix.det_apply']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h4 : (A.submatrix (fun w => (g (σ w) : E)) id).det
        = (Equiv.Perm.sign σ : ℤ) * (A.submatrix (fun w => (g w : E)) id).det := by
      have := Matrix.det_permute σ (A.submatrix (fun w => (g w : E)) id)
      simpa [Function.comp_def] using this
    simp only [ht, h4, Matrix.submatrix_apply, id, Int.cast_id]
    ring
  rw [h1]
  constructor
  · refine Finset.sum_nonneg fun S hS => ?_
    obtain ⟨g, hg⟩ := h2 S hS
    rw [hg]; positivity
  · calc _ ≤ ∑ S ∈ powersetCard (Fintype.card W) (univ : Finset E), (1 : ℤ) := by
          refine Finset.sum_le_sum fun S hS => ?_
          obtain ⟨g, hg⟩ := h2 S hS
          rw [hg]; exact hA g
      _ = _ := by simp [Finset.card_powersetCard]

/-- La majoration pour une matrice d'incidence. -/
theorem det_gram_incidence {V : Type*} [DecidableEq V] (φ : W → V) (hφ : Function.Injective φ)
    (p q : E → V) (A : Matrix E W ℤ)
    (hA : ∀ e w, A e w = (if p e = φ w then 1 else 0) - (if q e = φ w then 1 else 0)) :
    0 ≤ (Aᵀ * A).det ∧ (Aᵀ * A).det ≤ (Fintype.card E).choose (Fintype.card W) := by
  apply det_gram_le
  intro g
  let e := Fintype.equivFin W
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  convert det_incidence (Fintype.card W) (φ ∘ e.symm) (hφ.comp e.symm.injective)
    (p ∘ g ∘ e.symm) (q ∘ g ∘ e.symm) using 3
  ext i j
  simp [hA]

end Perkins
