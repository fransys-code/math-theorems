import PerkinsInf.Gram

/-! # Réseau électrique entier : `N² < 2^k`

Étapes 3 à 5 de la preuve papier. `A` est la matrice d'incidence sans les colonnes de `s` et `t`,
`b` la colonne de `s`, `x = A v + N b` le vecteur des côtés. -/

open Matrix Finset

namespace Perkins

variable {E W : Type*} [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]

omit [DecidableEq E] in
/-- Intégralité : `N²` divise le déterminant réduit, qui n'est pas nul. -/
theorem sq_dvd_det_gram (A : Matrix E W ℤ) (b x : E → ℤ) (v : W → ℤ) (N : ℤ) (hN : N ≠ 0)
    (hx : x = A *ᵥ v + N • b) (h1 : Aᵀ *ᵥ x = 0) (h2 : b ⬝ᵥ x = N)
    (c : E → ℤ) (hc : c ⬝ᵥ x = 1) (hinj : ∀ z, A *ᵥ z = 0 → z = 0) :
    N ^ 2 ∣ (Aᵀ * A).det ∧ (Aᵀ * A).det ≠ 0 := by
  have hker : ∀ z, (Aᵀ * A) *ᵥ z = 0 → z = 0 := by
    intro z hz
    apply hinj
    apply dotProduct_self_eq_zero.1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hz, zero_dotProduct]
  have hdet : (Aᵀ * A).det ≠ 0 := by
    intro h
    obtain ⟨z, hz, hz'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    exact hz (hker z hz')
  refine ⟨?_, hdet⟩
  -- la matrice bordée `M`, de noyau engendré par `V = (v, N)`
  let M : Matrix (W ⊕ Unit) (W ⊕ Unit) ℤ :=
    fromBlocks (Aᵀ * A) (of fun w _ => (Aᵀ *ᵥ b) w) (of fun _ w => (Aᵀ *ᵥ b) w) (of fun _ _ => b ⬝ᵥ b - 1)
  let V : W ⊕ Unit → ℤ := Sum.elim v fun _ => N
  have hMsymm : Mᵀ = M := by
    simp only [M, fromBlocks_transpose, transpose_mul, transpose_transpose]
    rfl
  have hMz : ∀ (z : W → ℤ) (n : ℤ), M *ᵥ Sum.elim z (fun _ => n) =
      Sum.elim (Aᵀ *ᵥ (A *ᵥ z + n • b)) (fun _ => b ⬝ᵥ (A *ᵥ z + n • b) - n) := by
    intro z n
    rw [fromBlocks_mulVec]
    congr 1
    · ext w
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, mul_comm n]
    · ext u
      have : (Aᵀ *ᵥ b) ⬝ᵥ z = b ⬝ᵥ (A *ᵥ z) := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      simp only [dotProduct_add, dotProduct_smul, ← this]
      simp [Matrix.mulVec, dotProduct]
      ring
  have hMV : M *ᵥ V = 0 := by
    rw [hMz, ← hx, h1, h2]
    ext (w | u) <;> simp
  have hMdet : M.det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨V, fun h => hN ?_, hMV⟩
    simpa [V] using congrFun h (Sum.inr ())
  -- les colonnes de l'adjointe sont dans le noyau
  have hcol : ∀ i j, N * M.adjugate i j = M.adjugate (Sum.inr ()) j * V i := by
    intro i j
    let y : W ⊕ Unit → ℤ := fun i => M.adjugate i j
    have hy : M *ᵥ y = 0 := by
      ext i
      have := congrFun (congrFun (Matrix.mul_adjugate M) i) j
      rw [hMdet] at this
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, y] using this
    let z : W ⊕ Unit → ℤ := N • y - y (Sum.inr ()) • V
    have hz : M *ᵥ z = 0 := by
      simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, hy, hMV, smul_zero, sub_zero]
    have hz0 : z (Sum.inr ()) = 0 := by simp [z, V]; ring
    have hzz : z = Sum.elim (z ∘ Sum.inl) fun _ => 0 := by
      ext (w | u)
      · rfl
      · exact hz0
    have hzl : z ∘ Sum.inl = 0 := by
      apply hker
      rw [hzz, hMz] at hz
      ext w
      simpa [Matrix.mulVec_mulVec] using congrFun hz (Sum.inl w)
    have : z i = 0 := by rw [hzz, hzl]; rcases i with w | u <;> simp
    simp only [z, y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hsymm : ∀ i j, M.adjugate i j = M.adjugate j i := by
    intro i j
    have := congrFun (congrFun (Matrix.adjugate_transpose M) i) j
    rw [hMsymm] at this
    simpa using this.symm
  have hss : M.adjugate (Sum.inr ()) (Sum.inr ()) = (Aᵀ * A).det := by
    rw [Matrix.adjugate_apply]
    have : M.updateRow (Sum.inr ()) (Pi.single (Sum.inr ()) 1) =
        fromBlocks (Aᵀ * A) (of fun w _ => (Aᵀ *ᵥ b) w) 0 (1 : Matrix Unit Unit ℤ) := by
      ext (i | i) (j | j) <;> simp [M, Matrix.updateRow_apply]
    rw [this, Matrix.det_fromBlocks_zero₂₁]
    simp
  have hall : ∀ i j, N ^ 2 * M.adjugate i j = (Aᵀ * A).det * (V i * V j) := by
    intro i j
    have e1 := hcol i j
    have e2 := hcol j (Sum.inr ())
    rw [hss, hsymm] at e2
    linear_combination N * e1 + V i * e2
  -- Bézout
  let u : W ⊕ Unit → ℤ := Sum.elim (Aᵀ *ᵥ c) fun _ => c ⬝ᵥ b
  have hu : u ⬝ᵥ V = 1 := by
    rw [← hc, hx, dotProduct_add, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [u, V, dotProduct, mul_comm]
  refine ⟨∑ i, ∑ j, u i * u j * M.adjugate i j, ?_⟩
  calc (Aᵀ * A).det = (Aᵀ * A).det * ((u ⬝ᵥ V) * (u ⬝ᵥ V)) := by rw [hu]; ring
    _ = ∑ i, ∑ j, u i * u j * ((Aᵀ * A).det * (V i * V j)) := by
      simp only [dotProduct]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← hall]; ring

/-- Théorème du réseau. Les arêtes `e` vont de `bot e` à `top e`, `ht` est le potentiel entier, `s` la source
(potentiel `N`) et `t` le puits (potentiel `0`). Si les différences de potentiel sont conservées aux autres
sommets, de somme `N` en `s` et de pgcd `1`, alors `N² < 2^(nombre d'arêtes)`. -/
theorem network_bound {V : Type*} [Fintype V] [DecidableEq V] (top bot : E → V) (s t : V) (ht : V → ℕ)
    (N : ℕ) (hN : 0 < N) (hs : ht s = N) (h0 : ht t = 0)
    (hlt : ∀ e, ht (bot e) < ht (top e))
    (hbs : ∀ e, bot e ≠ s)
    (hdown : ∀ w, w ≠ t → ∃ e, top e = w)
    (hcons : ∀ w, w ≠ s → w ≠ t → (∑ e, if top e = w then ((ht (top e) : ℤ) - ht (bot e)) else 0) =
      ∑ e, if bot e = w then ((ht (top e) : ℤ) - ht (bot e)) else 0)
    (hsum : (∑ e, if top e = s then ((ht (top e) : ℤ) - ht (bot e)) else 0) = N)
    (c : E → ℤ) (hc : ∑ e, c e * ((ht (top e) : ℤ) - ht (bot e)) = 1) :
    N ^ 2 < 2 ^ Fintype.card E := by
  have hst : s ≠ t := by rintro rfl; omega
  let W := {w : V // w ≠ s ∧ w ≠ t}
  let A : Matrix E W ℤ := of fun e w =>
    (if top e = w.1 then 1 else 0) - (if bot e = w.1 then 1 else 0)
  let b : E → ℤ := fun e => if top e = s then 1 else 0
  let x : E → ℤ := fun e => (ht (top e) : ℤ) - ht (bot e)
  let v : W → ℤ := fun w => ht w.1
  -- somme sur `W` d'une fonction de support un point
  have hpick : ∀ (z : V → ℤ), z t = 0 → ∀ a : V,
      ∑ w : W, (if a = w.1 then (1 : ℤ) else 0) * z w.1 = z a - if a = s then z s else 0 := by
    intro z hz a
    have e1 : ∑ w : W, (if a = w.1 then (1 : ℤ) else 0) * z w.1 =
        ∑ w ∈ univ.filter (fun w : V => w ≠ s ∧ w ≠ t), (if a = w then (1 : ℤ) else 0) * z w :=
      (Finset.sum_subtype _ (by simp) (fun w => (if a = w then (1 : ℤ) else 0) * z w)).symm
    rw [e1]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    by_cases has : a = s
    · simp [has]
    · by_cases hat : a = t
      · simp [hat, hz, hst.symm]
      · simp [has, hat]
  have hAz : ∀ (z : V → ℤ), z t = 0 → ∀ e, (A *ᵥ fun w : W => z w.1) e =
      z (top e) - z (bot e) - if top e = s then z s else 0 := by
    intro z hz e
    have : (A *ᵥ fun w : W => z w.1) e = ∑ w : W, (if top e = w.1 then (1 : ℤ) else 0) * z w.1 -
        ∑ w : W, (if bot e = w.1 then (1 : ℤ) else 0) * z w.1 := by
      rw [← Finset.sum_sub_distrib]
      simp only [A, Matrix.mulVec, dotProduct, of_apply, sub_mul]
    rw [this, hpick z hz, hpick z hz, ite_eq_right (hbs e)]
    ring
  obtain ⟨hdvd, hne⟩ := sq_dvd_det_gram A b x v N (by exact_mod_cast hN.ne')
    (by
      ext e
      have := hAz (fun w => (ht w : ℤ)) (by simp [h0]) e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, v, b, this, hs]
      split_ifs <;> ring)
    (by
      ext w
      have := hcons w.1 w.2.1 w.2.2
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
      rw [Pi.zero_apply, ← this]
      simp only [A, Matrix.mulVec, dotProduct, transpose_apply, of_apply, x]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring)
    (by rw [← hsum]; simp [dotProduct, b, x])
    c (by simpa [dotProduct, x] using hc)
    (by
      intro z hz
      let z' : V → ℤ := fun w => if h : w ≠ s ∧ w ≠ t then z ⟨w, h⟩ else 0
      have hz' : (fun w : W => z' w.1) = z := by ext w; simp [z', w.2]
      have hzt : z' t = 0 := by simp [z']
      have hzs : z' s = 0 := by simp [z']
      have hedge : ∀ e, z' (top e) = z' (bot e) := by
        intro e
        have := hAz z' hzt e
        rw [hz', hz, hzs] at this
        simp at this
        linarith
      have hzero : ∀ n, ∀ w, ht w = n → z' w = 0 := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro w hw
          by_cases hwt : w = t
          · rw [hwt, hzt]
          · obtain ⟨e, rfl⟩ := hdown w hwt
            rw [hedge]
            exact ih _ (hw ▸ hlt e) _ rfl
      rw [← hz']
      ext w
      exact hzero _ _ rfl)
  obtain ⟨hnn, hle⟩ := det_gram_incidence (Subtype.val : W → V) Subtype.val_injective top bot A
    (fun _ _ => rfl)
  obtain ⟨e₀, _⟩ := hdown s hst
  have hcard : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨e₀⟩
  have h3 : ((N : ℤ)) ^ 2 ≤ (Aᵀ * A).det := Int.le_of_dvd (lt_of_le_of_ne hnn hne.symm) hdvd
  have h4 := Nat.choose_lt_two_pow (Fintype.card E) (Fintype.card W) hcard
  have h5 : ((N ^ 2 : ℕ) : ℤ) ≤ ((Fintype.card E).choose (Fintype.card W) : ℕ) := by
    push_cast; exact h3.trans hle
  exact lt_of_le_of_lt (by exact_mod_cast h5) h4

end Perkins
