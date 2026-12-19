import PerkinsSpirale.Choix
import PerkinsSpirale.Rectangle
import PerkinsSpirale.Grille

/-! Recollement des blocs : les trois laplaciens sont égaux ; minoration de `A' + B'`. -/

open Finset Matrix

namespace Final

theorem ext_offdiag {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {M N : Matrix ι ι R}
    (h : ∀ i k, i ≠ k → M i k = N i k) (hM : ∀ k, ∑ i, M i k = 0) (hN : ∀ k, ∑ i, N i k = 0) :
    M = N := by
  ext i k
  by_cases hik : i = k
  · subst hik
    have h1 := hM i
    have h2 := hN i
    rw [← Finset.add_sum_erase _ _ (mem_univ i)] at h1 h2
    have h3 : ∑ x ∈ univ.erase i, M x i = ∑ x ∈ univ.erase i, N x i :=
      sum_congr rfl fun x hx => h x i (mem_erase.1 hx).1
    rw [h3] at h1
    exact add_right_cancel (h1.trans h2.symm)
  · exact h i k hik

theorem colA (n V : ℕ) (hn : 0 < n) (k : Fin V) : ∑ i, BlocA.lapS n V hn i k = 0 := by
  have h := (BlocA.isLap_lapS n V hn).row k
  rw [← h]
  exact sum_congr rfl fun i _ => ((BlocA.isLap_lapS n V hn).symm.apply i k).symm

theorem lapB_eq (n m : ℕ) (hn : 2 ≤ n) (hn0 : 0 < n) : Perkins.lapS n m = BlocA.lapS n (m + 1) hn0 := by
  refine ext_offdiag (fun i k hik => ?_) (fun k => ?_) (colA n _ hn0)
  · have h0 : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    have hi := i.2
    have hk := k.2
    rw [BlocA.lapS_ne hn0 hik]
    have e : (BlocA.spirale n (m + 1) hn0).Adj i k ↔
        ((i:ℕ) + 1 = k ∨ (k:ℕ) + 1 = i ∨ (i:ℕ) + n = k ∨ (k:ℕ) + n = i) := Iff.rfl
    simp only [Perkins.lapS, Matrix.of_apply, e]
    split_ifs <;> omega
  · have := Perkins.sum_col n m (Pi.single k 1)
    simpa using this

theorem arete_apply {V : Type*} [DecidableEq V] (a b i k : V) :
    (Spirale.arete a b : Matrix V V ℝ) i k =
      ((if i = a then 1 else 0) - (if i = b then 1 else 0)) *
      ((if k = a then 1 else 0) - (if k = b then 1 else 0)) := by
  simp [Spirale.arete, vecMulVec_apply, Pi.single_apply]

theorem pas_offdiag (V s : ℕ) (i k : Fin V) (hik : i ≠ k) (hs : 0 < s) :
    ∑ j : Fin V, (if h : j.1 + s < V then (Spirale.arete j ⟨j.1 + s, h⟩ : Matrix (Fin V) (Fin V) ℝ)
      else 0) i k = if (i:ℕ) + s = k ∨ (k:ℕ) + s = i then -1 else 0 := by
  have h0 : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
  have hi := i.2
  have hk := k.2
  have hterm : ∀ j : Fin V, (if h : j.1 + s < V then
      (Spirale.arete j ⟨j.1 + s, h⟩ : Matrix (Fin V) (Fin V) ℝ) else 0) i k
      = (if j = i then (if (i:ℕ) + s = k then -1 else 0) else 0)
        + (if j = k then (if (k:ℕ) + s = i then -1 else 0) else 0) := by
    intro j
    have hj := j.2
    by_cases h : j.1 + s < V
    · rw [dite_eq_left h, arete_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · rw [dite_eq_right h]
      simp only [Fin.ext_iff, Matrix.zero_apply]
      split_ifs <;> first | omega | norm_num
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  split_ifs <;> first | omega | norm_num

theorem lapC_eq (n : ℕ) (hn : 2 ≤ n) (hn0 : 0 < n) :
    (BlocA.lapS n (n * n) hn0).map (Int.castRingHom ℝ) = Spirale.spirale ℝ n := by
  refine ext_offdiag (fun i k hik => ?_) (fun k => ?_) (fun k => ?_)
  · have h0 : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    have e : (BlocA.spirale n (n * n) hn0).Adj i k ↔
        ((i:ℕ) + 1 = k ∨ (k:ℕ) + 1 = i ∨ (i:ℕ) + n = k ∨ (k:ℕ) + n = i) := Iff.rfl
    rw [map_apply, BlocA.lapS_ne hn0 hik, Spirale.spirale, Matrix.sum_apply]
    simp only [Matrix.add_apply, sum_add_distrib]
    rw [pas_offdiag _ 1 i k hik one_pos, pas_offdiag _ n i k hik hn0]
    simp only [e]
    split_ifs <;> first | omega | norm_num
  · have := congrArg (Int.castRingHom ℝ) (colA n (n * n) hn0 k)
    rw [map_sum, map_zero] at this
    simpa using this
  · have hc : ∀ a b : Fin (n * n), ∑ i, (Spirale.arete a b : Matrix _ _ ℝ) i k = 0 := by
      intro a b
      simp [arete_apply, ← sum_mul, sum_sub_distrib]
    simp only [Spirale.spirale, Matrix.sum_apply, Matrix.add_apply]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_add_distrib]
    split_ifs <;> simp [hc]

/-- Minoration de `A' + B'`. -/
theorem croissance (n V : ℕ) (hn : 2 ≤ n) (hn0 : 0 < n) (hV : V = n * n) (s : Fin V) (hs : (s:ℕ) = 0)
    (J : Finset (Fin V)) (hJ : J = univ.filter fun i : Fin V => 0 < (i:ℕ) ∧ (i:ℕ) < n)
    (u : Fin V → ℕ) (hu : ∀ j ∈ J, 1 ≤ u j) :
    Real.exp (4 * Spirale.catalanG / Real.pi * n ^ 2 - (2 * Real.arsinh 1 + Real.log 2) * n)
      ≤ ((BlocA.cg (BlocA.lapS n V hn0) u J {s} + BlocA.cg (BlocA.lapS n V hn0) u J ∅ : ℤ) : ℝ) := by
  subst hV
  have hnn : n ≤ n * n := Nat.le_mul_self n
  set L := BlocA.lapS n (n * n) hn0 with hL
  have hsJ : s ∉ J := by simp [hJ, hs]
  let a : Fin (n * n) → ℤ := fun i => if i ∈ J then (u i : ℤ) + 1 else if i = s then 1 else 0
  let b : Fin (n * n) → ℤ := fun i => if i ∈ J then (u i : ℤ) else 1
  have hsum : BlocA.cg L u J {s} + BlocA.cg L u J ∅ = (BlocA.net L a b).det := by
    have h := BlocA.net_affine L a b s 1 1
    rw [one_mul, one_mul] at h
    have e1 : Function.update a s 1 = a := by simp [a, hsJ]
    have e2 : Function.update b s 1 = b := by simp [b, hsJ]
    rw [e1, e2] at h
    rw [h]
    unfold BlocA.cg
    congr 3 <;> funext i <;> by_cases hi : i = s <;> simp [a, b, hi, hsJ]
  let x : Fin n → ℝ := fun j => if (j:ℕ) = 0 then 1 else
    ((u ⟨j, j.2.trans_le hnn⟩ : ℝ) + 1) / u ⟨j, j.2.trans_le hnn⟩
  have hupos : ∀ j ∈ J, (0:ℝ) < u j := fun j hj => by exact_mod_cast hu j hj
  have hmem : ∀ i : Fin (n * n), i ∈ J ↔ 0 < (i:ℕ) ∧ (i:ℕ) < n := fun i => by simp [hJ]
  have hx : ∀ j, 1 ≤ x j := by
    intro j
    simp only [x]
    split_ifs with h
    · exact le_rfl
    · have := hupos ⟨j, j.2.trans_le hnn⟩ ((hmem _).2 ⟨Nat.pos_of_ne_zero h, j.2⟩)
      rw [one_le_div this]; linarith
  have hb : ∀ i, (1:ℤ) ≤ b i := by
    intro i
    simp only [b]
    split_ifs with h
    · exact_mod_cast hu i h
    · exact le_rfl
  have hdet : (((BlocA.net L a b).det : ℤ) : ℝ)
      = (∏ i, (b i : ℝ)) * (Spirale.spirale ℝ n + Spirale.terre n x).det := by
    rw [← det_diagonal, ← det_mul, ← Int.coe_castRingHom, RingHom.map_det, ← lapC_eq n hn hn0]
    congr 1
    ext i k
    have key : (a i : ℝ) = b i * (if h : (i:ℕ) < n then x ⟨i, h⟩ else 0) := by
      by_cases h : (i:ℕ) < n
      · rw [dite_eq_left h]
        by_cases h0 : (i:ℕ) = 0
        · have : i = s := Fin.ext (h0.trans hs.symm)
          subst this
          simp [a, b, hsJ, x, h0]
        · have hi : i ∈ J := (hmem i).2 ⟨Nat.pos_of_ne_zero h0, h⟩
          have := (hupos i hi).ne'
          simp only [a, b, hi, x, h0, ite_true, ite_false]
          push_cast
          field_simp
      · rw [dite_eq_right h]
        have hi : i ∉ J := fun hi => h ((hmem i).1 hi).2
        have his : i ≠ s := by rintro rfl; omega
        simp [a, hi, his]
    rw [diagonal_mul, Matrix.add_apply, Spirale.terre, diagonal_apply, mul_add, mul_ite, mul_zero]
    have key' : (Int.castRingHom ℝ) (b i) * (if h : (i:ℕ) < n then x ⟨i, h⟩ else 0) = a i := key.symm
    rw [key']
    simp [BlocA.net, hL]
  rw [hsum, hdet]
  have h1 := Spirale.det_spirale_ge n hn0 x hx
  have h2 : (1:ℝ) ≤ ∏ i, (b i : ℝ) := by
    calc (1:ℝ) = ∏ _i : Fin (n * n), (1:ℝ) := by simp
      _ ≤ ∏ i, (b i : ℝ) := by
        gcongr with i _
        exact_mod_cast hb i
  have h3 := (Real.exp_pos _).trans_le h1
  nlinarith

end Final
