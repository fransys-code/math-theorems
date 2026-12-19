import PerkinsSpirale.PavageSpirale
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Finset Matrix

namespace Perkins

/-! ## 7. Interface avec le bloc algébrique -/

/-- Laplacien de la spirale : sommets `0..m`, arêtes `i ~ i+1` (`i < m`) et `i ~ i+n` (`i + n ≤ m`). -/
def lapS (n m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i k =>
  (if (i : ℕ) < m then (if (k : ℕ) = i then 1 else 0) - (if (k : ℕ) = i + 1 then 1 else 0) else 0)
  + (if (i : ℕ) + n ≤ m then (if (k : ℕ) = i then 1 else 0) - (if (k : ℕ) = i + n then 1 else 0) else 0)
  + (if 1 ≤ (i : ℕ) then (if (k : ℕ) = i then 1 else 0) - (if (k : ℕ) + 1 = i then 1 else 0) else 0)
  + (if n ≤ (i : ℕ) then (if (k : ℕ) = i then 1 else 0) - (if (k : ℕ) + n = i then 1 else 0) else 0)

theorem lapS_symm (n m : ℕ) : (lapS n m).IsSymm := by
  ext i k
  have := i.2
  have := k.2
  have key : ∀ s x y : ℕ, x ≤ m → y ≤ m →
      ((if x + s ≤ m then (if y = x then (1 : ℤ) else 0) - (if y = x + s then 1 else 0) else 0)
        + (if s ≤ x then (if y = x then 1 else 0) - (if y + s = x then 1 else 0) else 0))
      = ((if y + s ≤ m then (if x = y then (1 : ℤ) else 0) - (if x = y + s then 1 else 0) else 0)
        + (if s ≤ y then (if x = y then 1 else 0) - (if x + s = y then 1 else 0) else 0)) := by
    intro s x y hx hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simp only [hxy, hxy.symm, ite_false]
      split_ifs <;> omega
  have k1 := key 1 i k (by omega) (by omega)
  have kn := key n i k (by omega) (by omega)
  simp only [lapS, Matrix.transpose_apply, Matrix.of_apply, Nat.lt_iff_add_one_le]
  linarith

/-- Ligne `i` multipliée par `b i`, plus `a i` sur la diagonale. -/
def net {ι R : Type*} [DecidableEq ι] [CommRing R] (L : Matrix ι ι R) (a b : ι → R) : Matrix ι ι R :=
  Matrix.of fun i k => b i * L i k + if i = k then a i else 0

theorem net_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (L : Matrix ι ι R)
    (a b v : ι → R) (i : ι) : (net L a b *ᵥ v) i = b i * (L *ᵥ v) i + a i * v i := by
  simp [net, mulVec, dotProduct, add_mul, sum_add_distrib, mul_sum, mul_assoc]

/-- Extension par `0` d'un vecteur indexé par `Fin (m+1)`. -/
def ext0 {m : ℕ} (v : Fin (m + 1) → ℤ) (i : ℕ) : ℤ := if h : i < m + 1 then v ⟨i, h⟩ else 0

theorem sum_ite_ext0 {m : ℕ} (v : Fin (m + 1) → ℤ) (j : ℕ) :
    ∑ k : Fin (m + 1), (if (k : ℕ) = j then (1 : ℤ) else 0) * v k = ext0 v j := by
  unfold ext0
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j, h⟩ : Fin (m + 1))]
    · simp
    · intro k _ hk
      rw [ite_eq_right (fun e => hk (Fin.ext e)), zero_mul]
    · simp
  · refine sum_eq_zero fun k _ => ?_
    rw [ite_eq_right (by have := k.2; omega), zero_mul]

theorem lapS_mulVec (n m : ℕ) (v : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    (lapS n m *ᵥ v) i =
      (if (i : ℕ) < m then ext0 v i - ext0 v (i + 1) else 0)
      + (if (i : ℕ) + n ≤ m then ext0 v i - ext0 v (i + n) else 0)
      + (if 1 ≤ (i : ℕ) then ext0 v i - ext0 v (i - 1) else 0)
      + (if n ≤ (i : ℕ) then ext0 v i - ext0 v (i - n) else 0) := by
  have key : ∀ (P : Prop) [Decidable P] (a b : ℕ),
      ∑ k : Fin (m + 1), (if P then (if (k : ℕ) = a then (1 : ℤ) else 0) - (if (k : ℕ) = b then 1 else 0) else 0) * v k
        = if P then ext0 v a - ext0 v b else 0 := by
    intro P _ a b
    split_ifs
    · simp only [sub_mul, sum_sub_distrib, sum_ite_ext0]
    · simp
  rw [← key, ← key, ← key, ← key, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  simp only [mulVec, dotProduct, lapS, Matrix.of_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [← add_mul, ← add_mul, ← add_mul]
  congr 1
  have e1 : 1 ≤ (i : ℕ) → (((k : ℕ) + 1 = i) ↔ ((k : ℕ) = i - 1)) := fun h => by omega
  have e2 : n ≤ (i : ℕ) → (((k : ℕ) + n = i) ↔ ((k : ℕ) = i - n)) := fun h => by omega
  congr 1
  · congr 1
    split_ifs <;> omega
  · split_ifs <;> omega

/-- Diagonale : `u j` pour `1 ≤ j < n`, `x` en `0`, et `0` ailleurs. -/
def dia (n m : ℕ) (u : ℕ → ℕ) (x : ℤ) (i : Fin (m + 1)) : ℤ :=
  if (i : ℕ) = 0 then x else if (i : ℕ) < n then u i else 0

/-- Facteurs de ligne : `q j` pour `1 ≤ j < n`, `y` en `0`, et `1` ailleurs. -/
def fac (n m : ℕ) (q : ℕ → ℕ) (y : ℤ) (i : Fin (m + 1)) : ℤ :=
  if (i : ℕ) = 0 then y else if (i : ℕ) < n then q i else 1

/-- `A'` : déterminant de `L + diag x` sans le sommet `0`, multiplié par `∏ q j`. -/
def detA (n m : ℕ) (u q : ℕ → ℕ) : ℤ := (net (lapS n m) (dia n m u 1) (fac n m q 0)).det
/-- `B'` : déterminant de `L + diag x` avec `x₀ = 0`, multiplié par `∏ q j`. -/
def detB (n m : ℕ) (u q : ℕ → ℕ) : ℤ := (net (lapS n m) (dia n m u 0) (fac n m q 1)).det

theorem sum_col (n m : ℕ) (v : Fin (m + 1) → ℤ) : ∑ i, (lapS n m *ᵥ v) i = 0 := by
  have h1 : (fun _ => (1 : ℤ)) ᵥ* lapS n m = 0 := by
    rw [← mulVec_transpose, lapS_symm]
    ext i
    rw [lapS_mulVec]
    have := i.2
    have e : ∀ j, j < m + 1 → ext0 (fun _ : Fin (m + 1) => (1 : ℤ)) j = 1 := fun j h => by simp [ext0, h]
    have z : ∀ (P : Prop) [Decidable P] (a b : ℕ), (P → a < m + 1 ∧ b < m + 1) →
        (if P then ext0 (fun _ : Fin (m + 1) => (1 : ℤ)) a - ext0 (fun _ : Fin (m + 1) => (1 : ℤ)) b else 0) = 0 := by
      intro P _ a b h
      split_ifs with hP
      · rw [e a (h hP).1, e b (h hP).2, sub_self]
      · rfl
    rw [z _ _ _ (by omega), z _ _ _ (by omega), z _ _ _ (by omega), z _ _ _ (by omega)]
    rfl
  have h2 : (fun _ => (1 : ℤ)) ⬝ᵥ (lapS n m *ᵥ v) = 0 := by rw [dotProduct_mulVec, h1, zero_dotProduct]
  simpa [dotProduct] using h2

/-- **Du réseau au rectangle pavé.** -/
theorem spirale_rectangle (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) (u q : ℕ → ℕ) (T : ℕ → List Square)
    (hu : ∀ j, 1 ≤ j → j < n → 0 < u j) (hq : ∀ j, 1 ≤ j → j < n → 0 < q j)
    (hT : ∀ j, 1 ≤ j → j < n → IsTiling (u j) (q j) (T j))
    (A B : ℕ) (hA0 : 0 < A) (hB0 : 0 < B) (hA : detA n m u q = A) (hB : detB n m u q = B) :
    ∃ c L, 0 < c ∧ IsTiling (c * (B / Nat.gcd A B)) (c * (A / Nat.gcd A B)) L ∧ sideGcd L = 1 ∧
      L.length ≤ m + (m + 1 - n) + ∑ j ∈ range (n - 1), (T (j + 1)).length := by
  set M := net (lapS n m) (dia n m u 0) (fac n m q 1) with hM
  let z : Fin (m + 1) → ℤ := fun i => M.adjugate i 0
  have hz : ∀ i, (M *ᵥ z) i = if i = 0 then (B : ℤ) else 0 := fun i => by
    have h := congrFun (congrFun (mul_adjugate M) i) 0
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    rw [← hB]; exact h
  have hz0 : z 0 = A := by
    rw [← hA]
    change M.adjugate 0 0 = _
    rw [adjugate_apply, detA]
    congr 1
    ext i k
    by_cases hi : i = 0
    · subst hi
      rw [updateRow_self]
      simp [net, dia, fac, Pi.single_apply, eq_comm]
    · have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      rw [updateRow_ne hi, hM]
      simp [net, dia, fac, hi]
  let Q : ℕ := ∏ j ∈ range (n - 1), q (j + 1)
  have hQ0 : 0 < Q := prod_pos fun j hj => hq _ (by omega) (by simp only [mem_range] at hj; omega)
  have hQd : ∀ j, 1 ≤ j → j < n → q j * (Q / q j) = Q := fun j h1 h2 => by
    refine Nat.mul_div_cancel' ?_
    have := dvd_prod_of_mem (fun j => q (j + 1)) (mem_range.2 (show j - 1 < n - 1 by omega))
    simpa only [Nat.sub_add_cancel h1] using this
  let v : ℕ → ℤ := fun i => Q * ext0 z i
  let e : ℕ → ℤ := fun j => ((Q / q j : ℕ) : ℤ) * ext0 z j
  let c : ℕ → ℤ := fun j => u j * e j
  have hv : ∀ j, 1 ≤ j → j < n → v j = q j * e j := fun j h1 h2 => by
    change (Q : ℤ) * _ = q j * (((Q / q j : ℕ) : ℤ) * _)
    rw [← mul_assoc, ← Nat.cast_mul, hQd j h1 h2]
  -- la ligne `i` du système
  have hrow : ∀ i : Fin (m + 1), (i : ℕ) ≠ 0 →
      (Q : ℤ) * (lapS n m *ᵥ z) i = if (i : ℕ) < n then - c i else 0 := fun i hi => by
    have h := hz i
    rw [ite_eq_right (fun h => hi (by rw [h]; rfl)), hM, net_mulVec] at h
    simp only [dia, fac, hi, ite_false] at h
    split_ifs at h ⊢ with hin
    · have hq0 : (q i : ℤ) ≠ 0 := by exact_mod_cast (hq i (by omega) hin).ne'
      apply mul_left_cancel₀ hq0
      have h5 : z i = ext0 z i := by rw [ext0, dite_eq_left i.2]
      have h6 := hv i (by omega) hin
      change (Q : ℤ) * ext0 z i = _ at h6
      rw [h5] at h
      change _ = (q i : ℤ) * -(u i * e i)
      linear_combination (Q : ℤ) * h - (u i : ℤ) * h6
    · rw [one_mul, zero_mul, add_zero] at h
      rw [h, mul_zero]
  have hrow0 : (lapS n m *ᵥ z) 0 = B := by
    have h := hz 0
    rw [hM, net_mulVec] at h
    simpa [dia, fac] using h
  have hK : ∀ i, 1 ≤ i → i ≤ m → Kirchhoff n m v c i := fun i h1 h2 => by
    have h := hrow ⟨i, by omega⟩ (by simp only; omega)
    rw [lapS_mulVec] at h
    simp only [ite_eq_left h1] at h
    simp only [Kirchhoff, v]
    split_ifs at h ⊢ <;> first | omega | linear_combination h
  have hW : ∑ j ∈ range (n - 1), c (j + 1) = ((Q * B : ℕ) : ℤ) := by
    have h := sum_col n m z
    rw [Fin.sum_univ_succ, hrow0] at h
    have h2 : ∑ i : Fin m, (Q : ℤ) * (lapS n m *ᵥ z) i.succ = - ∑ j ∈ range (n - 1), c (j + 1) := by
      rw [sum_congr rfl fun i _ => hrow i.succ (by simp)]
      simp only [Fin.val_succ]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 < n then - c (i + 1) else 0) m,
        ← sum_neg_distrib]
      symm
      refine (sum_congr rfl fun j hj => ?_).trans
        (sum_subset (s₁ := range (n - 1)) (fun j hj => ?_) fun j _ hj => ?_)
      · rw [ite_eq_left (by simp only [mem_range] at hj; omega)]
      · simp only [mem_range] at *; omega
      · rw [ite_eq_right (by simp only [mem_range] at hj; omega)]
    rw [← mul_sum] at h2
    push_cast
    linear_combination h2 - (Q : ℤ) * h
  have hH : v 0 = ((Q * A : ℕ) : ℤ) := by
    have : ext0 z 0 = A := by rw [← hz0]; simp [ext0]
    simp only [v, this]; push_cast; ring
  obtain ⟨L, hL, hlen⟩ := spirale_tiling n m hn hm v c e u q T hu hq hT hv (fun _ _ _ => rfl) hK
    (Q * B) (Q * A) (Nat.mul_pos hQ0 hB0) (Nat.mul_pos hQ0 hA0) hW hH
  have hd : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left _ hA0
  have e1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have e2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  obtain ⟨c', L', h1, h2, h3, h4⟩ := normalise_coprime (A := A / Nat.gcd A B) (B := B / Nat.gcd A B)
    (Nat.mul_pos hQ0 hB0) (Nat.mul_pos hQ0 hA0) hL (Nat.coprime_div_gcd_div_gcd hd) (by
      generalize Nat.gcd A B = g at *
      generalize A / g = A₁ at *
      generalize B / g = B₁ at *
      rw [← e1, ← e2]; ring)
  exact ⟨c', L', h1, h2, h3, h4.trans_le hlen⟩

/-- Conséquence pour `f`, sans hypothèse de coprimalité. -/
theorem spirale_f (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) (u q : ℕ → ℕ) (T : ℕ → List Square)
    (hu : ∀ j, 1 ≤ j → j < n → 0 < u j) (hq : ∀ j, 1 ≤ j → j < n → 0 < q j)
    (hT : ∀ j, 1 ≤ j → j < n → IsTiling (u j) (q j) (T j))
    (A B : ℕ) (hA0 : 0 < A) (hB0 : 0 < B) (hA : detA n m u q = A) (hB : detB n m u q = B) :
    ∃ N, B / Nat.gcd A B ≤ N ∧
      f N ≤ 2 * (m + (m + 1 - n) + ∑ j ∈ range (n - 1), (T (j + 1)).length) + 2 := by
  obtain ⟨c, L, hc, h1, h2, h3⟩ := spirale_rectangle n m hn hm u q T hu hq hT A B hA0 hB0 hA hB
  have hA' : 0 < A / Nat.gcd A B := Nat.div_pos (Nat.gcd_le_left _ hA0) (Nat.gcd_pos_of_pos_left _ hA0)
  have hB' : 0 < B / Nat.gcd A B := Nat.div_pos (Nat.gcd_le_right _ hB0) (Nat.gcd_pos_of_pos_left _ hA0)
  refine ⟨_, ?_, (B_deux_copies (Nat.mul_pos hc hB') (Nat.mul_pos hc hA') h1 h2).trans (by omega)⟩
  exact (Nat.le_mul_of_pos_left _ hc).trans (Nat.le_add_right _ _)

end Perkins

