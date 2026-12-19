import PerkinsV4.Pavage

open Finset

namespace Perkins

/-! ## 1. Sommation par parties sur la spirale (seul endroit où sert la planarité) -/

theorem spirale_parts (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) (φ ψ : ℕ → ℤ) (hψ : ∀ k, m ≤ k → ψ k = ψ m) :
    ∑ i ∈ range m, (φ i - φ (i + 1)) * (ψ (i + n) - ψ i)
      + ∑ i ∈ range (m + 1 - n), (φ i - φ (i + n)) * (ψ (i + n - 1) - ψ (i + n))
      + ∑ j ∈ range (n - 1), φ (j + 1) * (ψ (j + 1) - ψ j)
    = φ 0 * (ψ (n - 1) - ψ 0) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = l + r + 1 := ⟨m - l - 1, by omega⟩
  have e1 : l + r + 1 + 1 - (l + 1) = r + 1 := by omega
  simp only [e1, Nat.add_sub_cancel, ← Nat.add_assoc]
  have h1 : ∑ i ∈ range (l + r + 1), (φ i - φ (i + 1)) * (ψ (i + l + 1) - ψ i)
      = ∑ i ∈ range (l + r + 2), φ i * (ψ (i + l + 1) - ψ i)
        - ∑ i ∈ range (l + r + 1), φ (i + 1) * (ψ (i + l + 1) - ψ i) := by
    rw [sum_range_succ _ (l + r + 1), hψ (l + r + 1 + l + 1) (by omega), sub_self, mul_zero, add_zero,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ range (r + 1), (φ i - φ (i + l + 1)) * (ψ (i + l) - ψ (i + l + 1))
      = ∑ i ∈ range (l + r + 2), φ i * (ψ (i + l) - ψ (i + l + 1))
        - ∑ i ∈ range (r + 1), φ (l + i + 1) * (ψ (l + i) - ψ (l + i + 1)) := by
    have : ∑ i ∈ range (l + r + 2), φ i * (ψ (i + l) - ψ (i + l + 1))
        = ∑ i ∈ range (r + 1), φ i * (ψ (i + l) - ψ (i + l + 1)) := by
      symm
      refine sum_subset (fun i hi => by simp only [mem_range] at *; omega) fun i _ hi => ?_
      simp only [mem_range] at hi
      rw [hψ (i + l) (by omega), hψ (i + l + 1) (by omega), sub_self, mul_zero]
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm l i]; ring
  have h3 : ∑ j ∈ range l, φ (j + 1) * (ψ (j + 1) - ψ j)
      - ∑ i ∈ range (r + 1), φ (l + i + 1) * (ψ (l + i) - ψ (l + i + 1))
      = ∑ j ∈ range (l + r + 1), φ (j + 1) * (ψ (j + 1) - ψ j) := by
    rw [Nat.add_assoc l r 1, sum_range_add _ l (r + 1), sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have h4 : ∑ i ∈ range (l + r + 2), φ i * (ψ (i + l + 1) - ψ i)
      + ∑ i ∈ range (l + r + 2), φ i * (ψ (i + l) - ψ (i + l + 1))
      = φ 0 * (ψ l - ψ 0) + ∑ i ∈ range (l + r + 1), φ (i + 1) * (ψ (i + l + 1) - ψ (i + 1)) := by
    rw [← sum_add_distrib, sum_range_succ', add_comm]
    congr 1
    · simp only [Nat.zero_add]; ring
    · refine sum_congr rfl fun i _ => ?_
      rw [show i + 1 + l = i + l + 1 by omega]; ring
  have h5 : ∑ i ∈ range (l + r + 1), φ (i + 1) * (ψ (i + l + 1) - ψ (i + 1))
      - ∑ i ∈ range (l + r + 1), φ (i + 1) * (ψ (i + l + 1) - ψ i)
      + ∑ j ∈ range (l + r + 1), φ (j + 1) * (ψ (j + 1) - ψ j) = 0 := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by ring
  rw [h1, h2]
  linarith

/-! ## 2. Le potentiel dual -/

/-- Accroissement du potentiel dual ; `V = m + 1` sommets ; `c k` = courant de l'arête `k ~ t` (`0 < k < n`). -/
def dg (n m : ℕ) (v c : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k < n then c k else if k ≤ m then v k - v (k - n) else 0

def dw (n m : ℕ) (v c : ℕ → ℤ) (k : ℕ) : ℤ := ∑ i ∈ range k, dg n m v c (i + 1)

theorem dw_succ (n m : ℕ) (v c : ℕ → ℤ) (k : ℕ) :
    dw n m v c (k + 1) = dw n m v c k + dg n m v c (k + 1) := sum_range_succ _ _

theorem dw_const (n m : ℕ) (hm : n ≤ m) (v c : ℕ → ℤ) : ∀ k, m ≤ k → dw n m v c k = dw n m v c m := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [dw_succ, ih, dg, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

/-- Loi des nœuds au sommet `i` (`1 ≤ i ≤ m`), avec le courant `c i` vers `t` si `i < n`. -/
def Kirchhoff (n m : ℕ) (v c : ℕ → ℤ) (i : ℕ) : Prop :=
  (if i < m then v i - v (i + 1) else 0) + (if i + n ≤ m then v i - v (i + n) else 0)
    + (v i - v (i - 1)) + (if i < n then c i else v i - v (i - n)) = 0

theorem dw_h (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) (v c : ℕ → ℤ)
    (hK : ∀ i, 1 ≤ i → i ≤ m → Kirchhoff n m v c i) (i : ℕ) (hi : i < m) :
    dw n m v c (i + n) - dw n m v c i = v i - v (i + 1) := by
  have key : ∀ d i, i + d = m →
      dw n m v c (i + n) - dw n m v c i = if i < m then v i - v (i + 1) else 0 := by
    intro d
    induction d with
    | zero =>
      rintro i h
      rw [ite_eq_right (by omega), dw_const n m hm v c (i + n) (by omega), dw_const n m hm v c i (by omega), sub_self]
    | succ d ih =>
      intro i h
      have h1 := ih (i + 1) (by omega)
      have h2 := hK (i + 1) (by omega) (by omega)
      have h3 := dw_succ n m v c i
      have h4 := dw_succ n m v c (i + n)
      rw [show i + 1 + n = i + n + 1 by omega] at h1
      simp only [Kirchhoff, Nat.add_sub_cancel] at h2
      rw [dg] at h3 h4
      rw [ite_eq_right (show ¬ i + n + 1 < n by omega), show i + n + 1 - n = i + 1 by omega] at h4
      rw [show i + 1 + n = i + n + 1 by omega] at h2
      rw [ite_eq_left (show i < m by omega)]
      split_ifs at * <;> omega
  rw [key (m - i) i (by omega), ite_eq_left hi]

theorem dw_r (n m : ℕ) (hn : 1 ≤ n) (v c : ℕ → ℤ) (i : ℕ) (hi : i + n ≤ m) :
    dw n m v c (i + n - 1) - dw n m v c (i + n) = v i - v (i + n) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  have := dw_succ (l + 1) m v c (i + l)
  rw [dg, ite_eq_right (by omega), ite_eq_left (by omega), show i + l + 1 - (l + 1) = i by omega] at this
  simp only [← Nat.add_assoc, Nat.add_sub_cancel]
  linarith

theorem dw_s (n m : ℕ) (v c : ℕ → ℤ) (j : ℕ) (hj : j + 1 < n) :
    dw n m v c (j + 1) - dw n m v c j = c (j + 1) := by
  rw [dw_succ, dg, ite_eq_left hj]; ring

/-! ## 3. Multiplicité : produit de deux indicatrices -/

/-- Indicatrice de `X < a`. -/
def ind (X a : ℤ) : ℤ := if X < a then 1 else 0

/-- Multiplicité signée du rectangle `[p, p') × [r, r')` en la cellule `(X, Y)`. -/
def mul2 (X Y p p' r r' : ℤ) : ℤ := (ind Y r' - ind Y r) * (ind X p' - ind X p)

/-- Les deux accroissements ont le même signe : la multiplicité est `≥ 0`. -/
theorem mul2_nonneg {p p' r r' : ℤ} (h : (p ≤ p' ∧ r ≤ r') ∨ (p' ≤ p ∧ r' ≤ r)) (X Y : ℤ) :
    0 ≤ mul2 X Y p p' r r' := by
  unfold mul2 ind
  split_ifs <;> omega

/-- L'identité de recouvrement : la somme des multiplicités est l'indicatrice du grand rectangle. -/
theorem somme_mult (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) (v c : ℕ → ℤ) (X Y : ℤ) :
    ∑ i ∈ range m, mul2 X Y (dw n m v c i) (dw n m v c (i + n)) (v (i + 1)) (v i)
      + ∑ i ∈ range (m + 1 - n), mul2 X Y (dw n m v c (i + n)) (dw n m v c (i + n - 1)) (v (i + n)) (v i)
      + ∑ j ∈ range (n - 1), mul2 X Y (dw n m v c j) (dw n m v c (j + 1)) 0 (v (j + 1))
    = mul2 X Y 0 (dw n m v c (n - 1)) 0 (v 0) := by
  have h := spirale_parts n m hn hm (fun i => ind Y (v i) - ind Y 0) (fun k => ind X (dw n m v c k))
    (fun k hk => by simp only [dw_const n m hm v c k hk])
  simp only [sub_sub_sub_cancel_right] at h
  simpa only [mul2, show dw n m v c 0 = 0 from rfl] using h

end Perkins
