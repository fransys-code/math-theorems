module

public import Perkins.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Geometric lemmas

Area criterion (inside + pairwise separated + sum of areas = partition), scaling, transposition,
translation, filling the hole of a gadget.
-/

@[expose] public section

namespace Perkins

/-- Rectangle with corner `(x, y)`, width `w`, height `h`. -/
structure Rect where
  x : ℕ
  y : ℕ
  w : ℕ
  h : ℕ

def Rect.Contains (p : Rect) (a b : ℕ) : Prop :=
  p.x ≤ a ∧ a < p.x + p.w ∧ p.y ≤ b ∧ b < p.y + p.h

instance (q : Rect) (a b : ℕ) : Decidable (q.Contains a b) := by
  unfold Rect.Contains; infer_instance

/-- Separation by a horizontal or vertical line. -/
def Rect.Sep (p q : Rect) : Prop :=
  p.x + p.w ≤ q.x ∨ q.x + q.w ≤ p.x ∨ p.y + p.h ≤ q.y ∨ q.y + q.h ≤ p.y

def Square.toRect (q : Square) : Rect := ⟨q.x, q.y, q.side, q.side⟩

/-- Number of squares of `L` that contain the cell `(a, b)`. -/
def cnt (L : List Square) (a b : ℕ) : ℕ := L.countP (fun q => decide (q.Contains a b))

def rcnt (P : List Rect) (a b : ℕ) : ℕ := P.countP (fun q => decide (q.Contains a b))

/-- Tiling of the rectangle `p` (with any corner), seen on all cells of the quarter plane. -/
def Tiles (p : Rect) (L : List Square) : Prop :=
  (∀ q ∈ L, 0 < q.side) ∧ ∀ a b, cnt L a b = if p.Contains a b then 1 else 0

theorem cnt_toRect (L : List Square) (a b : ℕ) : rcnt (L.map Square.toRect) a b = cnt L a b := by
  unfold rcnt cnt
  rw [List.countP_map]
  rfl

theorem isTiling_iff (W H : ℕ) (L : List Square) : IsTiling W H L ↔ Tiles ⟨0, 0, W, H⟩ L := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => (h1 q hq).1, fun a b => ?_⟩
    split_ifs with hc
    · simp only [Rect.Contains] at hc
      exact h2 a (by omega) b (by omega)
    · unfold cnt
      rw [List.countP_eq_zero]
      intro q hq hqc
      have := h1 q hq
      simp only [Square.Contains, decide_eq_true_eq] at hqc
      simp only [Rect.Contains] at hc
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · intro q hq
      have hs := h1 q hq
      have hp : 0 < cnt L (q.x + q.side - 1) (q.y + q.side - 1) := by
        unfold cnt
        rw [List.countP_pos_iff]
        refine ⟨q, hq, ?_⟩
        simp only [Square.Contains, decide_eq_true_eq]
        omega
      rw [h2] at hp
      split_ifs at hp with hc
      · simp only [Rect.Contains] at hc
        omega
      · omega
    · intro a ha b hb
      have := h2 a b
      rw [ite_eq_left (by simp only [Rect.Contains]; omega)] at this
      exact this

/-! ## Area criterion -/

theorem rcnt_le_one {P : List Rect} (hP : P.Pairwise Rect.Sep) (a b : ℕ) : rcnt P a b ≤ 1 := by
  induction hP with
  | nil => simp [rcnt]
  | @cons p l hp _ ih =>
    unfold rcnt at *
    rw [List.countP_cons]
    by_cases hc : p.Contains a b
    · have : l.countP (fun q => decide (q.Contains a b)) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq hqc
        have := hp q hq
        simp only [Rect.Contains, Rect.Sep, decide_eq_true_eq] at *
        omega
      simp [this, hc]
    · simpa [hc] using ih

theorem sum_rcnt (W H : ℕ) (P : List Rect) (hin : ∀ p ∈ P, p.x + p.w ≤ W ∧ p.y + p.h ≤ H) :
    ∑ c ∈ Finset.range W ×ˢ Finset.range H, rcnt P c.1 c.2 = (P.map fun p => p.w * p.h).sum := by
  induction P with
  | nil => simp [rcnt]
  | cons p l ih =>
    have hp := hin p (by simp)
    have ih' := ih (fun q hq => hin q (by simp [hq]))
    simp only [rcnt, List.countP_cons, Finset.sum_add_distrib, List.map_cons, List.sum_cons] at *
    rw [ih', add_comm]
    congr 1
    simp only [decide_eq_true_eq]
    rw [← Finset.card_filter]
    have : (Finset.range W ×ˢ Finset.range H).filter (fun c => p.Contains c.1 c.2)
        = Finset.Ico p.x (p.x + p.w) ×ˢ Finset.Ico p.y (p.y + p.h) := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter]
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico, Rect.Contains]
      omega
    rw [this, Finset.card_product]
    simp

/-- Area criterion: rectangles inside `[0,W)×[0,H)`, pairwise separated and of total area `W * H`,
cover each cell exactly once. -/
theorem partition_of_area (W H : ℕ) (P : List Rect)
    (hin : ∀ p ∈ P, p.x + p.w ≤ W ∧ p.y + p.h ≤ H) (hP : P.Pairwise Rect.Sep)
    (harea : (P.map fun p => p.w * p.h).sum = W * H) (a b : ℕ) :
    rcnt P a b = if (⟨0, 0, W, H⟩ : Rect).Contains a b then 1 else 0 := by
  split_ifs with hc
  · by_contra hne
    have hlt : rcnt P a b < 1 := lt_of_le_of_ne (rcnt_le_one hP a b) hne
    have hmem : (a, b) ∈ Finset.range W ×ˢ Finset.range H := by
      simp only [Rect.Contains] at hc
      simp only [Finset.mem_product, Finset.mem_range]; omega
    have := Finset.sum_lt_sum (s := Finset.range W ×ˢ Finset.range H)
      (f := fun c => rcnt P c.1 c.2) (g := fun _ => 1)
      (fun c _ => rcnt_le_one hP c.1 c.2) ⟨(a, b), hmem, hlt⟩
    rw [sum_rcnt W H P hin, harea] at this
    simp at this
  · unfold rcnt
    rw [List.countP_eq_zero]
    intro q hq hqc
    have := hin q hq
    simp only [Rect.Contains, decide_eq_true_eq] at *
    omega

/-! ## Scaling, transposition, translation -/

def Square.scale (d : ℕ) (q : Square) : Square := ⟨d * q.x, d * q.y, d * q.side⟩
def Square.swap (q : Square) : Square := ⟨q.y, q.x, q.side⟩
def Square.shift (dx dy : ℕ) (q : Square) : Square := ⟨dx + q.x, dy + q.y, q.side⟩

theorem mul_le_iff_div {d x a : ℕ} (hd : 0 < d) : d * x ≤ a ↔ x ≤ a / d := by
  rw [Nat.le_div_iff_mul_le hd, mul_comm]

theorem lt_mul_iff_div {d x a : ℕ} (hd : 0 < d) : a < d * x ↔ a / d < x := by
  rw [Nat.div_lt_iff_lt_mul hd, mul_comm]

theorem Tiles.scale {W H d : ℕ} (hd : 0 < d) {L : List Square} (hL : Tiles ⟨0, 0, W, H⟩ L) :
    Tiles ⟨0, 0, d * W, d * H⟩ (L.map (Square.scale d)) := by
  refine ⟨?_, fun a b => ?_⟩
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact Nat.mul_pos hd (hL.1 q' hq')
  · have h1 : cnt (L.map (Square.scale d)) a b = cnt L (a / d) (b / d) := by
      unfold cnt
      rw [List.countP_map]
      apply List.countP_congr
      intro q _
      simp only [Function.comp, Square.Contains, Square.scale, decide_eq_true_eq, ← Nat.mul_add,
        mul_le_iff_div hd, lt_mul_iff_div hd]
    rw [h1, hL.2]
    simp only [Rect.Contains, Nat.zero_add, Nat.zero_le, true_and, lt_mul_iff_div hd]

theorem Tiles.swap {W H : ℕ} {L : List Square} (hL : Tiles ⟨0, 0, W, H⟩ L) :
    Tiles ⟨0, 0, H, W⟩ (L.map Square.swap) := by
  refine ⟨?_, fun a b => ?_⟩
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hL.1 q' hq'
  · have h1 : cnt (L.map Square.swap) a b = cnt L b a := by
      unfold cnt
      rw [List.countP_map]
      apply List.countP_congr
      intro q _
      simp only [Function.comp, decide_eq_true_eq]
      simp only [Square.Contains, Square.swap]
      tauto
    rw [h1, hL.2]
    refine if_congr ?_ rfl rfl
    simp only [Rect.Contains]
    tauto

theorem Tiles.shift {W H : ℕ} (dx dy : ℕ) {L : List Square} (hL : Tiles ⟨0, 0, W, H⟩ L) :
    Tiles ⟨dx, dy, W, H⟩ (L.map (Square.shift dx dy)) := by
  refine ⟨?_, fun a b => ?_⟩
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hL.1 q' hq'
  · by_cases hab : dx ≤ a ∧ dy ≤ b
    · have h1 : cnt (L.map (Square.shift dx dy)) a b = cnt L (a - dx) (b - dy) := by
        unfold cnt
        rw [List.countP_map]
        apply List.countP_congr
        intro q _
        simp only [Function.comp, decide_eq_true_eq]
        simp only [Square.Contains, Square.shift]
        omega
      rw [h1, hL.2]
      refine if_congr ?_ rfl rfl
      simp only [Rect.Contains]
      omega
    · rw [ite_eq_right (by simp only [Rect.Contains]; omega)]
      unfold cnt
      rw [List.countP_eq_zero]
      intro q hq hqc
      obtain ⟨q', _, rfl⟩ := List.mem_map.1 hq
      simp only [decide_eq_true_eq] at hqc
      simp only [Square.Contains, Square.shift] at hqc
      omega

/-- Filling the hole: if the squares `S` and the rectangle `p` partition `[0,W)×[0,H)`, and `L` tiles
`p`, then `S ++ L` tiles the large rectangle. -/
theorem fill_hole {W H : ℕ} {S L : List Square} {p : Rect} (hS : ∀ q ∈ S, 0 < q.side)
    (hpart : ∀ a b, rcnt (p :: S.map Square.toRect) a b
      = if (⟨0, 0, W, H⟩ : Rect).Contains a b then 1 else 0)
    (hL : Tiles p L) : Tiles ⟨0, 0, W, H⟩ (S ++ L) := by
  refine ⟨fun q hq => ?_, fun a b => ?_⟩
  · rcases List.mem_append.1 hq with h | h
    · exact hS q h
    · exact hL.1 q h
  · rw [← hpart a b]
    have h1 : cnt (S ++ L) a b = cnt S a b + cnt L a b := by simp [cnt, List.countP_append]
    have h2 : rcnt (p :: S.map Square.toRect) a b
        = cnt S a b + if p.Contains a b then 1 else 0 := by
      rw [← cnt_toRect]; simp [rcnt, List.countP_cons]
    rw [h1, h2, hL.2]

end Perkins
