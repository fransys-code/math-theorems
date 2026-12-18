module

public import Perkins.Tiling
public import Perkins.Data.Tables

/-!
# Boolean checkers for the certificate, and their correctness

* `exc j`: finite list of exceptional `N`, for which the bound `Good N j` of the induction is not claimed
  (`excRowOK` checks for them an explicit tiling and two weaker bounds).
* `stateOK j r it mv`: for every `N ≡ r [MOD Q]` with `N ∉ exc j`, either `N` is in the list `it`, with an explicit
  tiling, or the move `mv` (division or gadget) leads to a smaller case that is not exceptional.

Everything is computed in `ℕ`. The potential is stored multiplied by `D = 10⁶`, and `log₂ (p / q)` is bounded
below by `m / K` where `2 ^ m * q ^ K ≤ p ^ K`. A "gadget" is what `PROOF.md` calls a tile: squares and one hole.
-/

@[expose] public section

namespace Perkins

def Q : ℕ := 576
def K : ℕ := 4096
def D : ℕ := 1000000
/-- The constant of the induction, multiplied by `D`. -/
def Cst : ℕ := 269280

/-- What is proved by induction: a tiling of `N × (N+j)` with at most
`2189/1250 · log₂ N + Φ(j, N mod Q) + 0.26928` squares. -/
def Good (N j : ℕ) : Prop :=
  ∃ L : List Square, IsTiling N (N + j) L ∧
    (L.length : ℝ) ≤ 2189 / 1250 * Real.logb 2 N + (phi j (N % Q) : ℝ) / D + (Cst : ℝ) / D

/-! ## Boolean utilities -/

theorem beq_iff (a b : ℕ) : (Nat.beq a b = true) = (a = b) :=
  propext ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_spec {f : ℕ → Bool} {n : ℕ} (hn : allBelow f n = true) : ∀ u < n, f u = true := by
  induction n with
  | zero => intro u hu; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at hn
    intro u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | h
    · exact ih hn.2 u h
    · exact h ▸ hn.1

def pairwiseB {α : Type} (s : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (s a) && pairwiseB s l

theorem pairwiseB_spec {α : Type} {s : α → α → Bool} {l : List α} (hl : pairwiseB s l = true) :
    l.Pairwise (fun a b => s a b = true) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at hl
    exact List.Pairwise.cons hl.1 (ih hl.2)

def memB (n : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => Nat.beq a n || memB n l

theorem memB_iff {n : ℕ} {l : List ℕ} : memB n l = true ↔ n ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons a l ih => rw [memB, Bool.or_eq_true, beq_iff, ih, List.mem_cons, eq_comm (a := a)]

/-! ## Arithmetic of the bound -/

/-- `k + φ'/D ≤ (2189/1250)·(m/K) + φ/D`, without denominators. -/
def ineqOK (k φ φ' m : ℕ) : Bool := Nat.ble (1250 * K * (D * k + φ')) (2189 * D * m + 1250 * K * φ)

theorem ineqOK_spec {k φ φ' m : ℕ} (hi : ineqOK k φ φ' m = true) :
    (k : ℝ) + (φ' : ℝ) / D ≤ 2189 / 1250 * ((m : ℝ) / K) + (φ : ℝ) / D := by
  have h1 : 1250 * K * (D * k + φ') ≤ 2189 * D * m + 1250 * K * φ := Nat.le_of_ble_eq_true hi
  have h2 : ((1250 * K * (D * k + φ') : ℕ) : ℝ) ≤ ((2189 * D * m + 1250 * K * φ : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2
  simp only [K, D] at *
  push_cast at *
  linarith

theorem log_lower {m p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 2 ^ m * q ^ K ≤ p ^ K) :
    (m : ℝ) / K ≤ Real.logb 2 p - Real.logb 2 q := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (2 : ℝ) ^ m * (q : ℝ) ^ K ≤ (p : ℝ) ^ K := by exact_mod_cast hm
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have hK : (0 : ℝ) < K := by norm_num [K]
  rw [div_le_iff₀ hK]
  linarith

theorem log_lower_nat {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ^ m ≤ N ^ K) : (m : ℝ) / K ≤ Real.logb 2 N := by
  have := log_lower (q := 1) hN le_rfl (by simpa using hm)
  simpa using this

/-- Induction step for the bound, for a factor `p / q` with `p n' ≤ q N`. -/
theorem step_bound {k φ φ' m l n' p q N : ℕ} (hn' : 1 ≤ n') (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hmul : p * n' ≤ q * N) (hm : 2 ^ m * q ^ K ≤ p ^ K) (hi : ineqOK k φ φ' m = true)
    (hl : (l : ℝ) ≤ 2189 / 1250 * Real.logb 2 n' + (φ' : ℝ) / D + (Cst : ℝ) / D) :
    ((k + l : ℕ) : ℝ) ≤ 2189 / 1250 * Real.logb 2 N + (φ : ℝ) / D + (Cst : ℝ) / D := by
  have h1 := ineqOK_spec hi
  have h2 := log_lower hp hq hm
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn'' : (0 : ℝ) < n' := by exact_mod_cast hn'
  have hN : (0 : ℝ) < N := by
    have : 0 < q * N := lt_of_lt_of_le (Nat.mul_pos hp hn') hmul
    exact_mod_cast Nat.pos_of_mul_pos_left this
  have h3 : Real.logb 2 p + Real.logb 2 n' ≤ Real.logb 2 q + Real.logb 2 N := by
    rw [← Real.logb_mul hp'.ne' hn''.ne', ← Real.logb_mul hq'.ne' hN.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hmul)
  push_cast
  linarith

/-! ## Explicit tilings -/

def sepB (p q : Rect) : Bool :=
  Nat.ble (p.x + p.w) q.x || Nat.ble (q.x + q.w) p.x || Nat.ble (p.y + p.h) q.y || Nat.ble (q.y + q.h) p.y

theorem sepB_spec {p q : Rect} (hs : sepB p q = true) : p.Sep q := by
  simp only [sepB, Bool.or_eq_true, Nat.ble_eq] at hs
  unfold Rect.Sep
  tauto

def tilingOK (W H : ℕ) (S : List Square) : Bool :=
  S.all (fun q => Nat.ble 1 q.side && (Nat.ble (q.x + q.side) W && Nat.ble (q.y + q.side) H)) &&
  (pairwiseB sepB (S.map Square.toRect) &&
   Nat.beq (S.map fun q => q.side * q.side).sum (W * H))

theorem tilingOK_spec {W H : ℕ} {S : List Square} (hS : tilingOK W H S = true) : IsTiling W H S := by
  simp only [tilingOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, beq_iff] at hS
  obtain ⟨h1, h2, h3⟩ := hS
  rw [isTiling_iff]
  refine ⟨fun q hq => (h1 q hq).1, fun a b => ?_⟩
  rw [← cnt_toRect]
  apply partition_of_area
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (h1 q hq).2
  · exact (pairwiseB_spec h2).imp sepB_spec
  · rw [List.map_map]; exact h3

/-- Decodes `k` squares written in base `b`: `x`, `y`, side, then the next square. -/
def decode (b : ℕ) : ℕ → ℕ → List Square
  | 0, _ => []
  | k + 1, c => ⟨c % b, c / b % b, c / b / b % b⟩ :: decode b k (c / b / b / b)

theorem decode_length (b k : ℕ) : ∀ c, (decode b k c).length = k := by
  induction k with
  | zero => intro c; rfl
  | succ k ih => intro c; simp [decode, ih]

/-- An explicit case: `N`, number `k` of squares, lower bound `m` for `K · log₂ N`, squares encoded in base `N + 5`. -/
structure Item where
  N : ℕ
  k : ℕ
  m : ℕ
  code : ℕ

def Item.squares (c : Item) : List Square := decode (c.N + 5) c.k c.code

/-- The case is exceptional, or its explicit tiling satisfies the bound of the induction. -/
def itemOK (j : ℕ) (c : Item) : Bool :=
  memB c.N (exc j) ||
  (Nat.ble 1 c.N && (Nat.ble (2 ^ c.m) (c.N ^ K) &&
    (ineqOK c.k (phi j (c.N % Q) + Cst) 0 c.m && tilingOK c.N (c.N + j) c.squares)))

theorem itemOK_spec {j : ℕ} {c : Item} (ok : itemOK j c = true) (hx : c.N ∉ exc j) : Good c.N j := by
  simp only [itemOK, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, memB_iff] at ok
  obtain ⟨hN, hm, hi, ht⟩ := ok.resolve_left hx
  refine ⟨_, tilingOK_spec ht, ?_⟩
  have h1 := ineqOK_spec hi
  have h2 := log_lower_nat hN hm
  rw [Item.squares, decode_length]
  push_cast at h1 ⊢
  rw [add_div] at h1
  simp only [zero_div, add_zero] at h1
  linarith

/-- Weaker bounds, true for all `n`: the one stated for `h`, and the one used for `f`. -/
def Weak (n j : ℕ) : Prop :=
  ∃ L : List Square, IsTiling n (n + j) L ∧
    (L.length : ℝ) ≤ 2189 / 1250 * Real.logb 2 n + 872273 / 100000 ∧
    2 * (L.length : ℝ) + 2 ≤ 2189 / 625 * (1 + Real.logb 2 n) + 93 / 10

/-- Each exception in `l`, for the gap `j`, has an explicit tiling that satisfies `Weak`. -/
def excRowOK (j : ℕ) : List ℕ → List Item → Bool
  | [], _ => true
  | _ :: _, [] => false
  | n :: l, c :: t =>
    (Nat.beq c.N n && (Nat.ble 1 n && (Nat.ble (2 ^ c.m) (n ^ K) && (ineqOK c.k 8722730 0 c.m &&
      (ineqOK (2 * c.k + 2) 9300000 0 (2 * (K + c.m)) && tilingOK n (n + j) c.squares))))) && excRowOK j l t

theorem excRowOK_spec {j : ℕ} {l : List ℕ} : ∀ {t : List Item}, excRowOK j l t = true →
    ∀ n ∈ l, Weak n j := by
  induction l with
  | nil => intro t _ n hn; simp at hn
  | cons a l ih =>
    intro t ok n hn
    cases t with
    | nil => simp [excRowOK] at ok
    | cons c t =>
      simp only [excRowOK, Bool.and_eq_true, Nat.ble_eq, beq_iff] at ok
      obtain ⟨⟨_, hN, hm, hi1, hi2, ht⟩, hl⟩ := ok
      rcases List.mem_cons.1 hn with rfl | h
      · have h1 := ineqOK_spec hi1
        have h2 := ineqOK_spec hi2
        have h3 := log_lower_nat hN hm
        refine ⟨_, tilingOK_spec ht, ?_, ?_⟩
        · rw [Item.squares, decode_length]
          simp only [D] at h1
          push_cast at h1
          linarith
        · rw [Item.squares, decode_length]
          have hK : ((2 * (K + c.m) : ℕ) : ℝ) / K = 2 * (1 + (c.m : ℝ) / K) := by
            have : (K : ℝ) ≠ 0 := by norm_num [K]
            push_cast
            field_simp
          rw [hK] at h2
          simp only [D] at h2
          push_cast at h2
          linarith
      · exact ih hl n h

/-! ## Affine forms in `t`, and gadgets -/

/-- The affine form `t ↦ A + B t`. -/
structure Aff where
  A : ℕ
  B : ℕ

def Aff.eval (f : Aff) (t : ℕ) : ℕ := f.A + f.B * t
def Aff.add (f g : Aff) : Aff := ⟨f.A + g.A, f.B + g.B⟩
/-- Adding a constant. -/
def Aff.addC (f : Aff) (c : ℕ) : Aff := ⟨f.A + c, f.B⟩
/-- Coefficientwise comparison: sufficient for `f t ≤ g t` for all `t`. -/
def Aff.le (f g : Aff) : Bool := Nat.ble f.A g.A && Nat.ble f.B g.B

theorem Aff.eval_add (f g : Aff) (t : ℕ) : (f.add g).eval t = f.eval t + g.eval t := by
  simp only [Aff.eval, Aff.add]; ring

theorem Aff.eval_addC (f : Aff) (c t : ℕ) : (f.addC c).eval t = f.eval t + c := by
  simp only [Aff.eval, Aff.addC]; ring

theorem Aff.le_spec {f g : Aff} (hl : f.le g = true) (t : ℕ) : f.eval t ≤ g.eval t := by
  simp only [Aff.le, Bool.and_eq_true, Nat.ble_eq] at hl
  exact Nat.add_le_add hl.1 (Nat.mul_le_mul_right t hl.2)

structure ARect where
  x : Aff
  y : Aff
  w : Aff
  h : Aff

def ARect.eval (p : ARect) (t : ℕ) : Rect := ⟨p.x.eval t, p.y.eval t, p.w.eval t, p.h.eval t⟩

def asepB (p q : ARect) : Bool :=
  (p.x.add p.w).le q.x || (q.x.add q.w).le p.x || (p.y.add p.h).le q.y || (q.y.add q.h).le p.y

theorem asepB_spec {p q : ARect} (hs : asepB p q = true) (t : ℕ) : (p.eval t).Sep (q.eval t) := by
  simp only [asepB, Bool.or_eq_true] at hs
  unfold Rect.Sep
  simp only [ARect.eval, ← Aff.eval_add]
  rcases hs with ((h | h) | h) | h
  · exact Or.inl (Aff.le_spec h t)
  · exact Or.inr (Or.inl (Aff.le_spec h t))
  · exact Or.inr (Or.inr (Or.inl (Aff.le_spec h t)))
  · exact Or.inr (Or.inr (Or.inr (Aff.le_spec h t)))

/-- Coefficients of `t⁰, t¹, t²` in the sum of the areas. -/
def area0 (P : List ARect) : ℕ := (P.map fun p => p.w.A * p.h.A).sum
def area1 (P : List ARect) : ℕ := (P.map fun p => p.w.A * p.h.B + p.w.B * p.h.A).sum
def area2 (P : List ARect) : ℕ := (P.map fun p => p.w.B * p.h.B).sum

theorem area_eval (P : List ARect) (t : ℕ) :
    ((P.map fun p => p.eval t).map fun p => p.w * p.h).sum = area0 P + area1 P * t + area2 P * t ^ 2 := by
  induction P with
  | nil => simp [area0, area1, area2]
  | cons p l ih =>
    simp only [area0, area1, area2, List.map_cons, List.sum_cons] at *
    rw [ih]
    simp only [ARect.eval, Aff.eval]
    ring

/-- The affine rectangles `P` partition `W × H`, for all `t`. -/
def apartOK (W H : Aff) (P : List ARect) : Bool :=
  P.all (fun p => (p.x.add p.w).le W && (p.y.add p.h).le H) &&
  (pairwiseB asepB P &&
  (Nat.beq (area0 P) (W.A * H.A) && (Nat.beq (area1 P) (W.A * H.B + W.B * H.A) &&
    Nat.beq (area2 P) (W.B * H.B))))

theorem apartOK_spec {W H : Aff} {P : List ARect} (hP : apartOK W H P = true) (t a b : ℕ) :
    rcnt (P.map fun p => p.eval t) a b
      = if (⟨0, 0, W.eval t, H.eval t⟩ : Rect).Contains a b then 1 else 0 := by
  simp only [apartOK, Bool.and_eq_true, List.all_eq_true, beq_iff] at hP
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  apply partition_of_area
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := h1 q hq
    simp only [ARect.eval, ← Aff.eval_add]
    exact ⟨Aff.le_spec this.1 t, Aff.le_spec this.2 t⟩
  · rw [List.pairwise_map]
    exact (pairwiseB_spec h2).imp fun h => asepB_spec h t
  · rw [area_eval, h3, h4, h5]
    simp only [Aff.eval]
    ring

/-- Affine square with corner `(x, y)` and side `s`. -/
structure ASquare where
  x : Aff
  y : Aff
  s : Aff

def ASquare.eval (q : ASquare) (t : ℕ) : Square := ⟨q.x.eval t, q.y.eval t, q.s.eval t⟩
def ASquare.toARect (q : ASquare) : ARect := ⟨q.x, q.y, q.s, q.s⟩

/-- A gadget instantiated in a class `N = r + Q (t0 + t)`, `t ≥ 0`: squares affine in `t` and a hole with
corner `(hx, hy)`, width `n` and height `n + i`. One then uses `e ∣ n`, `e ∣ i`. The reduction factor is `p / q`:
`p * (n / e) ≤ q * N`. `per` is a period in `t` of `(n / e) mod Q`, and `2 ^ m * q ^ K ≤ p ^ K`. -/
structure Gadget where
  t0 : ℕ
  squares : List ASquare
  hx : Aff
  hy : Aff
  n : Aff
  i : ℕ
  p : ℕ
  q : ℕ
  e : ℕ
  per : ℕ
  m : ℕ

def Gadget.hole (g : Gadget) : ARect := ⟨g.hx, g.hy, g.n, g.n.addC g.i⟩

/-- A move: division by `e` (with `2 ^ m ≤ e ^ K`), or a gadget. -/
inductive Move where
  | homot (e m : ℕ)
  | gadget (g : Gadget)

/-- `S` contains all the `N` of the class that lead to an exceptional case. -/
def homotOK (j r : ℕ) (S : List ℕ) (e m : ℕ) : Bool :=
  Nat.ble 2 e && (Nat.beq (j % e) 0 && (Nat.beq (r % e) 0 && (Nat.beq (Q % e) 0 &&
  (Nat.ble (2 ^ m) (e ^ K) &&
  ((exc (j / e)).all (fun x => !Nat.beq (e * x % Q) r || memB (e * x) S) &&
  allBelow (fun u => ineqOK 0 (phi j r) (phi (j / e) ((r / e + Q / e * u) % Q)) m) e)))))

/-- `S` contains all the `N` of the class with `t < t0`, and those that lead to an exceptional case. -/
def landOK (r t0 A B : ℕ) (S X : List ℕ) : Bool :=
  Nat.ble 1 B && (allBelow (fun t => Nat.beq (r + Q * t) 0 || memB (r + Q * t) S) t0 &&
  X.all (fun x => Nat.ble (x + 1) A || (!Nat.beq ((x - A) % B) 0 || memB (r + Q * (t0 + (x - A) / B)) S)))

def gadgetOK (j r : ℕ) (S : List ℕ) (g : Gadget) : Bool :=
  Nat.ble 1 g.e && (Nat.ble 1 g.q && (Nat.ble (g.q + 1) g.p && (Nat.ble 1 g.per && (Nat.ble 1 g.n.A &&
  (Nat.beq (g.n.A % g.e) 0 && (Nat.beq (g.n.B % g.e) 0 && (Nat.beq (g.i % g.e) 0 &&
  (Nat.ble 1 (g.i / g.e) && (Nat.ble (g.i / g.e) 4 &&
  (landOK r g.t0 (g.n.A / g.e) (g.n.B / g.e) S (exc (g.i / g.e)) &&
  (Nat.ble (g.p * (g.n.A / g.e)) (g.q * (r + Q * g.t0)) && (Nat.ble (g.p * (g.n.B / g.e)) (g.q * Q) &&
  (g.squares.all (fun q => Nat.ble 1 q.s.A) &&
  (apartOK ⟨r + Q * g.t0, Q⟩ ⟨r + Q * g.t0 + j, Q⟩ (g.hole :: g.squares.map ASquare.toARect) &&
  (Nat.ble (2 ^ g.m * g.q ^ K) (g.p ^ K) &&
  (Nat.beq (g.n.B / g.e * g.per % Q) 0 &&
  allBelow (fun u => ineqOK g.squares.length (phi j r)
    (phi (g.i / g.e) ((g.n.A / g.e + g.n.B / g.e * u) % Q)) g.m) g.per))))))))))))))))

def moveOK (j r : ℕ) (S : List ℕ) : Move → Bool
  | .homot e m => homotOK j r S e m
  | .gadget g => gadgetOK j r S g

def stateOK (j r : ℕ) (it : List Item) (mv : Move) : Bool :=
  it.all (itemOK j) && moveOK j r (it.map Item.N) mv

/-- Induction hypothesis: all smaller cases that are not exceptional are good. -/
def Hyp (N : ℕ) : Prop := ∀ N' < N, 1 ≤ N' → ∀ j', 1 ≤ j' → j' ≤ 4 → N' ∉ exc j' → Good N' j'

/-- Periodicity: only `t mod per` matters. -/
theorem residue_periodic {A B p M : ℕ} (hp : B * p % M = 0) (t : ℕ) :
    (A + B * t) % M = (A + B * (t % p)) % M := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hp
  have : A + B * t = A + B * (t % p) + M * (c * (t / p)) := by
    conv_lhs => rw [← Nat.mod_add_div t p]
    calc A + B * (t % p + p * (t / p)) = A + B * (t % p) + (B * p) * (t / p) := by ring
      _ = _ := by rw [hc]; ring
  rw [this, Nat.add_mul_mod_self_left]

theorem homotOK_spec {j r e m N : ℕ} {S : List ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) (hN : 1 ≤ N) (hr : N % Q = r)
    (ok : homotOK j r S e m = true)
    (hS : N ∉ S) (IH : Hyp N) : Good N j := by
  simp only [homotOK, Bool.and_eq_true, Nat.ble_eq, beq_iff, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', memB_iff] at ok
  obtain ⟨he, hje, hre, hQe, hm, hland, hall⟩ := ok
  have he0 : 0 < e := by omega
  obtain ⟨j', rfl⟩ := Nat.dvd_of_mod_eq_zero hje
  obtain ⟨r', rfl⟩ := Nat.dvd_of_mod_eq_zero hre
  obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hQe
  have hNeq : N = e * (r' + q' * (N / Q)) := by
    have := Nat.mod_add_div N Q
    rw [hr] at this
    calc N = e * r' + Q * (N / Q) := this.symm
      _ = e * r' + (e * q') * (N / Q) := by rw [← hq']
      _ = _ := by ring
  obtain ⟨n', hn'⟩ : ∃ n', n' = r' + q' * (N / Q) := ⟨_, rfl⟩
  rw [← hn'] at hNeq
  have hn'1 : 1 ≤ n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h] at hNeq; omega
    · exact h
  have hlt : n' < N := by rw [hNeq]; nlinarith
  have hj'1 : 1 ≤ j' := by
    rcases Nat.eq_zero_or_pos j' with h | h
    · rw [h] at hj; omega
    · exact h
  have hj'4 : j' ≤ 4 := by nlinarith
  have hnx : n' ∉ exc j' := by
    intro hx
    rw [Nat.mul_div_cancel_left _ he0] at hland
    rcases hland n' hx with h | h
    · rw [← hNeq, hr, Nat.beq_refl] at h
      exact absurd h (by decide)
    · rw [← hNeq] at h
      exact hS h
  obtain ⟨L, hL, hlen⟩ := IH n' hlt hn'1 j' hj'1 hj'4 hnx
  refine ⟨L.map (Square.scale e), ?_, ?_⟩
  · rw [isTiling_iff] at hL ⊢
    have := hL.scale he0
    rw [Nat.mul_add, ← hNeq] at this
    exact this
  · have hres : n' % Q = (r' + q' * ((N / Q) % e)) % Q := by
      rw [hn']; exact residue_periodic (by rw [hq', mul_comm]; exact Nat.mod_self _) _
    have hi := allBelow_spec hall ((N / Q) % e) (Nat.mod_lt _ he0)
    have hQd : Q / e = q' := by rw [hq']; exact Nat.mul_div_cancel_left _ he0
    rw [Nat.mul_div_cancel_left _ he0, Nat.mul_div_cancel_left _ he0, hQd, ← hres] at hi
    have := step_bound (N := N) (q := 1) hn'1 (by omega : 1 ≤ e) le_rfl
      (by rw [one_mul, ← hNeq]) (by simpa using hm) hi hlen
    rw [hr, List.length_map]
    simpa using this

theorem gadgetOK_spec {j r N : ℕ} {S : List ℕ} {g : Gadget} (hN : 1 ≤ N) (hr : N % Q = r)
    (ok : gadgetOK j r S g = true)
    (hS : N ∉ S) (IH : Hyp N) : Good N j := by
  simp only [gadgetOK, Bool.and_eq_true, Nat.ble_eq, beq_iff, List.all_eq_true] at ok
  obtain ⟨he, hq, hpq, hper, hnA, hAe, hBe, hie, hi1, hi4, hland, haA, haB, hsq, hpart, hm, hp, hall⟩ := ok
  have he0 : 0 < g.e := he
  -- the parameter `t`
  have hdiv := Nat.mod_add_div N Q
  rw [hr] at hdiv
  simp only [landOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    memB_iff] at hland
  obtain ⟨hB1, hlow, hhit⟩ := hland
  have hge : g.t0 ≤ N / Q := by
    by_contra hcon
    have h := allBelow_spec hlow (N / Q) (by omega)
    simp only [Bool.or_eq_true, beq_iff, memB_iff] at h
    rw [hdiv] at h
    rcases h with h | h
    · omega
    · exact hS h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
  have hNt : N = r + Q * g.t0 + Q * t := by rw [← hdiv, ht]; ring
  obtain ⟨A', hA'⟩ := Nat.dvd_of_mod_eq_zero hAe
  obtain ⟨B', hB'⟩ := Nat.dvd_of_mod_eq_zero hBe
  obtain ⟨i', hi'⟩ := Nat.dvd_of_mod_eq_zero hie
  have hAd : g.n.A / g.e = A' := by rw [hA']; exact Nat.mul_div_cancel_left _ he0
  have hBd : g.n.B / g.e = B' := by rw [hB']; exact Nat.mul_div_cancel_left _ he0
  have hid : g.i / g.e = i' := by rw [hi']; exact Nat.mul_div_cancel_left _ he0
  rw [hAd, hBd, hid] at hall
  rw [hAd, hBd, hid] at hhit
  rw [hAd] at haA
  rw [hBd] at haB hB1
  rw [hBd] at hp
  rw [hid] at hi1 hi4
  obtain ⟨n', hn'⟩ : ∃ n', n' = A' + B' * t := ⟨_, rfl⟩
  have hn : g.n.eval t = g.e * n' := by
    simp only [Aff.eval]; rw [hA', hB', hn']; ring
  have hn'1 : 1 ≤ n' := by
    rcases Nat.eq_zero_or_pos A' with h | h
    · rw [h] at hA'; omega
    · omega
  -- `p n' ≤ q N`
  have han : g.p * n' ≤ g.q * N := by
    rw [hn', hNt]
    calc g.p * (A' + B' * t) = g.p * A' + g.p * B' * t := by ring
      _ ≤ g.q * (r + Q * g.t0) + g.q * Q * t := Nat.add_le_add haA (Nat.mul_le_mul_right t haB)
      _ = _ := by ring
  have hlt : n' < N := by
    by_contra hcon
    have h1 : g.q * N ≤ g.q * n' := Nat.mul_le_mul_left _ (by omega)
    have h2 : (g.q + 1) * n' ≤ g.p * n' := Nat.mul_le_mul_right _ hpq
    rw [Nat.add_mul] at h2
    omega
  have hnx : n' ∉ exc i' := by
    intro hx
    have hsub : n' - A' = B' * t := by omega
    rcases hhit n' hx with h | h | h
    · omega
    · rw [hsub, Nat.mul_mod_right, Nat.beq_refl] at h
      exact absurd h (by decide)
    · rw [hsub, Nat.mul_div_cancel_left _ hB1, ← ht, hdiv] at h
      exact hS h
  obtain ⟨L, hL, hlen⟩ := IH n' hlt hn'1 i' hi1 hi4 hnx
  rw [isTiling_iff] at hL
  have hL2 := (hL.scale he0).shift (g.hx.eval t) (g.hy.eval t)
  have hhole : (⟨g.hx.eval t, g.hy.eval t, g.e * n', g.e * (n' + i')⟩ : Rect) = g.hole.eval t := by
    simp only [Gadget.hole, ARect.eval, Aff.eval_addC, hn]
    rw [Nat.mul_add, ← hi']
  rw [hhole] at hL2
  have hpart' := apartOK_spec hpart t
  have hW : (⟨r + Q * g.t0, Q⟩ : Aff).eval t = N := by rw [hNt]; rfl
  have hH : (⟨r + Q * g.t0 + j, Q⟩ : Aff).eval t = N + j := by
    rw [hNt]; simp only [Aff.eval]; ring
  rw [hW, hH] at hpart'
  have hmap : (g.squares.map ASquare.toARect).map (fun p => p.eval t)
      = (g.squares.map fun q => q.eval t).map Square.toRect := by
    rw [List.map_map, List.map_map]; rfl
  rw [List.map_cons, hmap] at hpart'
  have hfill := fill_hole (S := g.squares.map fun q => q.eval t) (by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have := hsq q' hq'
    simp only [ASquare.eval, Aff.eval]
    omega) hpart' hL2
  refine ⟨_, (isTiling_iff _ _ _).2 hfill, ?_⟩
  have hres : n' % Q = (A' + B' * (t % g.per)) % Q := by
    rw [hn']; exact residue_periodic hp t
  have hi := allBelow_spec hall (t % g.per) (Nat.mod_lt _ hper)
  rw [← hres] at hi
  have := step_bound (N := N) hn'1 (by omega : 1 ≤ g.p) hq han hm hi hlen
  rw [hr]
  simpa using this

/-- A checked state settles every `N` of its class that is not exceptional. -/
theorem stateOK_spec {j r N : ℕ} {it : List Item} {mv : Move} (hj : 1 ≤ j) (hj4 : j ≤ 4) (hN : 1 ≤ N)
    (hr : N % Q = r) (hx : N ∉ exc j) (ok : stateOK j r it mv = true) (IH : Hyp N) : Good N j := by
  simp only [stateOK, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨h1, h2⟩ := ok
  by_cases hS : N ∈ it.map Item.N
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS
    exact itemOK_spec (h1 c hc) hx
  · cases mv with
    | homot e m => exact homotOK_spec hj hj4 hN hr h2 hS IH
    | gadget g => exact gadgetOK_spec hN hr h2 hS IH

/-- Table of states for the gap `j`: row `i` treats the residue `r + i`. -/
def statesOK (j : ℕ) : ℕ → List (List Item × Move) → Bool
  | _, [] => true
  | r, (it, mv) :: l => stateOK j r it mv && statesOK j (r + 1) l

theorem statesOK_spec {j : ℕ} {l : List (List Item × Move)} : ∀ {r₁ : ℕ}, statesOK j r₁ l = true →
    ∀ r, r₁ ≤ r → r < r₁ + l.length → ∃ it mv, stateOK j r it mv = true := by
  induction l with
  | nil => intro r₁ _ r h1 h2; simp at h2; omega
  | cons c l ih =>
    intro r₁ hok r h1 h2
    obtain ⟨it, mv⟩ := c
    simp only [statesOK, Bool.and_eq_true] at hok
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨it, mv, hok.1⟩
    · rw [List.length_cons] at h2
      exact ih hok.2 r hlt (by omega)

end Perkins
