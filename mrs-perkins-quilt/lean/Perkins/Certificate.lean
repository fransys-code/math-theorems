module

public import Perkins.Tiling
public import Perkins.Data.Phi

/-!
# Boolean checkers for the certificate, and their correctness

* `moveOK j r mv`: the move `mv` (division or gadget) is correct for all `N ≡ r [MOD Q]`, `N ≥ N0`.
* `baseOK m N j S`: `S` is an explicit tiling of `N × (N+j)` that satisfies the bound.

Everything is computed in `ℕ`. The potential is stored multiplied by `D = 10⁶`, and `log₂ f` is bounded
below by `m / K` where `2 ^ m ≤ f ^ K`. A "gadget" is what `PROOF.md` calls a tile: squares and one hole.
-/

@[expose] public section

namespace Perkins

def Q : ℕ := 144
def N0 : ℕ := 297
def K : ℕ := 1024
def D : ℕ := 1000000

/-- What is proved by induction: a tiling of `N × (N+j)` with at most
`9/5 · log₂ N + Φ(j, N mod Q) + 4` squares. -/
def Good (N j : ℕ) : Prop :=
  ∃ L : List Square, IsTiling N (N + j) L ∧
    (L.length : ℝ) ≤ 9 / 5 * Real.logb 2 N + (phi j (N % Q) : ℝ) / D + 4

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

/-! ## Arithmetic of the bound -/

/-- `k + φ'/D ≤ (9/5)·(m/K) + φ/D`, without denominators. -/
def ineqOK (k φ φ' m : ℕ) : Bool := Nat.ble (5 * K * (D * k + φ')) (9 * D * m + 5 * K * φ)

theorem ineqOK_spec {k φ φ' m : ℕ} (hi : ineqOK k φ φ' m = true) :
    (k : ℝ) + (φ' : ℝ) / D ≤ 9 / 5 * ((m : ℝ) / K) + (φ : ℝ) / D := by
  have h1 : 5 * K * (D * k + φ') ≤ 9 * D * m + 5 * K * φ := Nat.le_of_ble_eq_true hi
  have h2 : ((5 * K * (D * k + φ') : ℕ) : ℝ) ≤ ((9 * D * m + 5 * K * φ : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  simp only [K, D] at *
  push_cast at *
  linarith

theorem log_lower {m f : ℕ} (hf : 1 ≤ f) (hm : 2 ^ m ≤ f ^ K) : (m : ℝ) / K ≤ Real.logb 2 f := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : ((2 : ℝ)) ^ m ≤ (f : ℝ) ^ K := by exact_mod_cast hm
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have hK : (0 : ℝ) < K := by norm_num [K]
  rw [div_le_iff₀ hK]
  linarith

/-- Induction step for the bound. -/
theorem step_bound {k φ φ' m l n' f N : ℕ} (hn' : 1 ≤ n') (hf : 1 ≤ f) (hmul : n' * f ≤ N)
    (hm : 2 ^ m ≤ f ^ K) (hi : ineqOK k φ φ' m = true)
    (hl : (l : ℝ) ≤ 9 / 5 * Real.logb 2 n' + (φ' : ℝ) / D + 4) :
    ((k + l : ℕ) : ℝ) ≤ 9 / 5 * Real.logb 2 N + (φ : ℝ) / D + 4 := by
  have h1 := ineqOK_spec hi
  have h2 := log_lower hf hm
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hn'' : (0 : ℝ) < n' := by exact_mod_cast hn'
  have h3 : Real.logb 2 n' + Real.logb 2 f ≤ Real.logb 2 N := by
    rw [← Real.logb_mul hn''.ne' hf'.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hmul)
  push_cast
  linarith

/-! ## Base cases: explicit tilings -/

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

/-- `m` is a lower bound for `K · log₂ N`. -/
def baseOK (m N j : ℕ) (S : List Square) : Bool :=
  tilingOK N (N + j) S && ineqOK S.length (phi j (N % Q) + 4 * D) 0 m

theorem baseOK_spec {m N j : ℕ} {S : List Square} (hN : 1 ≤ N) (hm : 2 ^ m ≤ N ^ K)
    (hS : baseOK m N j S = true) : Good N j := by
  simp only [baseOK, Bool.and_eq_true] at hS
  refine ⟨S, tilingOK_spec hS.1, ?_⟩
  have h1 := ineqOK_spec hS.2
  have h2 := log_lower hN hm
  have hD : ((phi j (N % Q) + 4 * D : ℕ) : ℝ) / D = (phi j (N % Q) : ℝ) / D + 4 := by
    push_cast
    have : (D : ℝ) ≠ 0 := by norm_num [D]
    field_simp
  rw [hD] at h1
  simp only [Nat.cast_zero, zero_div, add_zero] at h1
  linarith

/-- Table of base cases: row `i` treats `N + i`, for `j = 1, 2, 3, 4`. -/
def baseTableOK : ℕ → List (ℕ × List Square × List Square × List Square × List Square) → Bool
  | _, [] => true
  | N, (m, S1, S2, S3, S4) :: l =>
    (Nat.ble (2 ^ m) (N ^ K) && (baseOK m N 1 S1 && (baseOK m N 2 S2 && (baseOK m N 3 S3 &&
      baseOK m N 4 S4)))) && baseTableOK (N + 1) l

theorem baseTableOK_spec {l : List (ℕ × List Square × List Square × List Square × List Square)} :
    ∀ {N₁ : ℕ}, 1 ≤ N₁ → baseTableOK N₁ l = true →
    ∀ N, N₁ ≤ N → N < N₁ + l.length → ∀ j, 1 ≤ j → j ≤ 4 → Good N j := by
  induction l with
  | nil => intro N₁ _ _ N h1 h2; simp at h2; omega
  | cons c l ih =>
    intro N₁ hN₁ hok N h1 h2 j hj hj4
    obtain ⟨m, S1, S2, S3, S4⟩ := c
    simp only [baseTableOK, Bool.and_eq_true, Nat.ble_eq] at hok
    obtain ⟨⟨hm, b1, b2, b3, b4⟩, hl⟩ := hok
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact baseOK_spec hN₁ hm b1
      · exact baseOK_spec hN₁ hm b2
      · exact baseOK_spec hN₁ hm b3
      · exact baseOK_spec hN₁ hm b4
    · rw [List.length_cons] at h2
      exact ih (by omega) hl N hlt (by omega) j hj hj4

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
corner `(hx, hy)`, width `n` and height `n + i`. One then uses `e ∣ n`, `e ∣ i`. The integer `a` satisfies
`a * n ≤ N`, `per` is a period in `t` of `(n / e) mod Q`, and `2 ^ m ≤ (a * e) ^ K`. -/
structure Gadget where
  t0 : ℕ
  squares : List ASquare
  hx : Aff
  hy : Aff
  n : Aff
  i : ℕ
  a : ℕ
  e : ℕ
  per : ℕ
  m : ℕ

def Gadget.hole (g : Gadget) : ARect := ⟨g.hx, g.hy, g.n, g.n.addC g.i⟩

/-- A move: division by `e` (with `2 ^ m ≤ e ^ K`), or a gadget. -/
inductive Move where
  | homot (e m : ℕ)
  | gadget (g : Gadget)

def homotOK (j r e m : ℕ) : Bool :=
  Nat.ble 2 e && (Nat.beq (j % e) 0 && (Nat.beq (r % e) 0 && (Nat.beq (Q % e) 0 &&
  (Nat.ble (2 ^ m) (e ^ K) &&
  allBelow (fun u => ineqOK 0 (phi j r) (phi (j / e) ((r / e + Q / e * u) % Q)) m) e))))

def gadgetOK (j r : ℕ) (g : Gadget) : Bool :=
  Nat.ble 1 g.e && (Nat.ble 2 g.a && (Nat.ble 1 g.per && (Nat.ble 1 g.n.A &&
  (Nat.beq (g.n.A % g.e) 0 && (Nat.beq (g.n.B % g.e) 0 && (Nat.beq (g.i % g.e) 0 &&
  (Nat.ble 1 (g.i / g.e) && (Nat.ble (g.i / g.e) 4 &&
  (Nat.ble (r + Q * g.t0 + 1) (N0 + Q) &&
  (Nat.ble (g.a * g.n.A) (r + Q * g.t0) && (Nat.ble (g.a * g.n.B) Q &&
  (g.squares.all (fun q => Nat.ble 1 q.s.A) &&
  (apartOK ⟨r + Q * g.t0, Q⟩ ⟨r + Q * g.t0 + j, Q⟩ (g.hole :: g.squares.map ASquare.toARect) &&
  (Nat.ble (2 ^ g.m) ((g.a * g.e) ^ K) &&
  (Nat.beq (g.n.B / g.e * g.per % Q) 0 &&
  allBelow (fun u => ineqOK g.squares.length (phi j r)
    (phi (g.i / g.e) ((g.n.A / g.e + g.n.B / g.e * u) % Q)) g.m) g.per)))))))))))))))

def moveOK (j r : ℕ) : Move → Bool
  | .homot e m => homotOK j r e m
  | .gadget g => gadgetOK j r g

/-- Periodicity: only `t mod per` matters. -/
theorem residue_periodic {A B p M : ℕ} (hp : B * p % M = 0) (t : ℕ) :
    (A + B * t) % M = (A + B * (t % p)) % M := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hp
  have : A + B * t = A + B * (t % p) + M * (c * (t / p)) := by
    conv_lhs => rw [← Nat.mod_add_div t p]
    calc A + B * (t % p + p * (t / p)) = A + B * (t % p) + (B * p) * (t / p) := by ring
      _ = _ := by rw [hc]; ring
  rw [this, Nat.add_mul_mod_self_left]

theorem homotOK_spec {j r e m N : ℕ} (hj : 1 ≤ j) (hj4 : j ≤ 4) (hN : 1 ≤ N) (hr : N % Q = r)
    (ok : homotOK j r e m = true)
    (IH : ∀ N' < N, 1 ≤ N' → ∀ j', 1 ≤ j' → j' ≤ 4 → Good N' j') : Good N j := by
  simp only [homotOK, Bool.and_eq_true, Nat.ble_eq, beq_iff] at ok
  obtain ⟨he, hje, hre, hQe, hm, hall⟩ := ok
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
  obtain ⟨L, hL, hlen⟩ := IH n' hlt hn'1 j' hj'1 hj'4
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
    have := step_bound (N := N) hn'1 (by omega : 1 ≤ e) (by rw [mul_comm, ← hNeq]) hm hi hlen
    rw [hr, List.length_map]
    simpa using this

theorem gadgetOK_spec {j r N : ℕ} {g : Gadget} (hN : N0 ≤ N) (hr : N % Q = r)
    (ok : gadgetOK j r g = true)
    (IH : ∀ N' < N, 1 ≤ N' → ∀ j', 1 ≤ j' → j' ≤ 4 → Good N' j') : Good N j := by
  simp only [gadgetOK, Bool.and_eq_true, Nat.ble_eq, beq_iff, List.all_eq_true] at ok
  obtain ⟨he, ha, hper, hnA, hAe, hBe, hie, hi1, hi4, ht0, haA, haB, hsq, hpart, hm, hp, hall⟩ := ok
  have he0 : 0 < g.e := he
  -- the parameter `t`
  have hdiv := Nat.mod_add_div N Q
  rw [hr] at hdiv
  have hge : g.t0 ≤ N / Q := by
    by_contra hcon
    have h1 : N / Q + 1 ≤ g.t0 := by omega
    have h2 : Q * (N / Q + 1) ≤ Q * g.t0 := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add] at h2
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
  have hNt : N = r + Q * g.t0 + Q * t := by rw [← hdiv, ht]; ring
  obtain ⟨A', hA'⟩ := Nat.dvd_of_mod_eq_zero hAe
  obtain ⟨B', hB'⟩ := Nat.dvd_of_mod_eq_zero hBe
  obtain ⟨i', hi'⟩ := Nat.dvd_of_mod_eq_zero hie
  have hAd : g.n.A / g.e = A' := by rw [hA']; exact Nat.mul_div_cancel_left _ he0
  have hBd : g.n.B / g.e = B' := by rw [hB']; exact Nat.mul_div_cancel_left _ he0
  have hid : g.i / g.e = i' := by rw [hi']; exact Nat.mul_div_cancel_left _ he0
  rw [hAd, hBd, hid] at hall
  rw [hBd] at hp
  rw [hid] at hi1 hi4
  obtain ⟨n', hn'⟩ : ∃ n', n' = A' + B' * t := ⟨_, rfl⟩
  have hn : g.n.eval t = g.e * n' := by
    simp only [Aff.eval]; rw [hA', hB', hn']; ring
  have hn'1 : 1 ≤ n' := by
    rcases Nat.eq_zero_or_pos A' with h | h
    · rw [h] at hA'; omega
    · omega
  -- `a n ≤ N`
  have han : g.a * (g.e * n') ≤ N := by
    rw [← hn, hNt]; simp only [Aff.eval]
    calc g.a * (g.n.A + g.n.B * t) = g.a * g.n.A + g.a * g.n.B * t := by ring
      _ ≤ _ := Nat.add_le_add haA (Nat.mul_le_mul_right t haB)
  have hlt : n' < N := by
    have h1 : n' ≤ g.e * n' := Nat.le_mul_of_pos_left _ he0
    have h2 : 2 * (g.e * n') ≤ g.a * (g.e * n') := Nat.mul_le_mul_right _ ha
    omega
  obtain ⟨L, hL, hlen⟩ := IH n' hlt hn'1 i' hi1 hi4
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
  have hae : 1 ≤ g.a * g.e := Nat.mul_pos (by omega) he0
  have := step_bound (N := N) hn'1 hae (by rw [← mul_assoc, mul_comm] at han; exact han) hm hi hlen
  rw [hr]
  simpa using this

theorem moveOK_spec {j r N : ℕ} {mv : Move} (hj : 1 ≤ j) (hj4 : j ≤ 4) (hN : N0 ≤ N) (hr : N % Q = r)
    (ok : moveOK j r mv = true)
    (IH : ∀ N' < N, 1 ≤ N' → ∀ j', 1 ≤ j' → j' ≤ 4 → Good N' j') : Good N j := by
  cases mv with
  | homot e m => exact homotOK_spec hj hj4 (by simp only [N0] at hN; omega) hr ok IH
  | gadget g => exact gadgetOK_spec hN hr ok IH

/-- Table of moves for the gap `j`: move `i` treats the residue `r + i`. -/
def movesOK (j : ℕ) : ℕ → List Move → Bool
  | _, [] => true
  | r, mv :: l => moveOK j r mv && movesOK j (r + 1) l

theorem movesOK_spec {j : ℕ} {l : List Move} : ∀ {r₁ : ℕ}, movesOK j r₁ l = true →
    ∀ r, r₁ ≤ r → r < r₁ + l.length → ∃ mv, moveOK j r mv = true := by
  induction l with
  | nil => intro r₁ _ r h1 h2; simp at h2; omega
  | cons mv l ih =>
    intro r₁ hok r h1 h2
    simp only [movesOK, Bool.and_eq_true] at hok
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨mv, hok.1⟩
    · rw [List.length_cons] at h2
      exact ih hok.2 r hlt (by omega)

end Perkins
