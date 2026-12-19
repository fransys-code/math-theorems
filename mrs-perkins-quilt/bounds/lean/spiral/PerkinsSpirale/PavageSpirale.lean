import PerkinsSpirale.Spirale

open Finset

namespace Perkins

/-! ## 4. Listes de carrés -/

theorem cnt_append (L L' : List Square) (a b : ℕ) : cnt (L ++ L') a b = cnt L a b + cnt L' a b := by
  simp [cnt, List.countP_append]

theorem cnt_flat (f : ℕ → List Square) (a b : ℕ) (k : ℕ) :
    cnt ((List.range k).flatMap f) a b = ∑ i ∈ range k, cnt (f i) a b := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => rw [List.range_succ, List.flatMap_append, cnt_append, ih, sum_range_succ]; simp

theorem length_flat (f : ℕ → List Square) (g : ℕ → ℕ) (k : ℕ) (h : ∀ i < k, (f i).length ≤ g i) :
    ((List.range k).flatMap f).length ≤ ∑ i ∈ range k, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, sum_range_succ]
    have := ih fun i hi => h i (by omega)
    have := h k (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

/-- Le rectangle (vide, ou homothétique de `u × q`) de coins `(p, r)` et `(p + u e, r + q e)`, pavé par `T`. -/
def bloc (T : List Square) (p p' r r' e : ℤ) : List Square :=
  if e = 0 then [] else
    (T.map (Square.scale e.natAbs)).map (Square.shift (min p p').toNat (min r r').toNat)

theorem bloc_length (T : List Square) (p p' r r' e : ℤ) : (bloc T p p' r r' e).length ≤ T.length := by
  unfold bloc; split_ifs <;> simp

theorem bloc_mult_nonneg {u q : ℕ} {p p' r r' e : ℤ} (hp : p' - p = u * e) (hr : r' - r = q * e) (X Y : ℤ) :
    0 ≤ mul2 X Y p p' r r' := by
  apply mul2_nonneg
  rcases le_total 0 e with h | h
  · left
    have h1 : (0 : ℤ) ≤ u * e := by positivity
    have h2 : (0 : ℤ) ≤ q * e := by positivity
    constructor <;> linarith
  · right
    have h1 : (u : ℤ) * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    have h2 : (q : ℤ) * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    constructor <;> linarith

/-- Un bloc dont la multiplicité est majorée par celle de `[0,W) × [0,H)` est un vrai pavage. -/
theorem bloc_spec {T : List Square} {u q : ℕ} (hu : 0 < u) (hq : 0 < q) (hT : IsTiling u q T)
    {p p' r r' e W H : ℤ} (hp : p' - p = u * e) (hr : r' - r = q * e)
    (hle : ∀ X Y, mul2 X Y p p' r r' ≤ mul2 X Y 0 W 0 H) (hW : 0 < W) (hH : 0 < H) :
    (∀ s ∈ bloc T p p' r r' e, 0 < s.side) ∧
      ∀ a b : ℕ, (cnt (bloc T p p' r r' e) a b : ℤ) = mul2 a b p p' r r' := by
  unfold bloc
  split_ifs with he
  · subst he
    have h1 : p' = p := by linarith
    have h2 : r' = r := by linarith
    subst h1; subst h2
    exact ⟨by simp, fun a b => by simp [cnt, mul2]⟩
  · have hd : 0 < e.natAbs := Int.natAbs_pos.2 he
    have hU : 0 < u * e.natAbs := Nat.mul_pos hu hd
    have hQ : 0 < q * e.natAbs := Nat.mul_pos hq hd
    have hcas : (p' = p + ↑(u * e.natAbs) ∧ r' = r + ↑(q * e.natAbs)) ∨
        (p = p' + ↑(u * e.natAbs) ∧ r = r' + ↑(q * e.natAbs)) := by
      push_cast
      rcases le_total 0 e with h | h
      · left; rw [abs_of_nonneg h]; constructor <;> linarith
      · right; rw [abs_of_nonpos h]; constructor <;> linarith
    have h3 := hle (min p p') (min r r')
    have hpos : 0 ≤ min p p' ∧ 0 ≤ min r r' := by
      generalize u * e.natAbs = U at *
      generalize q * e.natAbs = Q at *
      unfold mul2 ind at h3
      split_ifs at h3 <;> omega
    have ht := (((isTiling_iff u q T).1 hT).scale hd).shift (min p p').toNat (min r r').toNat
    rw [Nat.mul_comm _ u, Nat.mul_comm _ q] at ht
    refine ⟨ht.1, fun a b => ?_⟩
    rw [ht.2]
    generalize u * e.natAbs = U at *
    generalize q * e.natAbs = Q at *
    simp only [Rect.Contains, mul2, ind]
    split_ifs <;> push_cast <;> omega

theorem unit_tiling : IsTiling 1 1 [⟨0, 0, 1⟩] := by
  refine ⟨by simp, fun a ha b hb => ?_⟩
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  decide

/-- **Théorème du pavage (version entière).** -/
theorem spirale_tiling (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) (v c e : ℕ → ℤ) (u q : ℕ → ℕ)
    (T : ℕ → List Square)
    (hu : ∀ j, 1 ≤ j → j < n → 0 < u j) (hq : ∀ j, 1 ≤ j → j < n → 0 < q j)
    (hT : ∀ j, 1 ≤ j → j < n → IsTiling (u j) (q j) (T j))
    (hv : ∀ j, 1 ≤ j → j < n → v j = q j * e j) (hc : ∀ j, 1 ≤ j → j < n → c j = u j * e j)
    (hK : ∀ i, 1 ≤ i → i ≤ m → Kirchhoff n m v c i)
    (W H : ℕ) (hW0 : 0 < W) (hH0 : 0 < H) (hW : ∑ j ∈ range (n - 1), c (j + 1) = W) (hH : v 0 = H) :
    ∃ L, IsTiling W H L ∧ L.length ≤ m + (m + 1 - n) + ∑ j ∈ range (n - 1), (T (j + 1)).length := by
  have hWw : dw n m v c (n - 1) = W := by
    rw [← hW, dw]
    exact sum_congr rfl fun i hi => by rw [dg, ite_eq_left (by simp only [mem_range] at hi; omega)]
  let w := dw n m v c
  let U : List Square := [⟨0, 0, 1⟩]
  let A : ℕ → List Square := fun i => bloc U (w i) (w (i + n)) (v (i + 1)) (v i) (v i - v (i + 1))
  let B : ℕ → List Square := fun i => bloc U (w (i + n)) (w (i + n - 1)) (v (i + n)) (v i) (v i - v (i + n))
  let C : ℕ → List Square := fun j => bloc (T (j + 1)) (w j) (w (j + 1)) 0 (v (j + 1)) (e (j + 1))
  have hsum := somme_mult n m hn hm v c
  rw [hWw, hH] at hsum
  have a1 : ∀ i ∈ range m, w (i + n) - w i = ((1 : ℕ) : ℤ) * (v i - v (i + 1)) := fun i hi => by
    rw [Nat.cast_one, one_mul]; exact dw_h n m hn hm v c hK i (mem_range.1 hi)
  have a2 : ∀ i, v i - v (i + 1) = ((1 : ℕ) : ℤ) * (v i - v (i + 1)) := fun i => by simp
  have b1 : ∀ i ∈ range (m + 1 - n), w (i + n - 1) - w (i + n) = ((1 : ℕ) : ℤ) * (v i - v (i + n)) :=
    fun i hi => by
      rw [Nat.cast_one, one_mul]; exact dw_r n m hn v c i (by simp only [mem_range] at hi; omega)
  have b2 : ∀ i, v i - v (i + n) = ((1 : ℕ) : ℤ) * (v i - v (i + n)) := fun i => by simp
  have c1 : ∀ j ∈ range (n - 1), w (j + 1) - w j = (u (j + 1) : ℤ) * e (j + 1) := fun j hj => by
    have : j + 1 < n := by simp only [mem_range] at hj; omega
    rw [← hc _ (by omega) this]; exact dw_s n m v c j this
  have c2 : ∀ j ∈ range (n - 1), v (j + 1) - 0 = (q (j + 1) : ℤ) * e (j + 1) := fun j hj => by
    rw [sub_zero]; exact hv _ (by omega) (by simp only [mem_range] at hj; omega)
  have nA : ∀ X Y, ∀ i ∈ range m, 0 ≤ mul2 X Y (w i) (w (i + n)) (v (i + 1)) (v i) :=
    fun X Y i hi => bloc_mult_nonneg (a1 i hi) (a2 i) X Y
  have nB : ∀ X Y, ∀ i ∈ range (m + 1 - n), 0 ≤ mul2 X Y (w (i + n)) (w (i + n - 1)) (v (i + n)) (v i) :=
    fun X Y i hi => bloc_mult_nonneg (b1 i hi) (b2 i) X Y
  have nC : ∀ X Y, ∀ j ∈ range (n - 1), 0 ≤ mul2 X Y (w j) (w (j + 1)) 0 (v (j + 1)) :=
    fun X Y j hj => bloc_mult_nonneg (c1 j hj) (c2 j hj) X Y
  have hW' : (0 : ℤ) < W := by exact_mod_cast hW0
  have hH' : (0 : ℤ) < H := by exact_mod_cast hH0
  have sA : ∀ i ∈ range m, (∀ s ∈ A i, 0 < s.side) ∧
      ∀ a b : ℕ, (cnt (A i) a b : ℤ) = mul2 a b (w i) (w (i + n)) (v (i + 1)) (v i) := fun i hi =>
    bloc_spec one_pos one_pos unit_tiling (a1 i hi) (a2 i) (fun X Y => by
      rw [← hsum X Y]
      have := single_le_sum (nA X Y) hi
      have := sum_nonneg (nB X Y)
      have := sum_nonneg (nC X Y)
      simp only [w] at *
      linarith) hW' hH'
  have sB : ∀ i ∈ range (m + 1 - n), (∀ s ∈ B i, 0 < s.side) ∧
      ∀ a b : ℕ, (cnt (B i) a b : ℤ) = mul2 a b (w (i + n)) (w (i + n - 1)) (v (i + n)) (v i) := fun i hi =>
    bloc_spec one_pos one_pos unit_tiling (b1 i hi) (b2 i) (fun X Y => by
      rw [← hsum X Y]
      have := sum_nonneg (nA X Y)
      have := single_le_sum (nB X Y) hi
      have := sum_nonneg (nC X Y)
      simp only [w] at *
      linarith) hW' hH'
  have sC : ∀ j ∈ range (n - 1), (∀ s ∈ C j, 0 < s.side) ∧
      ∀ a b : ℕ, (cnt (C j) a b : ℤ) = mul2 a b (w j) (w (j + 1)) 0 (v (j + 1)) := fun j hj => by
    have hj' : j + 1 < n := by simp only [mem_range] at hj; omega
    exact bloc_spec (hu _ (by omega) hj') (hq _ (by omega) hj') (hT _ (by omega) hj')
      (c1 j hj) (c2 j hj) (fun X Y => by
        rw [← hsum X Y]
        have := sum_nonneg (nA X Y)
        have := sum_nonneg (nB X Y)
        have := single_le_sum (nC X Y) hj
        simp only [w] at *
        linarith) hW' hH'
  refine ⟨(List.range m).flatMap A ++ (List.range (m + 1 - n)).flatMap B ++ (List.range (n - 1)).flatMap C,
    (isTiling_iff _ _ _).2 ⟨?_, fun a b => ?_⟩, ?_⟩
  · intro s hs
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hs
    rcases hs with (⟨i, hi, hs⟩ | ⟨i, hi, hs⟩) | ⟨i, hi, hs⟩
    · exact (sA i (mem_range.2 hi)).1 s hs
    · exact (sB i (mem_range.2 hi)).1 s hs
    · exact (sC i (mem_range.2 hi)).1 s hs
  · rw [cnt_append, cnt_append, cnt_flat, cnt_flat, cnt_flat]
    have h := hsum a b
    rw [← sum_congr rfl fun i hi => (sA i hi).2 a b, ← sum_congr rfl fun i hi => (sB i hi).2 a b,
      ← sum_congr rfl fun i hi => (sC i hi).2 a b] at h
    zify
    rw [h]
    simp only [mul2, ind, Rect.Contains]
    split_ifs <;> omega
  · rw [List.length_append, List.length_append]
    have h1 := length_flat A (fun _ => 1) m fun i _ => bloc_length _ _ _ _ _ _
    have h2 := length_flat B (fun _ => 1) (m + 1 - n) fun i _ => bloc_length _ _ _ _ _ _
    have h3 := length_flat C (fun j => (T (j + 1)).length) (n - 1) fun i _ => bloc_length _ _ _ _ _ _
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h1 h2
    omega

/-! ## 5. Normalisation par le pgcd -/

theorem eq_of_countP_one {α : Type*} (p : α → Bool) : ∀ {L : List α} {a b : α}, L.countP p = 1 →
    a ∈ L → b ∈ L → p a = true → p b = true → a = b
  | [], _, _, _, h, _, _, _ => by simp at h
  | x :: L, a, b, h, ha, hb, pa, pb => by
    have key : ∀ y ∈ L, p y = true → 0 < L.countP p := fun y hy py => List.countP_pos_iff.2 ⟨y, hy, py⟩
    rw [List.countP_cons] at h
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · have := key b hb' pb; subst ha'; simp only [pa, ite_true] at h; omega
    · have := key a ha' pa; subst hb'; simp only [pb, ite_true] at h; omega
    · have := key a ha' pa
      exact eq_of_countP_one p (by split_ifs at h <;> omega) ha' hb' pa pb

theorem B_sideGcd_dvd {L : List Square} {q : Square} (h : q ∈ L) : sideGcd L ∣ q.side := by
  induction L with
  | nil => simp at h
  | cons r L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih h)

theorem B_dvd_sideGcd {L : List Square} {d : ℕ} (h : ∀ q ∈ L, d ∣ q.side) : d ∣ sideGcd L := by
  induction L with
  | nil => exact dvd_zero d
  | cons r L ih => exact Nat.dvd_gcd (h r (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- Si `g` divise tous les côtés, il divise les abscisses et la largeur. -/
theorem dvd_abscisses {W H g : ℕ} {L : List Square} (hL : IsTiling W H L) (hH : 0 < H)
    (hg : ∀ q ∈ L, g ∣ q.side) : (∀ q ∈ L, g ∣ q.x) ∧ g ∣ W := by
  have ex : ∀ a < W, ∀ b < H, ∃ q ∈ L, q.Contains a b := fun a ha b hb => by
    have h : 0 < L.countP (fun q => decide (q.Contains a b)) := by rw [hL.2 a ha b hb]; exact one_pos
    obtain ⟨q, hq, h⟩ := List.countP_pos_iff.1 h
    exact ⟨q, hq, by simpa using h⟩
  have hx : ∀ k, ∀ q ∈ L, q.x = k → g ∣ q.x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro q hq hk
      rcases Nat.eq_zero_or_pos q.x with h0 | hpos
      · rw [h0]; exact dvd_zero g
      · obtain ⟨hs, h1, h2⟩ := hL.1 q hq
        obtain ⟨r, hr, r1, r2, r3, r4⟩ := ex (q.x - 1) (by omega) q.y (by omega)
        have hend : r.x + r.side = q.x := by
          by_contra hne
          have : r = q := eq_of_countP_one _ (hL.2 q.x (by omega) q.y (by omega)) hr hq
            (by simp only [Square.Contains, decide_eq_true_eq]; omega)
            (by simp only [Square.Contains, decide_eq_true_eq]; omega)
          subst this; omega
        have hrs := hg r hr
        rw [← hend]
        exact dvd_add (ih r.x (by have := (hL.1 r hr).1; omega) r hr rfl) hrs
  refine ⟨fun q hq => hx _ q hq rfl, ?_⟩
  rcases Nat.eq_zero_or_pos W with h0 | hpos
  · rw [h0]; exact dvd_zero g
  · obtain ⟨r, hr, r1, r2, -, -⟩ := ex (W - 1) (by omega) 0 hH
    have := (hL.1 r hr).2.1
    have : W = r.x + r.side := by omega
    rw [this]
    exact dvd_add (hx _ r hr rfl) (hg r hr)

theorem isTiling_swap {W H : ℕ} {L : List Square} (hL : IsTiling W H L) :
    IsTiling H W (L.map Square.swap) := (isTiling_iff _ _ _).2 ((isTiling_iff _ _ _).1 hL).swap

/-- Tout pavage d'un rectangle non vide est l'homothétique d'un pavage de pgcd `1`. -/
theorem normalise {W H : ℕ} {L : List Square} (hW : 0 < W) (hH : 0 < H) (hL : IsTiling W H L) :
    ∃ g W' H' L', 0 < g ∧ W = g * W' ∧ H = g * H' ∧ IsTiling W' H' L' ∧ sideGcd L' = 1 ∧
      L'.length = L.length := by
  set g := sideGcd L with hgdef
  have hg : ∀ q ∈ L, g ∣ q.side := fun q hq => B_sideGcd_dvd hq
  obtain ⟨hx, W', rfl⟩ := dvd_abscisses hL hH hg
  obtain ⟨hy, H', rfl⟩ := dvd_abscisses (isTiling_swap hL) hW (g := g) (by
    intro q hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq; exact hg r hr)
  have hy' : ∀ q ∈ L, g ∣ q.y := fun q hq => hy _ (List.mem_map_of_mem hq)
  have g0 : 0 < g := Nat.pos_of_mul_pos_right hW
  let D : Square → Square := fun q => ⟨q.x / g, q.y / g, q.side / g⟩
  have hD : ∀ q ∈ L, Square.scale g (D q) = q := fun q hq => by
    obtain ⟨x, y, s⟩ := q
    simp only [Square.scale, D, Nat.mul_div_cancel' (hx _ hq), Nat.mul_div_cancel' (hy' _ hq),
      Nat.mul_div_cancel' (hg _ hq)]
  have hLD : (L.map D).map (Square.scale g) = L := by
    rw [List.map_map]; exact (List.map_congr_left hD).trans (List.map_id L)
  refine ⟨g, W', H', L.map D, g0, rfl, rfl, ⟨?_, fun a ha b hb => ?_⟩, ?_, by simp⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    have h := hL.1 q hq
    rw [← hD q hq] at h
    simp only [Square.scale, ← Nat.mul_add] at h
    exact ⟨Nat.pos_of_mul_pos_left h.1, Nat.le_of_mul_le_mul_left h.2.1 g0,
      Nat.le_of_mul_le_mul_left h.2.2 g0⟩
  · have h := hL.2 (g * a) (Nat.mul_lt_mul_of_pos_left ha g0) (g * b) (Nat.mul_lt_mul_of_pos_left hb g0)
    rw [← hLD, List.countP_map] at h
    rw [← h]
    apply List.countP_congr
    intro q _
    simp only [Function.comp, Square.Contains, Square.scale, decide_eq_true_eq, ← Nat.mul_add,
      Nat.mul_le_mul_left_iff g0, Nat.mul_lt_mul_left g0]
  · have h : g * sideGcd (L.map D) ∣ g * 1 := by
      rw [mul_one]
      nth_rw 2 [hgdef]
      refine B_dvd_sideGcd fun q hq => ?_
      rw [← hD q hq]
      exact Nat.mul_dvd_mul_left g (B_sideGcd_dvd (List.mem_map_of_mem hq))
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left g0 h)

/-- Forme `cB' × cA'`. -/
theorem normalise_coprime {W H A B : ℕ} {L : List Square} (hW : 0 < W) (hH : 0 < H) (hL : IsTiling W H L)
    (hAB : Nat.Coprime A B) (hr : W * A = H * B) :
    ∃ c L', 0 < c ∧ IsTiling (c * B) (c * A) L' ∧ sideGcd L' = 1 ∧ L'.length = L.length := by
  obtain ⟨g, W', H', L', g0, rfl, rfl, h1, h2, h3⟩ := normalise hW hH hL
  have hr' : W' * A = H' * B := Nat.eq_of_mul_eq_mul_left g0 (by rw [← mul_assoc, ← mul_assoc, hr])
  have hW' : 0 < W' := Nat.pos_of_mul_pos_left hW
  have hH' : 0 < H' := Nat.pos_of_mul_pos_left hH
  obtain ⟨c, rfl⟩ : B ∣ W' := hAB.symm.dvd_of_dvd_mul_right (hr' ▸ Nat.dvd_mul_left B H')
  have hB : 0 < B := Nat.pos_of_mul_pos_right hW'
  have : H' = c * A := Nat.eq_of_mul_eq_mul_right hB (by rw [← hr']; ring)
  subst this
  exact ⟨c, L', Nat.pos_of_mul_pos_left hW', by rwa [Nat.mul_comm B c] at h1, h2, h3⟩

/-! ## 6. Deux copies -/

theorem B_deux_copies {a b : ℕ} {L : List Square} (ha : 0 < a) (hb : 0 < b) (hL : IsTiling a b L)
    (hg : sideGcd L = 1) : f (a + b) ≤ 2 * L.length + 2 := by
  have h1 := (isTiling_iff _ _ _).1 hL
  have h2 := h1.shift 0 a
  have h3 := h1.swap.shift a 0
  apply Nat.sInf_le
  refine ⟨⟨0, 0, a⟩ :: ⟨a, a, b⟩ :: (L.map (Square.shift 0 a) ++ (L.map Square.swap).map (Square.shift a 0)),
    (isTiling_iff _ _ _).2 ⟨?_, fun x y => ?_⟩, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | rfl | hq | hq
    · exact ha
    · exact hb
    · exact h2.1 q hq
    · exact h3.1 q hq
  · have e : ∀ (q : Square) (M : List Square), cnt (q :: M) x y = cnt M x y + if q.Contains x y then 1 else 0 := by
      intro q M; simp [cnt, List.countP_cons]
    rw [e, e, cnt_append, h2.2, h3.2]
    simp only [Rect.Contains, Square.Contains]
    split_ifs <;> omega
  · refine Nat.dvd_one.1 ?_
    refine (B_dvd_sideGcd (L := L) fun q hq => ?_).trans (dvd_of_eq hg)
    have : Square.shift 0 a q ∈ (⟨0, 0, a⟩ :: ⟨a, a, b⟩ ::
      (L.map (Square.shift 0 a) ++ (L.map Square.swap).map (Square.shift a 0)) : List Square) := by
      simp only [List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hq)))
    have h := B_sideGcd_dvd this; exact h
  · simp only [List.length_cons, List.length_append, List.length_map]; omega

end Perkins
