import PerkinsV4.Recurrence

/-! Section 1 (deux copies), réduction au pgcd 1, remplissage des rectangles auxiliaires. -/

namespace Perkins

theorem dvd_sideGcd {L : List Square} {d : ℕ} (h : ∀ q ∈ L, d ∣ q.side) : d ∣ sideGcd L := by
  induction L with
  | nil => simp [sideGcd]
  | cons p l ih =>
    exact Nat.dvd_gcd (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- Section 1, forme existentielle. -/
theorem deux_copies {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : List Square} (hL : IsTiling a b L)
    (hg : sideGcd L = 1) :
    ∃ L', IsTiling (a + b) (a + b) L' ∧ sideGcd L' = 1 ∧ L'.length = 2 * L.length + 2 := by
  refine ⟨_, four_blocks ha hb hL, ?_, ?_⟩
  · apply Nat.eq_one_of_dvd_one
    rw [← hg]
    apply dvd_sideGcd
    intro q hq
    exact sideGcd_dvd (q := Square.shift 0 a q)
      (by simp only [List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hq))))
  · simp only [List.length_cons, List.length_append, List.length_map]; omega

/-- Section 1 : `f (a + b) ≤ 2 k + 2`. -/
theorem f_add_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {L : List Square} (hL : IsTiling a b L)
    (hg : sideGcd L = 1) : f (a + b) ≤ 2 * L.length + 2 := by
  obtain ⟨L', h1, h2, h3⟩ := deux_copies ha hb hL hg
  exact Nat.sInf_le ⟨L', h1, h2, h3⟩

theorem exists_of_cnt {L : List Square} {a b : ℕ} (h : cnt L a b = 1) : ∃ q ∈ L, q.Contains a b := by
  have : 0 < cnt L a b := by omega
  obtain ⟨q, hq, h⟩ := List.countP_pos_iff.1 this
  exact ⟨q, hq, by simpa using h⟩

/-- Si `d` divise tous les côtés d'un pavage, il divise les abscisses. -/
theorem dvd_x {W H : ℕ} {L : List Square} (hL : IsTiling W H L) {d : ℕ} (h : ∀ q ∈ L, d ∣ q.side) :
    ∀ x, ∀ q ∈ L, q.x = x → d ∣ x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rintro q hq rfl
    rcases Nat.eq_zero_or_pos q.x with h0 | h0
    · simp [h0]
    obtain ⟨s1, s2, s3⟩ := hL.1 q hq
    obtain ⟨r, hr, r1, r2, r3, r4⟩ := exists_of_cnt (hL.2 (q.x - 1) (by omega) q.y (by omega))
    have hT := (isTiling_iff W H L).1 hL
    have hend : r.x + r.side = q.x := by
      by_contra hne
      -- sinon `r` et `q` contiennent tous deux la cellule `(q.x, q.y)`
      have hr' : r.Contains q.x q.y := ⟨by omega, by omega, r3, r4⟩
      have hq' : q.Contains q.x q.y := ⟨le_rfl, by omega, le_rfl, by omega⟩
      have h1 := hL.2 q.x (by omega) q.y (by omega)
      have : q = r := by
        rw [List.countP_eq_length_filter, List.length_eq_one_iff] at h1
        obtain ⟨z, hz⟩ := h1
        have a1 : q ∈ L.filter (fun p => decide (p.Contains q.x q.y)) := by simp [hq, hq']
        have a2 : r ∈ L.filter (fun p => decide (p.Contains q.x q.y)) := by simp [hr, hr']
        rw [hz, List.mem_singleton] at a1 a2
        rw [a1, a2]
      subst this
      omega
    have := ih r.x (by have := (hL.1 r hr).1; omega) r hr rfl
    rw [← hend]
    exact Nat.dvd_add this (h r hr)

theorem IsTiling.swap {W H : ℕ} {L : List Square} (hL : IsTiling W H L) :
    IsTiling H W (L.map Square.swap) := by
  rw [isTiling_iff] at *; exact Tiles.swap hL

theorem dvd_y {W H : ℕ} {L : List Square} (hL : IsTiling W H L) {d : ℕ} (h : ∀ q ∈ L, d ∣ q.side) :
    ∀ q ∈ L, d ∣ q.y := by
  intro q hq
  refine dvd_x hL.swap (d := d) ?_ q.y q.swap (List.mem_map_of_mem hq) rfl
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  exact h r' hr'

theorem dvd_W {W H : ℕ} (hW : 0 < W) (hH : 0 < H) {L : List Square} (hL : IsTiling W H L) {d : ℕ}
    (h : ∀ q ∈ L, d ∣ q.side) : d ∣ W := by
  obtain ⟨r, hr, r1, r2, -, -⟩ := exists_of_cnt (hL.2 (W - 1) (by omega) 0 hH)
  have := hL.1 r hr
  have e : W = r.x + r.side := by omega
  rw [e]
  exact Nat.dvd_add (dvd_x hL h _ r hr rfl) (h r hr)

/-- Tout pavage entier est l'homothétique d'un pavage entier de pgcd `1`. -/
theorem primitif {W H : ℕ} (hW : 0 < W) (hH : 0 < H) {L : List Square} (hL : IsTiling W H L) :
    ∃ g W' H' L', 0 < g ∧ W = g * W' ∧ H = g * H' ∧ IsTiling W' H' L' ∧ sideGcd L' = 1 ∧
      L'.length = L.length := by
  set g := sideGcd L with hgdef
  have hd : ∀ q ∈ L, g ∣ q.side := fun q hq => sideGcd_dvd hq
  obtain ⟨q0, hq0, -⟩ := exists_of_cnt (hL.2 0 hW 0 hH)
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (hd q0 hq0) (hL.1 q0 hq0).1
  obtain ⟨W', hW'⟩ := dvd_W hW hH hL hd
  obtain ⟨H', hH'⟩ := dvd_W hH hW hL.swap (d := g) (by
    intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    exact hd r' hr')
  let red : Square → Square := fun q => ⟨q.x / g, q.y / g, q.side / g⟩
  have hred : ∀ q ∈ L, Square.scale g (red q) = q := by
    intro q hq
    simp only [Square.scale, red]
    rw [Nat.mul_div_cancel' (dvd_x hL hd _ q hq rfl), Nat.mul_div_cancel' (dvd_y hL hd q hq),
      Nat.mul_div_cancel' (hd q hq)]
  have hmap : (L.map red).map (Square.scale g) = L := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun q hq => hred q hq
  refine ⟨g, W', H', L.map red, hg, hW', hH', ?_, ?_, by simp⟩
  · have hT := (isTiling_iff W H L).1 hL
    rw [isTiling_iff]
    refine ⟨?_, fun a b => ?_⟩
    · intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact Nat.div_pos (Nat.le_of_dvd (hL.1 q' hq').1 (hd q' hq')) hg
    · have h1 : cnt L (g * a) (g * b) = cnt (L.map red) a b := by
        conv_lhs => rw [← hmap]
        unfold cnt
        rw [List.countP_map]
        apply List.countP_congr
        intro q _
        simp only [Function.comp, Square.Contains, Square.scale, decide_eq_true_eq, ← Nat.mul_add,
          Nat.mul_le_mul_left_iff hg, Nat.mul_lt_mul_left hg]
      rw [← h1, hT.2, hW', hH']
      simp only [Rect.Contains, Nat.zero_add, Nat.zero_le, true_and, Nat.mul_lt_mul_left hg]
  · have hdd : g * sideGcd (L.map red) ∣ g := by
      conv_rhs => rw [hgdef]
      apply dvd_sideGcd
      intro q hq
      have h1 : sideGcd (L.map red) ∣ q.side / g :=
        sideGcd_dvd (q := red q) (List.mem_map_of_mem hq)
      have := Nat.mul_dvd_mul_left g h1
      rwa [Nat.mul_div_cancel' (hd q hq)] at this
    have := Nat.le_of_dvd hg hdd
    have h2 : sideGcd (L.map red) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdd
      exact hg.ne' (Nat.eq_zero_of_zero_dvd hdd)
    have h3 : sideGcd (L.map red) ≤ 1 := by
      by_contra hc
      have : g * 2 ≤ g * sideGcd (L.map red) := Nat.mul_le_mul_left g (by omega)
      omega
    omega

/-- Remplissage simultané : chaque rectangle de `R` est pavé par au plus `K` carrés. -/
theorem remplir {K : ℕ} (S : List Square) (hS : ∀ q ∈ S, 0 < q.side) :
    ∀ R : List Rect, (∀ r ∈ R, ∃ L, Tiles r L ∧ L.length ≤ K) →
    ∃ L : List Square, (∀ q ∈ L, 0 < q.side) ∧
      (∀ a b, cnt L a b = cnt S a b + rcnt R a b) ∧ L.length ≤ S.length + R.length * K
  | [], _ => ⟨S, hS, by simp [rcnt], by simp⟩
  | r :: R, h => by
    obtain ⟨L, h1, h2, h3⟩ := remplir S hS R fun r' hr' => h r' (by simp [hr'])
    obtain ⟨L', hL', hlen⟩ := h r (by simp)
    refine ⟨L' ++ L, ?_, fun a b => ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hL'.1 q hq
      · exact h1 q hq
    · have e1 : cnt (L' ++ L) a b = cnt L' a b + cnt L a b := by simp [cnt, List.countP_append]
      rw [e1, hL'.2, h2]
      simp only [rcnt, List.countP_cons, decide_eq_true_eq]
      omega
    · simp only [List.length_append, List.length_cons]
      nlinarith

/-- Un pavage `m × (m+1)` pave tout rectangle de largeur `d (m+1)` et de hauteur `d m`. -/
theorem paver_rect {m d : ℕ} (hd : 0 < d) {L : List Square} (hL : IsTiling m (m + 1) L) (r : Rect)
    (hw : r.w = d * (m + 1)) (hh : r.h = d * m) : ∃ L', Tiles r L' ∧ L'.length = L.length := by
  obtain ⟨x, y, w, h⟩ := r
  simp only at hw hh
  subst hw hh
  have h1 := (((isTiling_iff _ _ _).1 hL).swap.scale hd).shift x y
  exact ⟨_, h1, by simp⟩

end Perkins
