import PerkinsInf.Defs
import PerkinsInf.Reseau

/-! # Du pavage au réseau

Les sommets sont les bords (haut et bas) des carrés, identifiés dès qu'ils ont la même hauteur et une colonne unité
commune ; tous les bords de hauteur `0` sont identifiés, de même ceux de hauteur `N`. Deux bords alignés qui
ne font que se toucher en un point ne sont pas identifiés : cette variante du papier évite de parler de
segments maximaux, et la conservation se vérifie colonne par colonne. -/

open Finset

namespace Perkins

/-- Un pavage place chaque cellule dans un unique carré de la liste (indices compris). -/
theorem exists_unique_index {α : Type*} (p : α → Bool) : ∀ L : List α, L.countP p = 1 →
    ∃ i : Fin L.length, p (L.get i) = true ∧ ∀ j : Fin L.length, p (L.get j) = true → j = i
  | [], h => by simp at h
  | q :: L, h => by
    rw [List.countP_cons] at h
    by_cases hq : p q = true
    · have h0 : L.countP p = 0 := by simpa [hq] using h
      rw [List.countP_eq_zero] at h0
      refine ⟨⟨0, by simp⟩, hq, fun j hj => ?_⟩
      rcases j with ⟨_ | j, hj'⟩
      · rfl
      · exact absurd hj (h0 _ (List.get_mem L ⟨j, by simpa using hj'⟩))
    · obtain ⟨i, hi, hu⟩ := exists_unique_index p L (by simpa [hq] using h)
      refine ⟨i.succ, hi, fun j hj => ?_⟩
      rcases j with ⟨_ | j, hj'⟩
      · exact absurd hj hq
      · have := hu ⟨j, by simpa using hj'⟩ hj
        rw [← this]; rfl

/-- Bézout pour `sideGcd`. -/
theorem sideGcd_bezout : ∀ L : List Square,
    ∃ c : Fin L.length → ℤ, ∑ i, c i * ((L.get i).side : ℤ) = sideGcd L
  | [] => ⟨fun _ => 0, by simp [sideGcd]⟩
  | q :: L => by
    obtain ⟨c, hc⟩ := sideGcd_bezout L
    refine ⟨Fin.cons (Nat.gcdA q.side (sideGcd L)) fun i => Nat.gcdB q.side (sideGcd L) * c i, ?_⟩
    have h1 : sideGcd (q :: L) = Nat.gcd q.side (sideGcd L) := rfl
    rw [h1, Nat.gcd_eq_gcd_ab, ← hc, Finset.sum_mul]
    refine (Fin.sum_univ_succ _).trans ?_
    congr 1
    · simp [mul_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring

section Reseau

variable {E : Type*} (N : ℕ) (q : E → Square)

/-- Hauteur d'un bord : `(i, true)` est le bord haut de `q i`, `(i, false)` son bord bas. -/
def edgeHeight (e : E × Bool) : ℕ := (q e.1).y + if e.2 then (q e.1).side else 0

/-- La colonne `a` rencontre le carré `i`. -/
def Col (i : E) (a : ℕ) : Prop := (q i).x ≤ a ∧ a < (q i).x + (q i).side

/-- Bords identifiés : même hauteur, et hauteur `0` ou `N` ou une colonne commune. -/
def EdgeRel (e e' : E × Bool) : Prop := edgeHeight q e = edgeHeight q e' ∧
  (edgeHeight q e = 0 ∨ edgeHeight q e = N ∨ ∃ a, Col q e.1 a ∧ Col q e'.1 a)

/-- Les sommets du réseau. -/
def Vertex : Type _ := Quot (EdgeRel N q)

/-- Hauteur d'un sommet. -/
def Vertex.height : Vertex N q → ℕ := Quot.lift (edgeHeight q) fun _ _ h => h.1

end Reseau

/-- La borne pour une famille de carrés où chaque cellule est dans un unique carré. -/
theorem tiling_bound {E : Type*} [Fintype E] (N : ℕ) (hN : 0 < N) (q : E → Square)
    (hq : ∀ i, 0 < (q i).side ∧ (q i).x + (q i).side ≤ N ∧ (q i).y + (q i).side ≤ N)
    (hcell : ∀ a < N, ∀ b < N, ∃ i, (q i).Contains a b ∧ ∀ j, (q j).Contains a b → j = i)
    (c : E → ℤ) (hc : ∑ i, c i * ((q i).side : ℤ) = 1) : N ^ 2 < 2 ^ Fintype.card E := by
  classical
  let V := Vertex N q
  have : Finite V := Quot.finite _
  let _ : Fintype V := Fintype.ofFinite V
  let top : E → V := fun i => Quot.mk _ (i, true)
  let bot : E → V := fun i => Quot.mk _ (i, false)
  let ht : V → ℕ := Vertex.height N q
  have htop : ∀ i, ht (top i) = (q i).y + (q i).side := fun _ => rfl
  have hbot : ∀ i, ht (bot i) = (q i).y := fun _ => rfl
  have hside : ∀ i, (ht (top i) : ℤ) - ht (bot i) = (q i).side := fun i => by
    rw [htop, hbot]; push_cast; ring
  obtain ⟨is, his, -⟩ := hcell 0 hN (N - 1) (by omega)
  obtain ⟨it, hit, -⟩ := hcell 0 hN 0 hN
  let s : V := top is
  let t : V := bot it
  have hs : ht s = N := by
    have := hq is
    have h2 := his.2.2
    simp only [s, htop]; omega
  have h0 : ht t = 0 := by
    have h2 := hit.2.2
    simp only [t, hbot]; omega
  -- les sommets de hauteur `0` et `N` sont uniques
  have hus : ∀ w : V, ht w = N → w = s := by
    intro w
    induction w using Quot.ind with
    | _ e => intro h; exact Quot.sound ⟨h.trans hs.symm, Or.inr (Or.inl h)⟩
  have hut : ∀ w : V, ht w = 0 → w = t := by
    intro w
    induction w using Quot.ind with
    | _ e => intro h; exact Quot.sound ⟨h.trans h0.symm, Or.inl h⟩
  have htN : ∀ w : V, ht w ≤ N := by
    intro w
    induction w using Quot.ind with
    | _ e =>
      obtain ⟨i, b⟩ := e
      have := hq i
      change (q i).y + (if b then (q i).side else 0) ≤ N
      split_ifs <;> omega
  -- les deux carrés au-dessous et au-dessus d'un point intérieur d'une colonne
  have hpair : ∀ a < N, ∀ β, 0 < β → β < N → ∃ i j,
      (∀ e, (ht (top e) = β ∧ Col q e a) ↔ e = i ∧ i ≠ j) ∧
      (∀ e, (ht (bot e) = β ∧ Col q e a) ↔ e = j ∧ i ≠ j) ∧ (i ≠ j → top i = bot j) := by
    intro a ha β hβ hβN
    obtain ⟨i, hi, hui⟩ := hcell a ha (β - 1) (by omega)
    obtain ⟨j, hj, huj⟩ := hcell a ha β hβN
    have hi' := hi
    have hj' := hj
    obtain ⟨i1, i2, i3, i4⟩ := hi
    obtain ⟨j1, j2, j3, j4⟩ := hj
    have hti : i ≠ j → (q i).y + (q i).side = β := by
      intro hij
      by_contra hne
      exact hij (huj i ⟨i1, i2, by omega, by omega⟩)
    have hbj : i ≠ j → (q j).y = β := by
      intro hij
      by_contra hne
      exact hij (hui j ⟨j1, j2, by omega, by omega⟩).symm
    refine ⟨i, j, fun e => ?_, fun e => ?_, fun hij => ?_⟩
    · rw [htop]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have := hq e
        obtain rfl := hui e ⟨h2, h3, by omega, by omega⟩
        refine ⟨rfl, ?_⟩
        rintro rfl
        omega
      · rintro ⟨rfl, hij⟩
        exact ⟨hti hij, i1, i2⟩
    · rw [hbot]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have := hq e
        obtain rfl := huj e ⟨h2, h3, by omega, by omega⟩
        refine ⟨rfl, ?_⟩
        rintro rfl
        omega
      · rintro ⟨rfl, hij⟩
        exact ⟨hbj hij, j1, j2⟩
    · exact Quot.sound ⟨(hti hij).trans (hbj hij).symm, Or.inr (Or.inr ⟨a, ⟨i1, i2⟩, ⟨j1, j2⟩⟩)⟩
  -- le côté compte les colonnes
  have hcount : ∀ i, ((q i).side : ℤ) = ∑ a ∈ range N, if Col q i a then 1 else 0 := by
    intro i
    have : (range N).filter (Col q i) = Ico (q i).x ((q i).x + (q i).side) := by
      ext a
      have := hq i
      simp only [Col, mem_filter, mem_range, mem_Ico]
      omega
    rw [Finset.sum_boole, this]
    simp
  have hswap : ∀ (g : E → V) (w : V), (∑ i, if g i = w then ((q i).side : ℤ) else 0) =
      ∑ a ∈ range N, ∑ i, if g i = w ∧ Col q i a then 1 else 0 := by
    intro g w
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g i = w
    · simp only [h, true_and, ite_true]; exact hcount i
    · simp [h]
  refine network_bound top bot s t ht N hN hs h0 ?_ ?_ ?_ ?_ ?_ c ?_
  · intro e
    have := hq e
    rw [htop, hbot]; omega
  · intro e h
    have := hq e
    have h2 := congrArg ht h
    rw [hs, hbot] at h2
    omega
  · intro w hw
    induction w using Quot.ind with
    | _ e =>
      obtain ⟨e, b⟩ := e
      cases b with
      | true => exact ⟨e, rfl⟩
      | false =>
        have hpos : 0 < (q e).y := Nat.pos_of_ne_zero fun h => hw (hut _ h)
        have hqe := hq e
        obtain ⟨i, j, -, h2, h3⟩ := hpair (q e).x (by omega) (q e).y hpos (by omega)
        obtain ⟨rfl, hij⟩ := (h2 e).1 ⟨rfl, le_refl _, by omega⟩
        exact ⟨i, h3 hij⟩
  · intro w hws hwt
    simp only [hside]
    rw [hswap, hswap]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hpos : 0 < ht w := Nat.pos_of_ne_zero fun h => hwt (hut _ h)
    have hlt : ht w < N := lt_of_le_of_ne (htN w) fun h => hws (hus _ h)
    obtain ⟨i, j, h1, h2, h3⟩ := hpair a (mem_range.1 ha) (ht w) hpos hlt
    have e1 : ∀ e, (top e = w ∧ Col q e a) ↔ e = i ∧ (i ≠ j ∧ top i = w) := by
      intro e
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨rfl, hij⟩ := (h1 e).1 ⟨congrArg ht h, h'⟩
        exact ⟨rfl, hij, h⟩
      · rintro ⟨rfl, hij, h⟩
        exact ⟨h, ((h1 e).2 ⟨rfl, hij⟩).2⟩
    have e2 : ∀ e, (bot e = w ∧ Col q e a) ↔ e = j ∧ (i ≠ j ∧ top i = w) := by
      intro e
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨rfl, hij⟩ := (h2 e).1 ⟨congrArg ht h, h'⟩
        exact ⟨rfl, hij, (h3 hij).trans h⟩
      · rintro ⟨rfl, hij, h⟩
        exact ⟨(h3 hij).symm.trans h, ((h2 e).2 ⟨rfl, hij⟩).2⟩
    simp only [e1, e2, ite_and, Finset.sum_ite_eq', mem_univ, ite_true]
  · simp only [hside]
    rw [hswap]
    have : ∀ a ∈ range N, (∑ i, if top i = s ∧ Col q i a then (1 : ℤ) else 0) = 1 := by
      intro a ha
      obtain ⟨i, ⟨i1, i2, i3, i4⟩, hui⟩ := hcell a (mem_range.1 ha) (N - 1) (by omega)
      have e1 : ∀ e, (top e = s ∧ Col q e a) ↔ e = i := by
        intro e
        constructor
        · rintro ⟨h, h2, h3⟩
          have h4 := congrArg ht h
          rw [hs, htop] at h4
          have := hq e
          exact hui e ⟨h2, h3, by omega, by omega⟩
        · rintro rfl
          have := hq e
          exact ⟨hus _ (by rw [htop]; omega), i1, i2⟩
      simp [e1]
    rw [Finset.sum_congr rfl this]
    simp
  · simpa only [hside] using hc

/-- Pavage du carré `N × N` par les carrés unité : l'ensemble qui définit `f N` n'est pas vide. -/
theorem exists_unit_tiling (N : ℕ) (hN : 0 < N) : ∃ L, IsTiling N N L ∧ sideGcd L = 1 := by
  let S : Finset Square := (range N ×ˢ range N).map
    ⟨fun p => (⟨p.1, p.2, 1⟩ : Square), fun p p' h => by
      simp only [Square.mk.injEq, and_true] at h; exact Prod.ext h.1 h.2⟩
  have hS : ∀ r : Square, r ∈ S.toList ↔ r.x < N ∧ r.y < N ∧ r.side = 1 := by
    rintro ⟨x, y, l⟩
    simp only [S, Finset.mem_toList, mem_map, mem_product, mem_range, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; cases h; exact ⟨ha, hb, rfl⟩
    · rintro ⟨ha, hb, rfl⟩; exact ⟨x, y, ⟨ha, hb⟩, rfl⟩
  refine ⟨S.toList, ⟨fun r hr => ?_, fun a ha b hb => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (hS r).1 hr
    omega
  · classical
    have h1 : S.toList.countP (fun r => decide (r.Contains a b)) = S.toList.count ⟨a, b, 1⟩ := by
      rw [List.count]
      refine List.countP_congr fun r hr => ?_
      obtain ⟨-, -, h3⟩ := (hS r).1 hr
      obtain ⟨x, y, l⟩ := r
      simp only at h3
      subst h3
      simp only [Square.Contains, decide_eq_true_eq, beq_iff_eq, Square.mk.injEq, and_true]
      omega
    rw [h1]
    exact List.count_eq_one_of_mem S.nodup_toList ((hS _).2 ⟨ha, hb, rfl⟩)
  · have : ∀ L : List Square, (⟨0, 0, 1⟩ : Square) ∈ L → sideGcd L = 1 := by
      intro L
      induction L with
      | nil => simp
      | cons r L ih =>
        intro h
        change Nat.gcd r.side (sideGcd L) = 1
        rcases List.mem_cons.1 h with h | h
        · rw [← h]; simp
        · rw [ih h]; simp
    exact this _ ((hS _).2 ⟨hN, hN, rfl⟩)

end Perkins
