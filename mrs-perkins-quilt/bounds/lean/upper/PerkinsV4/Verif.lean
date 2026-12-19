import PerkinsV4.Pavage

/-!
# Vérificateurs booléens d'un certificat en arbre de résidus, et leur correction

Tout ce fichier est paramétré par un certificat `P : Params` ; aucune donnée n'y figure.

* Les états de l'écart `j` sont les feuilles d'un arbre `P.arbre j`. La feuille `(m, r, φ)` représente les `N`
  de la forme `r + m s` ; `val` descend dans l'arbre et donne le potentiel de la feuille de `N`.
* `maj` majore `val` sur toutes les feuilles qui rencontrent une classe `x mod d`.
* `motifOK` vérifie une fois pour toutes la géométrie d'un motif, affine en `u` avec `n = T + u`.
* `feuilleOK` vérifie qu'une feuille est réglée par son coup, hormis ses premiers `N`, qui ont un pavage explicite.

Les potentiels sont multipliés par `D`, et chaque logarithme est minoré par une fraction `p / q` fournie.
-/

namespace Perkins

/-! ## Utilitaires booléens -/

theorem beq_iff (a b : ℕ) : (Nat.beq a b = true) = (a = b) :=
  propext ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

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

/-! ## Arbres de résidus -/

/-- Arbre de décision sur les résidus. `noeud q l` a pour fils la liste `l` (construite avec `cons` et `nil`) :
`N` passe au fils de rang `N % q`, avec la valeur `N / q`. `M` majore les potentiels du sous-arbre (contrôlé par
`wf`) : il sert à élaguer le parcours `maj`. -/
inductive Arbre where
  | feuille (φ : ℕ)
  | noeud (q M : ℕ) (l : Arbre)
  | cons (a l : Arbre)
  | nil

/-- Potentiel de la feuille atteinte par `N` (`i` : rang du fils cherché, dans une liste de fils). -/
def Arbre.val : Arbre → ℕ → ℕ → ℕ
  | feuille φ, _, _ => φ
  | noeud q _ l, _, N => l.val (N % q) (N / q)
  | cons a _, 0, N => a.val 0 N
  | cons _ l, i + 1, N => l.val i N
  | nil, _, _ => 0

/-- `w` majore les potentiels affichés en tête de l'arbre, ou de chaque fils de la liste. -/
def Arbre.borne (w : ℕ) : Arbre → Bool
  | feuille φ => Nat.ble φ w
  | noeud _ M _ => Nat.ble M w
  | cons a l => a.borne w && l.borne w
  | nil => true

/-- Arbre bien formé : `wf 0` pour un arbre, `wf (c + 1)` pour une liste de `c` fils. -/
def Arbre.wf : Arbre → ℕ → Bool
  | feuille _, 0 => true
  | noeud q M l, 0 => Nat.ble 1 q && (l.borne M && l.wf (q + 1))
  | cons a l, c + 2 => a.wf 0 && l.wf (c + 1)
  | nil, 1 => true
  | _, _ => false

/-- Liste des feuilles `(m, r, φ)`. Pour un arbre : les `N` sont de la forme `r + M N'`. Pour une liste de fils :
le premier correspond à `r`, le suivant à `r + p`, etc. -/
def Arbre.cles : Arbre → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | feuille φ, M, r, _ => [(M, r, φ)]
  | noeud q _ l, M, r, _ => l.cles (M * q) r M
  | cons a l, M, r, p => a.cles M r 0 ++ l.cles M (r + p) p
  | nil, _, _, _ => []

theorem Arbre.borne_spec (t : Arbre) :
    (t.wf 0 = true → ∀ w N, t.borne w = true → t.val 0 N ≤ w) ∧
    (∀ c, t.wf (c + 1) = true → ∀ w i N, i < c → t.borne w = true → t.val i N ≤ w) := by
  induction t with
  | feuille φ =>
    refine ⟨fun _ w N h => by simpa [borne, val] using h, fun c h => by simp [wf] at h⟩
  | nil =>
    refine ⟨fun h => by simp [wf] at h, ?_⟩
    intro c h w i N hi
    cases c with
    | zero => omega
    | succ c => simp [wf] at h
  | noeud q B l ih =>
    refine ⟨fun h w N hb => ?_, fun c h => by simp [wf] at h⟩
    simp only [wf, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [borne, Nat.ble_eq] at hb
    exact (ih.2 q h.2.2 B (N % q) (N / q) (Nat.mod_lt _ h.1) h.2.1).trans hb
  | cons a l iha ihl =>
    refine ⟨fun h => by simp [wf] at h, ?_⟩
    intro c h w i N hi hb
    simp only [borne, Bool.and_eq_true] at hb
    cases c with
    | zero => omega
    | succ c =>
      simp only [wf, Bool.and_eq_true] at h
      cases i with
      | zero => exact iha.1 h.1 w N hb.1
      | succ i => exact ihl.2 c h.2 w i N (by omega) hb.2

theorem Arbre.cles_spec (t : Arbre) :
    (t.wf 0 = true → ∀ M r p N, ∃ e ∈ t.cles M r p, ∃ s, r + M * N = e.2.1 + e.1 * s ∧ t.val 0 N = e.2.2) ∧
    (∀ c, t.wf (c + 1) = true → ∀ M r p i N, i < c →
      ∃ e ∈ t.cles M r p, ∃ s, r + p * i + M * N = e.2.1 + e.1 * s ∧ t.val i N = e.2.2) := by
  induction t with
  | feuille φ =>
    refine ⟨fun _ M r p N => ⟨(M, r, φ), by simp [cles], N, rfl, rfl⟩, ?_⟩
    intro c h; simp [wf] at h
  | nil =>
    refine ⟨fun h => by simp [wf] at h, ?_⟩
    intro c h M r p i N hi
    cases c with
    | zero => omega
    | succ c => simp [wf] at h
  | noeud q B l ih =>
    refine ⟨fun h M r p N => ?_, fun c h => by simp [wf] at h⟩
    simp only [wf, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨e, he, s, hs, hv⟩ := ih.2 q h.2.2 (M * q) r M (N % q) (N / q) (Nat.mod_lt _ h.1)
    refine ⟨e, he, s, ?_, hv⟩
    rw [← hs]
    conv_lhs => rw [← Nat.mod_add_div N q]
    ring
  | cons a l iha ihl =>
    refine ⟨fun h => by simp [wf] at h, ?_⟩
    intro c h M r p i N hi
    cases c with
    | zero => omega
    | succ c =>
      simp only [wf, Bool.and_eq_true] at h
      cases i with
      | zero =>
        obtain ⟨e, he, s, hs, hv⟩ := iha.1 h.1 M r 0 N
        exact ⟨e, List.mem_append_left _ he, s, by simpa using hs, hv⟩
      | succ i =>
        obtain ⟨e, he, s, hs, hv⟩ := ihl.2 c h.2 M (r + p) p i N (by omega)
        exact ⟨e, List.mem_append_right _ he, s, by rw [← hs]; ring, hv⟩

/-- Les classes `r mod M` et `x mod d` sont disjointes. -/
def disjoints (x d M r : ℕ) : Bool := !Nat.beq (r % Nat.gcd M d) (x % Nat.gcd M d)

theorem disjoints_spec {x d M r N : ℕ} (hN : (r + M * N) % d = x % d) : disjoints x d M r = false := by
  have h1 : (r + M * N) ≡ x [MOD Nat.gcd M d] := Nat.ModEq.of_dvd (Nat.gcd_dvd_right M d) hN
  have h2 : (r + M * N) ≡ r [MOD Nat.gcd M d] := by
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left M d
    have : M * N = Nat.gcd M d * (c * N) := by rw [← mul_assoc, ← hc]
    unfold Nat.ModEq
    rw [this, Nat.add_mul_mod_self_left]
  have h3 : r % Nat.gcd M d = x % Nat.gcd M d := h2.symm.trans h1
  simp [disjoints, h3]

/-- Toute feuille qui rencontre la classe `x mod d` a un potentiel au plus `w` (mêmes conventions que `cles`). -/
def Arbre.maj (w x d : ℕ) : Arbre → ℕ → ℕ → ℕ → Bool
  | feuille φ, M, r, _ => Nat.ble φ w || disjoints x d M r
  | noeud q B l, M, r, _ => Nat.ble B w || (disjoints x d M r || l.maj w x d (M * q) r M)
  | cons a l, M, r, p => a.maj w x d M r 0 && l.maj w x d M (r + p) p
  | nil, _, _, _ => true

theorem Arbre.maj_spec {w x d : ℕ} (t : Arbre) :
    (t.wf 0 = true → ∀ M r p N, t.maj w x d M r p = true → (r + M * N) % d = x % d → t.val 0 N ≤ w) ∧
    (∀ c, t.wf (c + 1) = true → ∀ M r p i N, i < c → t.maj w x d M r p = true →
      (r + p * i + M * N) % d = x % d → t.val i N ≤ w) := by
  induction t with
  | feuille φ =>
    refine ⟨fun _ M r p N h hN => ?_, fun c h => by simp [wf] at h⟩
    simpa [maj, val, disjoints_spec hN] using h
  | nil =>
    refine ⟨fun h => by simp [wf] at h, ?_⟩
    intro c h M r p i N hi
    cases c with
    | zero => omega
    | succ c => simp [wf] at h
  | noeud q B l ih =>
    refine ⟨fun h M r p N hm hN => ?_, fun c h => by simp [wf] at h⟩
    have hw := h
    simp only [wf, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [maj, disjoints_spec hN, Bool.false_or, Bool.or_eq_true] at hm
    rcases hm with hB | hm
    · exact (noeud q B l).borne_spec.1 hw w N hB
    refine ih.2 q h.2.2 (M * q) r M (N % q) (N / q) (Nat.mod_lt _ h.1) hm ?_
    rw [← hN]
    congr 1
    conv_rhs => rw [← Nat.mod_add_div N q]
    ring
  | cons a l iha ihl =>
    refine ⟨fun h => by simp [wf] at h, ?_⟩
    intro c h M r p i N hi hm hN
    simp only [maj, Bool.and_eq_true] at hm
    cases c with
    | zero => omega
    | succ c =>
      simp only [wf, Bool.and_eq_true] at h
      cases i with
      | zero => exact iha.1 h.1 M r 0 N hm.1 (by simpa using hN)
      | succ i =>
        refine ihl.2 c h.2 M (r + p) p i N (by omega) hm.2 ?_
        rw [← hN]
        congr 1
        ring

/-! ## Paramètres du certificat et borne visée -/

/-- Un certificat : `c = cn / cd`, écarts `1 ≤ j ≤ J`, potentiels multipliés par `D`, constante `Cst / D`, et un
arbre par écart. -/
structure Params where
  cn : ℕ
  cd : ℕ
  D : ℕ
  J : ℕ
  Cst : ℕ
  arbres : List Arbre
  hcd : 0 < cd
  hD : 0 < D

def Params.arbre (P : Params) (j : ℕ) : Arbre := P.arbres.getD (j - 1) .nil

/-- Ce que l'on démontre par récurrence : un pavage de `N × (N+j)` avec au plus `c log₂ N + (Φ(N, j) + Cst) / D`
carrés. -/
def Good (P : Params) (N j : ℕ) : Prop :=
  ∃ L : List Square, IsTiling N (N + j) L ∧
    (L.length : ℝ) ≤ (P.cn : ℝ) / P.cd * Real.logb 2 N + (((P.arbre j).val 0 N : ℕ) : ℝ) / P.D + (P.Cst : ℝ) / P.D

/-- `k + φ'/D ≤ c·(p/q) + φ/D`, sans dénominateurs. -/
def ineqOK (P : Params) (k φ φ' p q : ℕ) : Bool :=
  Nat.ble 1 q && Nat.ble (P.cd * q * (P.D * k + φ')) (P.cn * P.D * p + P.cd * q * φ)

theorem ineqOK_spec {P : Params} {k φ φ' p q : ℕ} (hi : ineqOK P k φ φ' p q = true) :
    0 < q ∧ (k : ℝ) + (φ' : ℝ) / P.D ≤ (P.cn : ℝ) / P.cd * ((p : ℝ) / q) + (φ : ℝ) / P.D := by
  simp only [ineqOK, Bool.and_eq_true, Nat.ble_eq] at hi
  obtain ⟨hq, h1⟩ := hi
  refine ⟨hq, ?_⟩
  have h2 : (P.cd : ℝ) * q * (P.D * k + φ') ≤ P.cn * P.D * p + P.cd * q * φ := by exact_mod_cast h1
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : (0 : ℝ) < P.cd := by exact_mod_cast P.hcd
  have hd : (0 : ℝ) < P.D := by exact_mod_cast P.hD
  have e1 : (k : ℝ) + (φ' : ℝ) / P.D = (P.cd * q * (P.D * k + φ')) / (P.cd * q * P.D) := by field_simp
  have e2 : (P.cn : ℝ) / P.cd * ((p : ℝ) / q) + (φ : ℝ) / P.D
      = (P.cn * P.D * p + P.cd * q * φ) / (P.cd * q * P.D) := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right h2 (by positivity)

/-- Minoration `p / q ≤ log₂ (a / b)`. -/
theorem log_lower {p q a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hq : 0 < q) (hm : 2 ^ p * b ^ q ≤ a ^ q) :
    (p : ℝ) / q ≤ Real.logb 2 a - Real.logb 2 b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : (2 : ℝ) ^ p * (b : ℝ) ^ q ≤ (a : ℝ) ^ q := by exact_mod_cast hm
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have hK : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hK]
  linarith

theorem log_lower_nat {p q N : ℕ} (hN : 1 ≤ N) (hq : 0 < q) (hm : 2 ^ p ≤ N ^ q) :
    (p : ℝ) / q ≤ Real.logb 2 N := by
  have := log_lower (b := 1) hN le_rfl hq (by simpa using hm)
  simpa using this

/-- Étape de la récurrence sur la borne, pour un facteur `a / b` avec `a n' ≤ b N`. -/
theorem step_bound {P : Params} {k φ w v p q l n' a b N : ℕ} (hn' : 1 ≤ n') (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hmul : a * n' ≤ b * N) (hm : 2 ^ p * b ^ q ≤ a ^ q) (hi : ineqOK P k φ w p q = true) (hv : v ≤ w)
    (hl : (l : ℝ) ≤ (P.cn : ℝ) / P.cd * Real.logb 2 n' + (v : ℝ) / P.D + (P.Cst : ℝ) / P.D) :
    ((k + l : ℕ) : ℝ) ≤ (P.cn : ℝ) / P.cd * Real.logb 2 N + (φ : ℝ) / P.D + (P.Cst : ℝ) / P.D := by
  obtain ⟨hq, h1⟩ := ineqOK_spec hi
  have h2 := log_lower ha hb hq hm
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn'' : (0 : ℝ) < n' := by exact_mod_cast hn'
  have hN : (0 : ℝ) < N := by
    have : 0 < b * N := lt_of_lt_of_le (Nat.mul_pos ha hn') hmul
    exact_mod_cast Nat.pos_of_mul_pos_left this
  have h3 : Real.logb 2 a + Real.logb 2 n' ≤ Real.logb 2 b + Real.logb 2 N := by
    rw [← Real.logb_mul ha'.ne' hn''.ne', ← Real.logb_mul hb'.ne' hN.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hmul)
  have hd : (0 : ℝ) < P.D := by exact_mod_cast P.hD
  have h4 : (v : ℝ) / P.D ≤ (w : ℝ) / P.D :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv) hd.le
  have hc : (0 : ℝ) ≤ (P.cn : ℝ) / P.cd := by positivity
  have h5 := mul_le_mul_of_nonneg_left (show (p : ℝ) / q + Real.logb 2 n' ≤ Real.logb 2 N by linarith) hc
  rw [mul_add] at h5
  push_cast
  linarith

/-! ## Pavages explicites -/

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

/-- Décodage de `k` carrés écrits en base `b` : `x`, `y`, côté, puis le carré suivant. -/
def decode (b : ℕ) : ℕ → ℕ → List Square
  | 0, _ => []
  | k + 1, c => ⟨c % b, c / b % b, c / b / b % b⟩ :: decode b k (c / b / b / b)

theorem decode_length (b k : ℕ) : ∀ c, (decode b k c).length = k := by
  induction k with
  | zero => intro c; rfl
  | succ k ih => intro c; simp [decode, ih]

/-- Un cas explicite : nombre `k` de carrés, minorant `p / q` de `log₂ N`, carrés codés en base `N + j + 1`. -/
structure Cas where
  k : ℕ
  p : ℕ
  q : ℕ
  code : ℕ

def casOK (P : Params) (j φ N : ℕ) (c : Cas) : Bool :=
  Nat.beq N 0 || (Nat.ble (2 ^ c.p) (N ^ c.q) && (ineqOK P c.k (φ + P.Cst) 0 c.p c.q &&
    tilingOK N (N + j) (decode (N + j + 1) c.k c.code)))

theorem casOK_spec {P : Params} {j φ N : ℕ} {c : Cas} (hN : 1 ≤ N) (hφ : (P.arbre j).val 0 N = φ)
    (ok : casOK P j φ N c = true) : Good P N j := by
  simp only [casOK, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff] at ok
  obtain ⟨hm, hi, ht⟩ := ok.resolve_left (by omega)
  refine ⟨_, tilingOK_spec ht, ?_⟩
  obtain ⟨hq, h1⟩ := ineqOK_spec hi
  have h2 := log_lower_nat hN hq hm
  have hc : (0 : ℝ) ≤ (P.cn : ℝ) / P.cd := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  rw [decode_length, hφ]
  push_cast at h1
  rw [add_div] at h1
  simp only [zero_div, add_zero] at h1
  linarith

/-- Les cas `N, N + m, N + 2 m, …` -/
def casTousOK (P : Params) (j φ m : ℕ) : ℕ → List Cas → Bool
  | _, [] => true
  | N, c :: l => casOK P j φ N c && casTousOK P j φ m (N + m) l

theorem casTousOK_spec {P : Params} {j φ m : ℕ} {l : List Cas} : ∀ {r : ℕ}, casTousOK P j φ m r l = true →
    ∀ s < l.length, ∃ c, casOK P j φ (r + m * s) c = true := by
  induction l with
  | nil => intro r _ s hs; simp at hs
  | cons c l ih =>
    intro r ok s hs
    simp only [casTousOK, Bool.and_eq_true] at ok
    cases s with
    | zero => exact ⟨c, by simpa using ok.1⟩
    | succ s =>
      obtain ⟨c', hc'⟩ := ih ok.2 s (by simpa using hs)
      exact ⟨c', by rw [← hc']; congr 1; ring⟩

/-! ## Motifs : géométrie affine -/

/-- La forme affine `u ↦ A + B u`. -/
structure Aff where
  A : ℕ
  B : ℕ

def Aff.eval (f : Aff) (t : ℕ) : ℕ := f.A + f.B * t
def Aff.add (f g : Aff) : Aff := ⟨f.A + g.A, f.B + g.B⟩
/-- Ajout d'une constante. -/
def Aff.addC (f : Aff) (c : ℕ) : Aff := ⟨f.A + c, f.B⟩
/-- Comparaison coefficient par coefficient : suffisante pour `f u ≤ g u` pour tout `u`. -/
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

/-- Coefficients de `u⁰, u¹, u²` dans la somme des aires. -/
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

/-- Les rectangles affines `P` partitionnent `W × H`, pour tout `u`. -/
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

/-- Carré affine de coin `(x, y)` et de côté `s`. -/
structure ASquare where
  x : Aff
  y : Aff
  s : Aff

def ASquare.toARect (q : ASquare) : ARect := ⟨q.x, q.y, q.s, q.s⟩

/-- Un motif à l'écart `j`, toutes longueurs multipliées par `z`, affines en `u` avec `n = T + u`. Les carrés et le
trou de coin `(hx, hy)` pavent `W × (W + j)`. Le trou mesure `n × (n + i)`, ou `(n + i) × n` si `sw`. -/
structure Motif where
  z : ℕ
  j : ℕ
  i : ℕ
  sw : Bool
  T : ℕ
  W : Aff
  hx : Aff
  hy : Aff
  carres : List ASquare

def Motif.trou (g : Motif) : ARect :=
  ⟨g.hx, g.hy, ⟨g.z * (g.T + cond g.sw g.i 0), g.z⟩, ⟨g.z * (g.T + cond g.sw 0 g.i), g.z⟩⟩

def motifOK (g : Motif) : Bool :=
  Nat.ble 1 g.z && (Nat.ble 1 g.T && (Nat.ble (g.W.B * g.T) g.W.A &&
  (g.carres.all (fun q => Nat.ble 1 q.s.A) &&
   apartOK g.W (g.W.addC (g.z * g.j)) (g.trou :: g.carres.map ASquare.toARect))))

/-- Un motif dont la géométrie a été vérifiée. -/
abbrev MotifV := {g : Motif // motifOK g = true}

def Rect.scale (z : ℕ) (p : Rect) : Rect := ⟨z * p.x, z * p.y, z * p.w, z * p.h⟩

theorem Rect.scale_contains {z : ℕ} (hz : 0 < z) (p : Rect) (a b : ℕ) :
    (p.scale z).Contains (z * a) (z * b) ↔ p.Contains a b := by
  simp only [Rect.Contains, Rect.scale, ← Nat.mul_add, Nat.mul_le_mul_left_iff hz, Nat.mul_lt_mul_left hz]

/-- Le carré entier obtenu en `u`, une fois divisé par `z`. -/
def ASquare.carre (z u : ℕ) (q : ASquare) : Square := ⟨q.x.eval u / z, q.y.eval u / z, q.s.eval u / z⟩

/-- Remplacement : un pavage du trou donne un pavage du grand rectangle, dès que les coordonnées sont entières. -/
theorem motif_pave {g : Motif} (ok : motifOK g = true) {u N : ℕ} (hW : g.W.eval u = g.z * N)
    (hx : g.z ∣ g.hx.eval u) (hy : g.z ∣ g.hy.eval u)
    (hq : ∀ q ∈ g.carres, g.z ∣ q.x.eval u ∧ g.z ∣ q.y.eval u ∧ g.z ∣ q.s.eval u)
    {L : List Square} (hL : IsTiling (g.T + u) (g.T + u + g.i) L) :
    ∃ L' : List Square, IsTiling N (N + g.j) L' ∧ L'.length = g.carres.length + L.length := by
  simp only [motifOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at ok
  obtain ⟨hz, _, _, hs, hpart⟩ := ok
  have hz0 : 0 < g.z := hz
  obtain ⟨X, hX⟩ := hx
  obtain ⟨Y, hY⟩ := hy
  rw [isTiling_iff] at hL
  -- pavage du trou, dans l'un ou l'autre sens
  obtain ⟨M, hM, hMlen⟩ : ∃ M, Tiles ⟨X, Y, g.T + cond g.sw g.i 0 + u, g.T + cond g.sw 0 g.i + u⟩ M
      ∧ M.length = L.length := by
    cases hsw : g.sw with
    | false =>
      refine ⟨_, ?_, List.length_map (Square.shift X Y)⟩
      have := hL.shift X Y
      rw [show g.T + u + g.i = g.T + g.i + u by ring] at this
      exact this
    | true =>
      refine ⟨_, ?_, (List.length_map (Square.shift X Y)).trans (List.length_map Square.swap)⟩
      have := hL.swap.shift X Y
      rw [show g.T + u + g.i = g.T + g.i + u by ring] at this
      exact this
  refine ⟨g.carres.map (ASquare.carre g.z u) ++ M, ?_, by simp [hMlen]⟩
  rw [isTiling_iff]
  refine fill_hole ?_ ?_ hM
  · intro q hq'
    obtain ⟨q', hmem, rfl⟩ := List.mem_map.1 hq'
    have h1 := hs q' hmem
    obtain ⟨_, _, s, h2⟩ := hq q' hmem
    simp only [ASquare.carre]
    rw [h2, Nat.mul_div_cancel_left _ hz0]
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at h2; simp only [Aff.eval] at h2; omega
    · exact h
  · intro a b
    have h := apartOK_spec hpart u (g.z * a) (g.z * b)
    have hH : (g.W.addC (g.z * g.j)).eval u = g.z * (N + g.j) := by rw [Aff.eval_addC, hW]; ring
    rw [hW, hH] at h
    have hbig : (⟨0, 0, g.z * N, g.z * (N + g.j)⟩ : Rect) = Rect.scale g.z ⟨0, 0, N, N + g.j⟩ := by
      simp [Rect.scale]
    simp only [hbig, Rect.scale_contains hz0] at h
    rw [← h]
    have hmap : (g.trou :: g.carres.map ASquare.toARect).map (fun p => p.eval u)
        = ((⟨X, Y, g.T + cond g.sw g.i 0 + u, g.T + cond g.sw 0 g.i + u⟩ : Rect) ::
            (g.carres.map (ASquare.carre g.z u)).map Square.toRect).map (Rect.scale g.z) := by
      simp only [List.map_cons, List.map_map]
      congr 1
      · simp only [Motif.trou, ARect.eval, Rect.scale, ← hX, ← hY, Aff.eval]
        congr 1 <;> ring
      · apply List.map_congr_left
        intro q hq'
        obtain ⟨⟨x, h1⟩, ⟨y, h2⟩, ⟨s, h3⟩⟩ := hq q hq'
        simp only [Function.comp, ASquare.toARect, ARect.eval, ASquare.carre, Square.toRect, Rect.scale, h1, h2, h3,
          Nat.mul_div_cancel_left _ hz0]
    rw [hmap]
    unfold rcnt
    rw [List.countP_map]
    apply List.countP_congr
    intro p _
    simp only [Function.comp, decide_eq_true_eq, Rect.scale_contains hz0]

/-! ## Feuilles -/

/-- `z` divise `f (u₁ + du v)` pour tout `v`. -/
def divOK (z u₁ du : ℕ) (f : Aff) : Bool := Nat.beq ((f.A + f.B * u₁) % z) 0 && Nat.beq (f.B * du % z) 0

theorem divOK_spec {z u₁ du : ℕ} {f : Aff} (h : divOK z u₁ du f = true) (v : ℕ) : z ∣ f.eval (u₁ + du * v) := by
  simp only [divOK, Bool.and_eq_true, beq_iff] at h
  have : f.eval (u₁ + du * v) = (f.A + f.B * u₁) + f.B * du * v := by simp only [Aff.eval]; ring
  rw [this]
  exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero h.1) (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h.2) v)

/-- Le coup d'une feuille : homothétie de rapport `e`, ou motif suivi d'une réduction du trou par `e`.
`p / q` minore le logarithme du facteur, `w` majore le potentiel des successeurs. Pour un motif, `u = u₁ + du v`
quand `N = N₁ + m v`, où `N₁` est le premier `N` de la classe après les cas explicites. -/
inductive Coup where
  | homot (e p q w : ℕ)
  | motif (g : MotifV) (u₁ du e p q w : ℕ)

structure Feuille where
  m : ℕ
  r : ℕ
  φ : ℕ
  cas : List Cas
  coup : Coup

def homotOK (P : Params) (j m r φ e p q w : ℕ) : Bool :=
  Nat.ble 2 e && (Nat.beq (j % e) 0 && (Nat.beq (r % e) 0 && (Nat.beq (m % e) 0 &&
  (Nat.ble (2 ^ p) (e ^ q) && (ineqOK P 0 φ w p q &&
  (P.arbre (j / e)).maj w (r / e) (m / e) 1 0 0)))))

def coupMotifOK (P : Params) (j m N₁ φ : ℕ) (g : Motif) (u₁ du e p q w : ℕ) : Bool :=
  Nat.beq g.j j && (Nat.beq (g.z * N₁) (g.W.A + g.W.B * u₁) && (Nat.beq (g.z * m) (g.W.B * du) &&
  (divOK g.z u₁ du g.hx && (divOK g.z u₁ du g.hy &&
  (g.carres.all (fun c => divOK g.z u₁ du c.x && (divOK g.z u₁ du c.y && divOK g.z u₁ du c.s)) &&
  (Nat.ble 1 e && (Nat.beq ((g.T + u₁) % e) 0 && (Nat.beq (du % e) 0 && (Nat.beq (g.i % e) 0 &&
  (Nat.ble 1 (g.i / e) && (Nat.ble (g.i / e) P.J && (Nat.ble (g.z + 1) (g.W.B * e) &&
  (Nat.ble (2 ^ p * g.z ^ q) ((g.W.B * e) ^ q) && (ineqOK P g.carres.length φ w p q &&
  (P.arbre (g.i / e)).maj w ((g.T + u₁) / e) (du / e) 1 0 0))))))))))))))

def coupOK (P : Params) (j : ℕ) (f : Feuille) : Coup → Bool
  | .homot e p q w => homotOK P j f.m f.r f.φ e p q w
  | .motif g u₁ du e p q w => coupMotifOK P j f.m (f.r + f.m * f.cas.length) f.φ g.1 u₁ du e p q w

def feuilleOK (P : Params) (j : ℕ) (f : Feuille) : Bool :=
  casTousOK P j f.φ f.m f.r f.cas && coupOK P j f f.coup

/-- Hypothèse de récurrence. -/
def Hyp (P : Params) (N : ℕ) : Prop := ∀ N' < N, 1 ≤ N' → ∀ j', 1 ≤ j' → j' ≤ P.J → Good P N' j'

/-- Tous les arbres sont bien formés. -/
def Params.Wf (P : Params) : Prop := ∀ j, 1 ≤ j → j ≤ P.J → (P.arbre j).wf 0 = true

theorem homotOK_spec {P : Params} (hwf : P.Wf) {j m r φ e p q w s N : ℕ} (hj : 1 ≤ j) (hJ : j ≤ P.J) (hN : 1 ≤ N)
    (hNs : N = r + m * s) (hφ : (P.arbre j).val 0 N = φ) (ok : homotOK P j m r φ e p q w = true)
    (IH : Hyp P N) : Good P N j := by
  simp only [homotOK, Bool.and_eq_true, Nat.ble_eq, beq_iff] at ok
  obtain ⟨he, hje, hre, hme, hm, hi, hmaj⟩ := ok
  have he0 : 0 < e := by omega
  obtain ⟨j', rfl⟩ := Nat.dvd_of_mod_eq_zero hje
  obtain ⟨r', rfl⟩ := Nat.dvd_of_mod_eq_zero hre
  obtain ⟨m', rfl⟩ := Nat.dvd_of_mod_eq_zero hme
  simp only [Nat.mul_div_cancel_left _ he0] at hmaj
  obtain ⟨n', hn'⟩ : ∃ n', n' = r' + m' * s := ⟨_, rfl⟩
  have hNeq : N = e * n' := by rw [hNs, hn']; ring
  have hn'1 : 1 ≤ n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h] at hNeq; omega
    · exact h
  have hlt : n' < N := by rw [hNeq]; nlinarith
  have hj'1 : 1 ≤ j' := by
    rcases Nat.eq_zero_or_pos j' with h | h
    · rw [h] at hj; omega
    · exact h
  have hj'J : j' ≤ P.J := le_trans (Nat.le_mul_of_pos_left j' he0) hJ
  obtain ⟨L, hL, hlen⟩ := IH n' hlt hn'1 j' hj'1 hj'J
  have hv := ((P.arbre j').maj_spec.1 (hwf j' hj'1 hj'J) 1 0 0 n' hmaj
    (by rw [zero_add, one_mul, hn', Nat.add_mul_mod_self_left]))
  refine ⟨L.map (Square.scale e), ?_, ?_⟩
  · rw [isTiling_iff] at hL ⊢
    have := hL.scale he0
    rw [Nat.mul_add, ← hNeq] at this
    exact this
  · have := step_bound (N := N) (b := 1) hn'1 (by omega : 1 ≤ e) le_rfl
      (by rw [one_mul, ← hNeq]) (by simpa using hm) hi hv hlen
    rw [hφ, List.length_map]
    simpa using this

theorem coupMotifOK_spec {P : Params} (hwf : P.Wf) {j m N₁ φ u₁ du e p q w v N : ℕ} {g : Motif}
    (hg : motifOK g = true) (hNv : N = N₁ + m * v) (hφ : (P.arbre j).val 0 N = φ)
    (ok : coupMotifOK P j m N₁ φ g u₁ du e p q w = true) (IH : Hyp P N) : Good P N j := by
  simp only [coupMotifOK, Bool.and_eq_true, Nat.ble_eq, beq_iff, List.all_eq_true] at ok
  obtain ⟨rfl, hN1, hm1, hx, hy, hsq, he, hTe, hde, hie, hi1, hiJ, hf, hlog, hi, hmaj⟩ := ok
  have he0 : 0 < e := he
  have hW : g.W.eval (u₁ + du * v) = g.z * N := by
    simp only [Aff.eval]
    calc g.W.A + g.W.B * (u₁ + du * v) = (g.W.A + g.W.B * u₁) + (g.W.B * du) * v := by ring
      _ = g.z * N := by rw [← hN1, ← hm1, hNv]; ring
  have hg' := hg
  simp only [motifOK, Bool.and_eq_true, Nat.ble_eq] at hg'
  obtain ⟨hz, hT, hWT, _⟩ := hg'
  obtain ⟨A', hA'⟩ := Nat.dvd_of_mod_eq_zero hTe
  obtain ⟨d', hd'⟩ := Nat.dvd_of_mod_eq_zero hde
  obtain ⟨i', hi'⟩ := Nat.dvd_of_mod_eq_zero hie
  rw [hA', hd', hi'] at hmaj
  rw [hi'] at hi1 hiJ
  simp only [Nat.mul_div_cancel_left _ he0] at hmaj hi1 hiJ
  obtain ⟨n', hn'⟩ : ∃ n', n' = A' + d' * v := ⟨_, rfl⟩
  have hn : g.T + (u₁ + du * v) = e * n' := by
    rw [← Nat.add_assoc, hA', hd', hn']; ring
  have hn'1 : 1 ≤ n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h] at hn; omega
    · exact h
  have hmul : g.W.B * e * n' ≤ g.z * N := by
    rw [← hW, Nat.mul_assoc, ← hn, Nat.mul_add]
    exact Nat.add_le_add_right hWT _
  have hlt : n' < N := by
    by_contra hcon
    have h1 : g.z * N ≤ g.z * n' := Nat.mul_le_mul_left _ (by omega)
    have h2 : (g.z + 1) * n' ≤ g.W.B * e * n' := Nat.mul_le_mul_right _ hf
    rw [Nat.add_mul] at h2
    omega
  obtain ⟨L, hL, hlen⟩ := IH n' hlt hn'1 i' hi1 hiJ
  have hL2 : IsTiling (g.T + (u₁ + du * v)) (g.T + (u₁ + du * v) + g.i) (L.map (Square.scale e)) := by
    rw [isTiling_iff] at hL ⊢
    have := hL.scale he0
    rw [Nat.mul_add, ← hn, ← hi'] at this
    exact this
  obtain ⟨L', hL', hlen'⟩ := motif_pave hg hW (divOK_spec hx v) (divOK_spec hy v)
    (fun c hc => ⟨divOK_spec (hsq c hc).1 v, divOK_spec (hsq c hc).2.1 v, divOK_spec (hsq c hc).2.2 v⟩) hL2
  have hv := ((P.arbre i').maj_spec.1 (hwf i' hi1 hiJ) 1 0 0 n' hmaj
    (by rw [zero_add, one_mul, hn', Nat.add_mul_mod_self_left]))
  refine ⟨L', hL', ?_⟩
  rw [hφ, hlen', List.length_map]
  exact step_bound hn'1 (by omega) hz hmul hlog hi hv hlen

/-- Une feuille vérifiée règle tous les `N ≥ 1` de sa classe. -/
theorem feuilleOK_spec {P : Params} (hwf : P.Wf) {j s N : ℕ} {f : Feuille} (hj : 1 ≤ j) (hJ : j ≤ P.J) (hN : 1 ≤ N)
    (hNs : N = f.r + f.m * s) (hφ : (P.arbre j).val 0 N = f.φ) (ok : feuilleOK P j f = true)
    (IH : Hyp P N) : Good P N j := by
  simp only [feuilleOK, Bool.and_eq_true] at ok
  obtain ⟨h1, h2⟩ := ok
  by_cases hs : s < f.cas.length
  · obtain ⟨c, hc⟩ := casTousOK_spec h1 s hs
    rw [← hNs] at hc
    exact casOK_spec hN hφ hc
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
    cases hcoup : f.coup with
    | homot e p q w =>
      rw [hcoup] at h2
      exact homotOK_spec hwf hj hJ hN hNs hφ h2 IH
    | motif g u₁ du e p q w =>
      rw [hcoup] at h2
      exact coupMotifOK_spec hwf (v := v) g.2 (by rw [hNs]; ring) hφ h2 IH

/-! ## Couverture -/

/-- Les feuilles vérifiées `fs` sont, dans l'ordre, celles de l'arbre. -/
def memesCles : List (ℕ × ℕ × ℕ) → List Feuille → Bool
  | [], [] => true
  | (m, r, φ) :: l, f :: fs => (Nat.beq m f.m && (Nat.beq r f.r && Nat.beq φ f.φ)) && memesCles l fs
  | _, _ => false

theorem memesCles_spec {l : List (ℕ × ℕ × ℕ)} : ∀ {fs : List Feuille}, memesCles l fs = true →
    ∀ e ∈ l, ∃ f ∈ fs, f.m = e.1 ∧ f.r = e.2.1 ∧ f.φ = e.2.2 := by
  induction l with
  | nil => intro fs _ e he; simp at he
  | cons a l ih =>
    intro fs ok e he
    obtain ⟨m, r, φ⟩ := a
    cases fs with
    | nil => simp [memesCles] at ok
    | cons f fs =>
      simp only [memesCles, Bool.and_eq_true, beq_iff] at ok
      rcases List.mem_cons.1 he with rfl | h
      · exact ⟨f, by simp, ok.1.1.symm, ok.1.2.1.symm, ok.1.2.2.symm⟩
      · obtain ⟨f', hf', h'⟩ := ih ok.2 e h
        exact ⟨f', by simp [hf'], h'⟩

/-- Le certificat est valide : arbres bien formés, et chaque feuille vérifiée. -/
def Params.Valide (P : Params) : Prop :=
  ∀ j, 1 ≤ j → j ≤ P.J → (P.arbre j).wf 0 = true ∧
    ∃ fs : List Feuille, memesCles ((P.arbre j).cles 1 0 0) fs = true ∧ ∀ f ∈ fs, feuilleOK P j f = true

/-- Récurrence forte : la borne avec potentiel vaut pour tout `N ≥ 1` et tout écart `1 ≤ j ≤ J`. -/
theorem good_all {P : Params} (hP : P.Valide) (N : ℕ) : 1 ≤ N → ∀ j, 1 ≤ j → j ≤ P.J → Good P N j := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro hN j hj hJ
    obtain ⟨hw, fs, hcles, hfs⟩ := hP j hj hJ
    obtain ⟨e, he, s, hs, hv⟩ := (P.arbre j).cles_spec.1 hw 1 0 0 N
    obtain ⟨f, hf, h1, h2, h3⟩ := memesCles_spec hcles e he
    rw [zero_add, one_mul, ← h1, ← h2] at hs
    exact feuilleOK_spec (fun j h1 h2 => (hP j h1 h2).1) hj hJ hN hs (hv.trans h3.symm) (hfs f hf) IH

end Perkins
