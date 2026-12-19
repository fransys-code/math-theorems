import Mathlib
namespace BlocA
open Finset

/-- Produit des distances a un point d'un intervalle. -/
theorem prod_dist_dvd (M i0 : ℕ) (h : i0 < M) :
    (∏ i ∈ (range M).erase i0, ((i:ℤ) - i0).natAbs) ∣ (M-1).factorial := by
  have hs : (range M).erase i0 = range i0 ∪ Ico (i0+1) M := by
    ext x; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hd : Disjoint (range i0) (Ico (i0+1) M) := by
    rw [Finset.disjoint_left]; intro x; simp only [mem_range, mem_Ico]; omega
  rw [hs, prod_union hd]
  have h1 : ∏ i ∈ range i0, ((i:ℤ) - i0).natAbs = i0.factorial := by
    rw [← Finset.prod_range_reflect, ← Finset.prod_range_add_one_eq_factorial]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi; omega
  have h2 : ∏ i ∈ Ico (i0+1) M, ((i:ℤ) - i0).natAbs = (M-1-i0).factorial := by
    rw [Finset.prod_Ico_eq_prod_range, ← Finset.prod_range_add_one_eq_factorial]
    refine prod_congr (by congr 1; omega) fun i hi => ?_
    omega
  rw [h1, h2]
  have := Nat.factorial_mul_factorial_dvd_factorial (show i0 ≤ M-1 by omega)
  exact this

/-- Remplacement du crible. -/
theorem content_step {ι : Type*} [Fintype ι] (C C' : ι → ℤ) (I J : ι)
    (hD : C I * C' J - C' I * C J ≠ 0) (q M : ℕ) (hq : 0 < q) (hM : 0 < M) (h : ℕ)
    (hh : ∀ m : ℕ, ∀ d : ℕ, (∀ i, (d:ℤ) ∣ m * C i) → (∀ i, (d:ℤ) ∣ m * C' i) → d ∣ m * h)
    (hpos : 0 < h) :
    ∃ u : ℕ, q < u ∧ u ≤ q + M ∧
      ∃ h' : ℕ, 0 < h' ∧
      (∀ m d : ℕ, (∀ i, (d:ℤ) ∣ m * (C i * u + C' i * q)) → d ∣ m * h') ∧
      h' ^ M ≤
        h ^ M * ((C I * C' J - C' I * C J).natAbs * q ^ M * (M-1).factorial) := by
  set D := C I * C' J - C' I * C J with hDdef
  let g : ℕ → ℕ := fun k => (univ.gcd fun i => C i * ((q+1+k : ℕ):ℤ) + C' i * q).natAbs
  have gd : ∀ k i, ((g k : ℕ):ℤ) ∣ C i * ((q+1+k : ℕ):ℤ) + C' i * q := fun k i =>
    Int.natAbs_dvd.2 (Finset.gcd_dvd (mem_univ i))
  have g1 : ∀ k, g k ∣ q * D.natAbs := by
    intro k
    have := dvd_sub ((gd k J).mul_left (C I)) ((gd k I).mul_left (C J))
    have e : C I * (C J * ((q+1+k : ℕ):ℤ) + C' J * q) - C J * (C I * ((q+1+k : ℕ):ℤ) + C' I * q)
        = q * D := by rw [hDdef]; ring
    rw [e] at this
    have := Int.natAbs_dvd_natAbs.2 this
    simpa [Int.natAbs_mul] using this
  have g2 : ∀ k l d : ℕ, d ∣ g k → d ∣ g l → d ∣ q * ((k:ℤ) - l).natAbs * h := by
    intro k l d hk hl
    have a1 : ∀ i, (d:ℤ) ∣ C i * ((q+1+k : ℕ):ℤ) + C' i * q := fun i =>
      (Int.natCast_dvd_natCast.2 hk).trans (gd k i)
    have a2 : ∀ i, (d:ℤ) ∣ C i * ((q+1+l : ℕ):ℤ) + C' i * q := fun i =>
      (Int.natCast_dvd_natCast.2 hl).trans (gd l i)
    apply hh
    · intro i
      have := (dvd_sub (a1 i) (a2 i)).mul_left q
      rw [Nat.cast_mul, Int.natCast_natAbs]
      rw [← dvd_abs, abs_mul, abs_mul, abs_abs, ← abs_mul, ← abs_mul, dvd_abs]
      convert this using 1; push_cast; ring
    · intro i
      have := dvd_sub ((a2 i).mul_left ((q+1+k : ℕ):ℤ)) ((a1 i).mul_left ((q+1+l : ℕ):ℤ))
      rw [Nat.cast_mul, Int.natCast_natAbs]
      rw [← dvd_abs, abs_mul, abs_mul, abs_abs, ← abs_mul, ← abs_mul, dvd_abs]
      convert this using 1; push_cast; ring
  have hD0 : D.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have g0 : ∀ k, g k ≠ 0 := fun k e => by
    have := g1 k; rw [e, zero_dvd_iff] at this
    exact (mul_ne_zero hq.ne' hD0) this
  have key : (∏ k ∈ range M, g k) ∣ h ^ M * (D.natAbs * q ^ M * (M-1).factorial) := by
    rw [← Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.2 fun k _ => g0 k) (by positivity)]
    intro p hp
    obtain ⟨k0, hk0, hmax⟩ := exists_max_image (range M) (fun k => (g k).factorization p)
      ⟨0, mem_range.2 hM⟩
    have hk0' := mem_range.1 hk0
    have hne : ∀ k ∈ (range M).erase k0, q * ((k:ℤ) - k0).natAbs * h ≠ 0 := by
      intro k hk
      have := (mem_erase.1 hk).1
      have : ((k:ℤ) - k0).natAbs ≠ 0 := by omega
      positivity
    have hP0 := prod_ne_zero_iff.2 hne
    have hdvd : (q * D.natAbs) * ∏ k ∈ (range M).erase k0, (q * ((k:ℤ) - k0).natAbs * h)
        ∣ h ^ M * (D.natAbs * q ^ M * (M-1).factorial) := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_erase_of_mem hk0,
        card_range]
      obtain ⟨c, hc⟩ := prod_dist_dvd M k0 hk0'
      obtain ⟨m, rfl⟩ : ∃ m, M = m+1 := ⟨M-1, by omega⟩
      rw [hc]
      refine ⟨h * c, ?_⟩
      simp only [Nat.add_sub_cancel]; ring
    refine le_trans ?_ ((Nat.factorization_le_iff_dvd (mul_ne_zero (mul_ne_zero hq.ne' hD0) hP0)
      (by positivity)).2 hdvd p)
    rw [Nat.factorization_mul (mul_ne_zero hq.ne' hD0) hP0, Nat.factorization_prod hne,
      Nat.factorization_prod (fun k _ => g0 k), ← Finset.add_sum_erase _ _ hk0]
    simp only [add_apply, sum_apply]
    refine add_le_add ((Nat.factorization_le_iff_dvd (g0 k0) (mul_ne_zero hq.ne' hD0)).2 (g1 k0) p)
      (sum_le_sum fun k hk => ?_)
    rw [← hp.pow_dvd_iff_le_factorization (hne k hk)]
    exact g2 k k0 _ (Nat.ordProj_dvd _ _)
      ((pow_dvd_pow p (hmax k (mem_of_mem_erase hk))).trans (Nat.ordProj_dvd _ _))
  obtain ⟨k, hk, hmin⟩ := exists_min_image (range M) g ⟨0, mem_range.2 hM⟩
  rw [mem_range] at hk
  refine ⟨q+1+k, by omega, by omega, g k, Nat.pos_of_ne_zero (g0 k), fun m d hd => ?_, ?_⟩
  · have := Finset.dvd_gcd (s := univ) fun i _ => hd i
    rw [Finset.gcd_mul_left, Int.normalize_of_nonneg (by positivity)] at this
    have := Int.natAbs_dvd_natAbs.2 this
    simpa [Int.natAbs_mul, g] using this
  calc g k ^ M = ∏ _l ∈ range M, g k := by simp
    _ ≤ ∏ l ∈ range M, g l := prod_le_prod fun l hl => hmin l hl
    _ ≤ _ := Nat.le_of_dvd (by positivity) key
open Matrix

/-- Reseau de laplacien `L`, conductance `a i / b i` de `i` vers la masse, lignes multipliees par `b i`. -/
def net {ι R : Type*} [DecidableEq ι] [CommRing R] (L : Matrix ι ι R) (a b : ι → R) : Matrix ι ι R :=
  Matrix.of fun i k => b i * L i k + if i = k then a i else 0

theorem net_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (L : Matrix ι ι R)
    (a b v : ι → R) (i : ι) : (net L a b *ᵥ v) i = b i * (L *ᵥ v) i + a i * v i := by
  simp [net, mulVec, dotProduct, add_mul, sum_add_distrib, mul_sum, mul_assoc]

/-- Lemme 1 sur un corps. -/
theorem lagrangian {K : Type*} [Field K] {V : ℕ} (n : ℕ) (L : Matrix (Fin V) (Fin V) K)
    (hs : L.IsSymm) (hz : ∀ i k : Fin V, (i:ℕ) + n < k → L i k = 0)
    (h1 : ∀ i k : Fin V, (i:ℕ) + n = k → L i k ≠ 0) :
    ∃ R : Finset (Fin V), (∀ i ∈ R, (i:ℕ) < n) ∧
      (net L (fun i => if i ∈ R then 1 else 0) (fun i => if i ∈ R then 0 else 1)).det ≠ 0 := by
  classical
  let U : Submodule K (Fin V → K) :=
    { carrier := {v | ∀ i : Fin V, n ≤ i → (L *ᵥ v) i = 0}
      add_mem' := fun {v w} hv hw i hi => by rw [mulVec_add, Pi.add_apply, hv i hi, hw i hi, add_zero]
      zero_mem' := fun i _ => by simp
      smul_mem' := fun c v hv i hi => by rw [mulVec_smul, Pi.smul_apply, hv i hi, smul_zero] }
  let φ : Fin V → Module.Dual K U := fun i => (LinearMap.proj i).comp U.subtype
  obtain ⟨b, hbt, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := K) (v := φ)
    (linearIndepOn_empty K φ) (Set.empty_subset {i : Fin V | (i:ℕ) < n})
  refine ⟨b.toFinset, fun i hi => hbt (Set.mem_toFinset.1 hi), fun hdet => ?_⟩
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hb : ∀ i ∈ b, v i = 0 := fun i hi => by
    have := congrFun hv i
    rw [net_mulVec] at this; simpa [hi] using this
  have hnb : ∀ i ∉ b, (L *ᵥ v) i = 0 := fun i hi => by
    have := congrFun hv i
    rw [net_mulVec] at this; simpa [hi] using this
  have hvU : v ∈ U := fun i hi => hnb i fun h => by
    have : (i:ℕ) < n := hbt h
    omega
  -- toutes les valeurs au bord sont nulles
  have hbd : ∀ i : Fin V, (i:ℕ) < n → v i = 0 := by
    intro i hi
    have h2 := hspan ⟨i, hi, rfl⟩
    have h3 : Submodule.span K (φ '' b) ≤ LinearMap.ker (Module.Dual.eval K U ⟨v, hvU⟩) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact hb k hk
    exact h3 h2
  -- isotropie : tous les courants au bord sont nuls
  have hcur : ∀ i, (L *ᵥ v) i = 0 := by
    have hrel : ∑ i ∈ b.toFinset, (L *ᵥ v) i • φ i = 0 := by
      ext ⟨w, hw⟩
      have e1 : (L *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (L *ᵥ w) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq]
      have e2 : v ⬝ᵥ (L *ᵥ w) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        by_cases hi : (i:ℕ) < n
        · rw [hbd i hi, zero_mul]
        · rw [hw i (not_lt.1 hi), mul_zero]
      have e3 : ∑ i ∈ b.toFinset, (L *ᵥ v) i * w i = (L *ᵥ v) ⬝ᵥ w :=
        sum_subset (subset_univ _) fun i _ hi => by
          rw [hnb i (fun h => hi (Set.mem_toFinset.2 h)), zero_mul]
      rw [e2] at e1
      simpa [φ, LinearMap.sum_apply] using e3.trans e1
    intro i
    by_cases hi : i ∈ b
    · exact linearIndepOn_finset_iff.1 (by rwa [Set.coe_toFinset]) _ hrel i (Set.mem_toFinset.2 hi)
    · exact hnb i hi
  -- propagation
  apply hv0
  have hall : ∀ m : ℕ, ∀ k : Fin V, (k:ℕ) < m → v k = 0 := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      by_cases hkn : (k:ℕ) < n
      · exact hbd k hkn
      by_cases hkm : (k:ℕ) < m
      · exact ih k hkm
      let i : Fin V := ⟨k - n, by omega⟩
      have hi := hcur i
      have : (L *ᵥ v) i = L i k * v k := by
        refine sum_eq_single k (fun l _ hl => ?_) (fun h => absurd (mem_univ k) h)
        rcases lt_or_gt_of_ne hl with h | h
        · change L i l * v l = 0
          rw [ih l (by have : (l:ℕ) < k := h; omega), mul_zero]
        · change L i l * v l = 0
          rw [hz i l (by have : (k:ℕ) < l := h; simp only [i]; omega), zero_mul]
      rw [this] at hi
      exact (mul_eq_zero.1 hi).resolve_left (h1 i k (by simp only [i]; omega))
  funext k
  exact hall V k k.2

/-- Lemme 1, forme entiere : pour tout premier `p`, un des mineurs n'est pas divisible par `p`. -/
theorem lemme1 {V : ℕ} (n : ℕ) (L : Matrix (Fin V) (Fin V) ℤ)
    (hs : L.IsSymm) (hz : ∀ i k : Fin V, (i:ℕ) + n < k → L i k = 0)
    (h1 : ∀ i k : Fin V, (i:ℕ) + n = k → L i k = -1) (p : ℕ) (hp : p.Prime) :
    ∃ R : Finset (Fin V), (∀ i ∈ R, (i:ℕ) < n) ∧
      ¬ (p:ℤ) ∣ (net L (fun i => if i ∈ R then 1 else 0) (fun i => if i ∈ R then 0 else 1)).det := by
  have := Fact.mk hp
  obtain ⟨R, hR, hd⟩ := lagrangian (K := ZMod p) n (L.map (Int.castRingHom (ZMod p)))
    (by ext i k; exact congrArg _ (hs.apply i k)) (fun i k h => by simp [hz i k h])
    (fun i k h => by simp [h1 i k h])
  refine ⟨R, hR, fun h => hd ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  refine Eq.trans ?_ h
  rw [← Int.coe_castRingHom, RingHom.map_det]
  congr 1
  ext i k
  simp only [net, of_apply, map_apply, RingHom.mapMatrix_apply, map_add, map_mul]
  split_ifs <;> simp

/-! ### Principe du minimum et non-proportionnalite -/
section Harm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ce que le bloc utilise d'un laplacien de graphe connexe. -/
structure IsLap (L : Matrix ι ι ℤ) : Prop where
  symm : L.IsSymm
  off : ∀ i k, i ≠ k → L i k ≤ 0
  row : ∀ i, ∑ k, L i k = 0
  conn : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ k, L i k ≠ 0 → k ∈ S) → ∀ k, k ∈ S

variable {L : Matrix ι ι ℤ} (hL : IsLap L)
include hL

theorem IsLap.mulVec_eq (v : ι → ℤ) (i : ι) : (L *ᵥ v) i = ∑ k, L i k * (v k - v i) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hL.row i, zero_mul, sub_zero]; rfl

/-- La valeur minimale se propage. -/
theorem IsLap.const_of_min (v : ι → ℤ) (m : ℤ) (hm : ∀ k, m ≤ v k) (h0 : ∃ i, v i = m)
    (h : ∀ i, v i = m → 0 ≤ (L *ᵥ v) i) (k : ι) : v k = m := by
  refine hL.conn {i | v i = m} h0 (fun i hi k hk => ?_) k
  have hi : v i = m := hi
  have h1 := h i hi
  rw [hL.mulVec_eq] at h1
  have hle : ∀ l ∈ univ, L i l * (v l - v i) ≤ 0 := fun l _ => by
    by_cases hl : i = l
    · subst hl; simp
    · exact mul_nonpos_of_nonpos_of_nonneg (hL.off i l hl) (by rw [hi]; linarith [hm l])
  have h2 := (sum_eq_zero_iff_of_nonpos hle).1 (le_antisymm (sum_nonpos hle) h1) k (mem_univ k)
  have := (mul_eq_zero.1 h2).resolve_left hk
  show v k = m
  omega

theorem IsLap.nonneg (v : ι → ℤ) (j : ι) (hj : v j = 0) (h : ∀ i, v i < 0 → 0 ≤ (L *ᵥ v) i) :
    ∀ i, 0 ≤ v i := by
  obtain ⟨i0, -, hmin⟩ := exists_min_image univ v ⟨j, mem_univ j⟩
  by_contra! hc
  obtain ⟨i, hi⟩ := hc
  have h0 : v i0 < 0 := (hmin i (mem_univ i)).trans_lt hi
  have := hL.const_of_min v (v i0) (fun k => hmin k (mem_univ k)) ⟨i0, rfl⟩
    (fun k hk => h k (hk ▸ h0)) j
  omega

/-- Une seule equation manquante, et un zero : solution nulle. -/
theorem IsLap.uniq (a b v : ι → ℤ) (s j : ι) (ha : ∀ i, i ≠ s → 0 ≤ a i) (hb : ∀ i, i ≠ s → 0 < b i)
    (hj : v j = 0) (h : ∀ i, i ≠ s → b i * (L *ᵥ v) i + a i * v i = 0) : v = 0 := by
  wlog hs : 0 ≤ (L *ᵥ v) s generalizing v
  · have := this (-v) (by simp [hj]) (fun i hi => by
      have := h i hi
      simp only [mulVec_neg, Pi.neg_apply]; linarith) (by
      simp only [mulVec_neg, Pi.neg_apply]; omega)
    simpa using this
  have h0 : ∀ i, 0 ≤ v i := hL.nonneg v j hj fun i hi => by
    by_cases his : i = s
    · rw [his]; exact hs
    · have h1 := h i his
      have h2 := mul_nonpos_of_nonneg_of_nonpos (ha i his) hi.le
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ b i * (L *ᵥ v) i) (hb i his)
  funext k
  refine hL.const_of_min v 0 h0 ⟨j, hj⟩ (fun i hi => ?_) k
  by_cases his : i = s
  · rw [his]; exact hs
  · have h1 := h i his
    rw [hi, mul_zero, add_zero] at h1
    exact ((mul_eq_zero.1 h1).resolve_left (hb i his).ne').ge

/-- Deux equations manquantes, deux zeros. -/
theorem IsLap.uniq2 (a b v : ι → ℤ) (s j : ι) (ha : ∀ i, i ≠ s → i ≠ j → 0 ≤ a i)
    (hb : ∀ i, i ≠ s → i ≠ j → 0 < b i) (hs : v s = 0) (hj : v j = 0)
    (h : ∀ i, i ≠ s → i ≠ j → b i * (L *ᵥ v) i + a i * v i = 0) : v = 0 := by
  have key : ∀ w : ι → ℤ, w s = 0 → w j = 0 →
      (∀ i, i ≠ s → i ≠ j → b i * (L *ᵥ w) i + a i * w i = 0) → ∀ i, 0 ≤ w i := by
    intro w ws wj hw
    refine hL.nonneg w j wj fun i hi => ?_
    have his : i ≠ s := fun e => by rw [e, ws] at hi; omega
    have hij : i ≠ j := fun e => by rw [e, wj] at hi; omega
    have h1 := hw i his hij
    have h2 := mul_nonpos_of_nonneg_of_nonpos (ha i his hij) hi.le
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ b i * (L *ᵥ w) i) (hb i his hij)
  have h1 := key v hs hj h
  have h2 := key (-v) (by simp [hs]) (by simp [hj]) fun i hi hi' => by
    have := h i hi hi'
    simp only [mulVec_neg, Pi.neg_apply]; linarith
  funext i
  have := h2 i
  simp only [Pi.neg_apply] at this
  have h3 := h1 i
  show v i = 0
  omega

omit hL in
/-- Le determinant est affine en la conductance `(α, β)` du sommet `j`. -/
theorem net_affine (L : Matrix ι ι ℤ) (a b : ι → ℤ) (j : ι) (α β : ℤ) :
    (net L (Function.update a j α) (Function.update b j β)).det =
      α * (net L (Function.update a j 1) (Function.update b j 0)).det +
      β * (net L (Function.update a j 0) (Function.update b j 1)).det := by
  have e : ∀ α β : ℤ, net L (Function.update a j α) (Function.update b j β) =
      (net L a b).updateRow j (α • Pi.single j 1 + β • L j) := by
    intro α β
    ext i k
    by_cases hi : i = j
    · subst hi
      by_cases hk : i = k
      · subst hk; simp [net]; ring
      · simp [net, hk, Ne.symm hk]
    · simp [net, hi]
  rw [e α β, e 1 0, e 0 1, det_updateRow_add, det_updateRow_smul, det_updateRow_smul]
  simp

/-- Non-proportionnalite : un mineur 2 x 2 explicite est non nul. Remplace la formule de Cohn. -/
theorem IsLap.minor_ne (a b : ι → ℤ) (s j : ι) (hsj : s ≠ j) (ha : ∀ i, i ≠ s → i ≠ j → 0 ≤ a i)
    (hb : ∀ i, i ≠ s → i ≠ j → 0 < b i) :
    let c := fun x y z t : ℤ => (net L (Function.update (Function.update a s x) j z)
      (Function.update (Function.update b s y) j t)).det
    c 0 1 1 0 * c 1 0 0 1 - c 0 1 0 1 * c 1 0 1 0 ≠ 0 := by
  intro c hD
  have row : ∀ (x y z t : ℤ) (v : ι → ℤ), net L (Function.update (Function.update a s x) j z)
      (Function.update (Function.update b s y) j t) *ᵥ v = 0 →
      (y * (L *ᵥ v) s + x * v s = 0) ∧ (t * (L *ᵥ v) j + z * v j = 0) ∧
      ∀ i, i ≠ s → i ≠ j → b i * (L *ᵥ v) i + a i * v i = 0 := by
    intro x y z t v hv
    refine ⟨?_, ?_, fun i hi hi' => ?_⟩
    · have := congrFun hv s
      rw [net_mulVec] at this; simpa [hsj] using this
    · have := congrFun hv j
      rw [net_mulVec] at this; simpa using this
    · have := congrFun hv i
      rw [net_mulVec] at this; simpa [hi, hi'] using this
  have hc11 : c 1 0 1 0 ≠ 0 := by
    intro h
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
    obtain ⟨h1, h2, h3⟩ := row _ _ _ _ v hv
    exact hv0 (hL.uniq2 a b v s j ha hb (by simpa using h1) (by simpa using h2) h3)
  set α := c 1 0 0 1 with hα
  set β := -c 1 0 1 0 with hβ
  have hβ0 : β ≠ 0 := neg_ne_zero.2 hc11
  have d1 : c 1 0 α β = 0 := by
    have := net_affine L (Function.update a s 1) (Function.update b s 0) j α β
    simp only [c] at hα hβ ⊢
    rw [this, hα, hβ]; ring
  have d0 : c 0 1 α β = 0 := by
    have := net_affine L (Function.update a s 0) (Function.update b s 1) j α β
    simp only [c] at hα hβ hD ⊢
    rw [this, hβ]; linear_combination hD
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 d1
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 d0
  obtain ⟨v1, v2, v3⟩ := row _ _ _ _ v hv
  obtain ⟨w1, w2, w3⟩ := row _ _ _ _ w hw
  simp only [zero_mul, one_mul, zero_add, add_zero] at v1 w1
  -- toute solution nulle en j est nulle
  have hz : ∀ z : ι → ℤ, z j = 0 → (β * (L *ᵥ z) j + α * z j = 0) →
      (∀ i, i ≠ s → i ≠ j → b i * (L *ᵥ z) i + a i * z i = 0) → z = 0 := by
    intro z z1 z2 z3
    refine hL.uniq (Function.update a j 0) (Function.update b j 1) z s j (fun i hi => ?_)
      (fun i hi => ?_) z1 fun i hi => ?_
    · by_cases h : i = j
      · simp [h]
      · simpa [h] using ha i hi h
    · by_cases h : i = j
      · simp [h]
      · simpa [h] using hb i hi h
    · by_cases h : i = j
      · subst h
        rw [z1, mul_zero, add_zero] at z2
        simpa using (mul_eq_zero.1 z2).resolve_left hβ0
      · simpa [h] using z3 i hi h
  have hvj : v j ≠ 0 := fun h => hv0 (hz v h v2 v3)
  have hcomb : w j • v - v j • w = 0 := by
    refine hz _ ?_ ?_ fun i hi hi' => ?_
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination w j * v2 - v j * w2
    · simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination w j * v3 i hi hi' - v j * w3 i hi hi'
  have hws : w s = 0 := by
    have := congrFun hcomb s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v1, mul_zero, zero_sub, Pi.zero_apply,
      neg_eq_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hvj
  refine hw0 (hL.uniq (Function.update a s 0) (Function.update b s 1) w j s (fun i hi => ?_)
    (fun i hi => ?_) hws fun i hi => ?_)
  · by_cases h : i = s
    · simp [h]
    · simpa [h] using ha i h hi
  · by_cases h : i = s
    · simp [h]
    · simpa [h] using hb i h hi
  · by_cases h : i = s
    · subst h; simpa using w1
    · simpa [h] using w3 i h hi
end Harm

/-! ### Choix successif des conductances -/
section Choix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `J` : sommets deja traites (conductance `u j / q`) ; `R` : monome ; les autres ont `(0,1)`. -/
def cf (L : Matrix ι ι ℤ) (u : ι → ℕ) (q : ℕ) (J R : Finset ι) : ℤ :=
  (net L (fun i => if i ∈ R then 1 else if i ∈ J then (u i : ℤ) else 0)
    (fun i => if i ∈ R then 0 else if i ∈ J then (q : ℤ) else 1)).det

theorem cf_bound (L : Matrix ι ι ℤ) (u : ι → ℕ) (q M Λ : ℕ) (hq : 0 < q) (J R : Finset ι)
    (hΛ : ∀ i k, |L i k| ≤ Λ) (hu : ∀ j ∈ J, u j ≤ q + M) :
    |cf L u q J R| ≤ (Fintype.card ι).factorial * ((q * Λ + (q + M) : ℕ) : ℤ) ^ Fintype.card ι := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (x := ((q * Λ + (q + M) : ℕ) : ℤ))
    (A := net L (fun i => if i ∈ R then 1 else if i ∈ J then (u i : ℤ) else 0)
    (fun i => if i ∈ R then 0 else if i ∈ J then (q : ℤ) else 1)) (fun i k => by
      simp only [AbsoluteValue.abs_apply, net, of_apply]
      have h1 := hΛ i k
      have h2 : |L i k| ≤ q * Λ := h1.trans (by
        have : (1:ℤ) ≤ q := by exact_mod_cast hq
        nlinarith [(Nat.cast_nonneg Λ : (0:ℤ) ≤ Λ)])
      refine (abs_add_le _ _).trans ?_
      push_cast
      refine add_le_add ?_ ?_
      · split_ifs
        · simp; positivity
        · rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        · simpa using h2
      · have hq1 : (1:ℤ) ≤ q := by exact_mod_cast hq
        have hM0 : (0:ℤ) ≤ M := Nat.cast_nonneg M
        split_ifs with h1 h2 h3
        · rw [abs_one]; omega
        · rw [Nat.abs_cast]; exact_mod_cast hu i h3
        · rw [abs_zero]; omega
        · rw [abs_zero]; omega)
  simpa [cf, nsmul_eq_mul] using this

theorem cf_step (L : Matrix ι ι ℤ) (u : ι → ℕ) (q : ℕ) (J R : Finset ι) (j : ι) (x : ℕ)
    (hj : j ∉ J) (hR : j ∉ R) :
    cf L (Function.update u j x) q (insert j J) R = cf L u q J (insert j R) * x + cf L u q J R * q := by
  have := net_affine L (fun i => if i ∈ R then 1 else if i ∈ J then (u i : ℤ) else 0)
    (fun i => if i ∈ R then 0 else if i ∈ J then (q : ℤ) else 1) j x q
  rw [mul_comm (cf L u q J (insert j R)), mul_comm (cf L u q J R)]
  convert this using 3 <;> unfold cf <;> congr 2 <;> funext i <;> by_cases hi : i = j <;>
    simp [hi, hj, hR]

/-- Lemme 2, version quantitative : toute valeur commune a `A'` et `B'` est petite. -/
theorem choix (L : Matrix ι ι ℤ) (hL : IsLap L) (s : ι) (B : Finset ι) (hs : s ∈ B)
    (h1 : ∀ p : ℕ, p.Prime → ∃ R ⊆ B, ¬ (p:ℤ) ∣ cf L 0 1 ∅ R)
    (q M Λ : ℕ) (hq : 0 < q) (hM : 0 < M) (hΛ : ∀ i k, |L i k| ≤ Λ) (J : Finset ι)
    (hJ : J ⊆ B.erase s) :
    ∃ u : ι → ℕ, (∀ j ∈ J, q < u j ∧ u j ≤ q + M) ∧ ∃ h : ℕ, 0 < h ∧
      (∀ m d : ℕ, (∀ R ⊆ B \ J, (d:ℤ) ∣ m * cf L u q J R) → d ∣ m * h) ∧
      h ^ M ≤ (2 * ((Fintype.card ι).factorial * (q * Λ + (q + M)) ^ Fintype.card ι) ^ 2
        * q ^ M * (M-1).factorial) ^ J.card := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, 1, one_pos, fun m d hd => ?_, by simp⟩
    have e : ∀ R, cf L 0 q ∅ R = cf L 0 1 ∅ R := fun R => by simp [cf]
    have hg : (B.powerset.gcd (cf L 0 1 ∅)).natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      obtain ⟨R, hR, hnd⟩ := h1 p hp
      exact hnd ((Int.natCast_dvd.2 hpd).trans (Finset.gcd_dvd (mem_powerset.2 hR)))
    have := Finset.dvd_gcd (s := B.powerset) (f := fun R => (m:ℤ) * cf L 0 1 ∅ R) (a := (d:ℤ))
      fun R hR => by rw [← e]; exact hd R (by simpa using hR)
    rw [Finset.gcd_mul_left, Int.normalize_of_nonneg (by positivity)] at this
    have := Int.natAbs_dvd_natAbs.2 this
    rw [Int.natAbs_mul, hg] at this
    simpa using this
  | insert j J hj ih =>
    obtain ⟨u, hu, h, hpos, hprop, hbound⟩ := ih ((subset_insert _ _).trans hJ)
    have hjB := mem_erase.1 (hJ (mem_insert_self j J))
    have hsJ : s ∉ J := fun h => (mem_erase.1 (hJ (mem_insert_of_mem h))).1 rfl
    let T := {R : Finset ι // R ∈ (B \ insert j J).powerset}
    have hT : ∀ R : T, R.1 ⊆ B \ insert j J := fun R => mem_powerset.1 R.2
    have hjT : ∀ R : T, j ∉ R.1 := fun R h => by simpa using hT R h
    let I0 : T := ⟨∅, by simp⟩
    let I1 : T := ⟨{s}, by simp [hs, hsJ, hjB.1.symm]⟩
    have hD : cf L u q J (insert j I0.1) * cf L u q J I1.1 -
        cf L u q J I0.1 * cf L u q J (insert j I1.1) ≠ 0 := by
      have := hL.minor_ne (fun i => if i ∈ J then (u i : ℤ) else 0)
        (fun i => if i ∈ J then (q : ℤ) else 1) s j hjB.1.symm
        (fun i _ _ => by split_ifs <;> positivity)
        (fun i _ _ => by split_ifs <;> positivity)
      convert this using 4 <;> unfold cf <;> congr 2 <;> funext i <;> by_cases hi : i = j <;>
        by_cases hi' : i = s <;> simp [hi, hi', hj, hsJ, hjB.1, hjB.1.symm, I0, I1]
    obtain ⟨x, hx1, hx2, h', hpos', hprop', hb'⟩ := content_step
      (fun R : T => cf L u q J (insert j R.1)) (fun R : T => cf L u q J R.1) I0 I1 hD q M hq hM h
      (fun m d hd1 hd2 => hprop m d fun R hR => by
        by_cases hjR : j ∈ R
        · have := hd1 ⟨R.erase j, mem_powerset.2 fun i hi => by
            have h1 := mem_erase.1 hi
            have h2 := mem_sdiff.1 (hR h1.2)
            simp [h1.1, h2.1, h2.2]⟩
          simpa only [insert_erase hjR] using this
        · exact hd2 ⟨R, mem_powerset.2 fun i hi => by
            have h2 := mem_sdiff.1 (hR hi)
            have : i ≠ j := fun e => hjR (e ▸ hi)
            simp [this, h2.1, h2.2]⟩) hpos
    refine ⟨Function.update u j x, fun i hi => ?_, h', hpos', fun m d hd => hprop' m d fun R => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; simpa using ⟨hx1, hx2⟩
      · simpa [hij] using hu i ((mem_insert.1 hi).resolve_left hij)
    · have := hd R.1 (hT R)
      rwa [cf_step L u q J R.1 j x hj (hjT R)] at this
    · refine hb'.trans ?_
      rw [card_insert_of_notMem hj, pow_succ]
      refine mul_le_mul' hbound ?_
      refine mul_le_mul_left (mul_le_mul_left ?_ _) _
      have hcf := fun R => cf_bound L u q M Λ hq J R hΛ fun j hj => (hu j hj).2
      set X := (Fintype.card ι).factorial * (q * Λ + (q + M)) ^ Fintype.card ι with hX
      have hcf' : ∀ R, (cf L u q J R).natAbs ≤ X := fun R => by
        have := hcf R
        rw [Int.abs_eq_natAbs] at this
        exact_mod_cast this
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      nlinarith [Nat.mul_le_mul (hcf' (insert j I0.1)) (hcf' I1.1),
        Nat.mul_le_mul (hcf' I0.1) (hcf' (insert j I1.1))]
end Choix

/-! ### Application a la spirale -/
section Spirale

/-- Reseau carre enroule en spirale, `V` sommets. -/
def spirale (n V : ℕ) (hn : 0 < n) : SimpleGraph (Fin V) where
  Adj i k := (i:ℕ) + 1 = k ∨ (k:ℕ) + 1 = i ∨ (i:ℕ) + n = k ∨ (k:ℕ) + n = i
  symm := ⟨fun i k h => by tauto⟩
  loopless := ⟨fun i h => by omega⟩

instance (n V : ℕ) (hn : 0 < n) : DecidableRel (spirale n V hn).Adj := fun i k =>
  inferInstanceAs (Decidable ((i:ℕ) + 1 = k ∨ (k:ℕ) + 1 = i ∨ (i:ℕ) + n = k ∨ (k:ℕ) + n = i))

abbrev lapS (n V : ℕ) (hn : 0 < n) : Matrix (Fin V) (Fin V) ℤ := (spirale n V hn).lapMatrix ℤ

theorem lapS_ne {n V : ℕ} (hn : 0 < n) {i k : Fin V} (h : i ≠ k) :
    lapS n V hn i k = if (spirale n V hn).Adj i k then -1 else 0 := by
  simp only [lapS, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, diagonal_apply_ne _ h,
    SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

theorem lapS_adj {n V : ℕ} (hn : 0 < n) {i k : Fin V} (h : i ≠ k)
    (h' : (i:ℕ) + 1 = k ∨ (k:ℕ) + 1 = i ∨ (i:ℕ) + n = k ∨ (k:ℕ) + n = i) : lapS n V hn i k = -1 :=
  (lapS_ne hn h).trans (if_pos h')

theorem isLap_lapS (n V : ℕ) (hn : 0 < n) : IsLap (lapS n V hn) where
  symm := SimpleGraph.isSymm_lapMatrix ℤ _
  off i k h := by rw [lapS_ne hn h]; split_ifs <;> simp
  row i := by
    have := congrFun ((spirale n V hn).lapMatrix_mulVec_one_eq_zero (R := ℤ)) i
    simpa [mulVec, dotProduct] using this
  conn S := by
    rintro ⟨i, hi⟩ hS
    have up : ∀ m : ℕ, ∀ h : i + m < V, (⟨i + m, h⟩ : Fin V) ∈ S := by
      intro m
      induction m with
      | zero => intro h; exact hi
      | succ m ih =>
        intro h
        refine hS _ (ih (by omega)) _ ?_
        rw [lapS_adj hn (by simp [Fin.ext_iff]) (Or.inl (by simp only; omega))]; norm_num
    have down : ∀ m : ℕ, ∀ h : m ≤ i, (⟨i - m, by omega⟩ : Fin V) ∈ S := by
      intro m
      induction m with
      | zero => intro h; exact hi
      | succ m ih =>
        intro h
        refine hS _ (ih (by omega)) _ ?_
        rw [lapS_adj hn (by simp only [ne_eq, Fin.ext_iff]; omega)
          (Or.inr (Or.inl (by simp only; omega)))]; norm_num
    intro k
    rcases le_total (i:ℕ) k with h | h
    · have := up (k - i) (by omega)
      convert this using 1; ext; simp only; omega
    · have := down (i - k) (by omega)
      convert this using 1; ext; simp only; omega

theorem lapS_bound (n V : ℕ) (hn : 0 < n) (i k : Fin V) : |lapS n V hn i k| ≤ V := by
  by_cases h : i = k
  · subst h
    have := (spirale n V hn).degree_lt_card_verts i
    rw [Fintype.card_fin] at this
    simp only [lapS, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, diagonal_apply_eq,
      SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, if_false]
    rw [sub_zero, Nat.abs_cast]
    exact_mod_cast this.le
  · rw [lapS_ne hn h]
    have := i.pos
    split_ifs <;> simp; omega

/-- Les mineurs principaux d'un laplacien sont positifs ou nuls. -/
theorem cf_base_nonneg (n V : ℕ) (hn : 0 < n) (R : Finset (Fin V)) :
    0 ≤ cf (lapS n V hn) 0 1 ∅ R := by
  unfold cf
  rw [twoBlockTriangular_det _ (fun i => i ∉ R) (fun i hi k hk => by
    have hi : i ∈ R := not_not.1 hi
    have : i ≠ k := fun e => hk (e ▸ hi)
    simp [net, hi, this])]
  refine mul_nonneg ?_ ?_
  · have hpsd := ((spirale n V hn).posSemidef_lapMatrix (R := ℝ)).submatrix
      (fun i : {i // i ∉ R} => i.1)
    have := hpsd.det_nonneg
    have e : ((spirale n V hn).lapMatrix ℝ).submatrix (fun i : {i // i ∉ R} => i.1) (fun i => i.1) =
        (toBlock (net (lapS n V hn) (fun i => if i ∈ R then 1 else if i ∈ (∅ : Finset (Fin V))
          then ((0 : Fin V → ℕ) i : ℤ) else 0) (fun i => if i ∈ R then 0 else if i ∈ (∅ : Finset (Fin V))
          then ((1:ℕ) : ℤ) else 1)) (fun i => i ∉ R) (fun i => i ∉ R)).map (Int.castRingHom ℝ) := by
      ext ⟨i, hi⟩ ⟨k, hk⟩
      by_cases h : i = k
      · subst h; simp [net, hi, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
      · simp [net, hi, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, h,
          SimpleGraph.adjMatrix_apply]
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
    exact Int.cast_nonneg_iff.1 this
  · have e : toBlock (net (lapS n V hn) (fun i => if i ∈ R then 1 else if i ∈ (∅ : Finset (Fin V))
          then ((0 : Fin V → ℕ) i : ℤ) else 0) (fun i => if i ∈ R then 0 else if i ∈ (∅ : Finset (Fin V))
          then ((1:ℕ) : ℤ) else 1)) (fun i => ¬ i ∉ R) (fun i => ¬ i ∉ R) = 1 := by
      ext ⟨i, hi⟩ ⟨k, hk⟩
      have hi : i ∈ R := not_not.1 hi
      by_cases h : i = k
      · subst h; simp [net, hi]
      · simp [net, hi, h]
    rw [e, det_one]; exact zero_le_one

theorem cf_insert {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℤ) (u : ι → ℕ) (q : ℕ)
    (J R : Finset ι) (j : ι) (hj : j ∉ J) (hR : j ∉ R) :
    cf L u q (insert j J) R = cf L u q J (insert j R) * u j + cf L u q J R * q := by
  simpa using cf_step L u q J R j (u j) hj hR

/-- Croissance : traiter des sommets ne fait qu'augmenter les coefficients. -/
theorem cf_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℤ) (u : ι → ℕ) (q : ℕ)
    (hq : 0 < q) (h0 : ∀ R, 0 ≤ cf L 0 1 ∅ R) (J : Finset ι) :
    ∀ R, Disjoint J R → cf L 0 1 ∅ R ≤ cf L u q J R := by
  induction J using Finset.induction_on with
  | empty => intro R _; simp [cf]
  | insert j J hj ih =>
    intro R hR
    rw [disjoint_insert_left] at hR
    rw [cf_insert L u q J R j hj hR.1]
    have h1 := ih R hR.2
    have h2 := ih (insert j R) (by rw [disjoint_insert_right]; exact ⟨hj, hR.2⟩)
    have h3 : (1:ℤ) ≤ q := by exact_mod_cast hq
    have h4 := mul_nonneg ((h0 _).trans h2) (Nat.cast_nonneg (u j) : (0:ℤ) ≤ u j)
    nlinarith [h0 R]

theorem cf_single_pos (n V : ℕ) (hn : 0 < n) (s : Fin V) : 0 < cf (lapS n V hn) 0 1 ∅ {s} := by
  refine lt_of_le_of_ne (cf_base_nonneg n V hn _) fun h => ?_
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h.symm
  have row := fun i => congrFun hv i
  simp only [net_mulVec] at row
  refine hv0 ((isLap_lapS n V hn).uniq 0 1 v s s (by simp) (by simp) ?_ fun i hi => ?_)
  · simpa using row s
  · simpa [hi] using row i

theorem majoration (n : ℕ) (hn : 2 ≤ n) :
    2 * ((n^2).factorial * (n^3 * n^2 + (n^3 + n^3)) ^ (n^2)) ^ 2 * (n^3) ^ (n^3) * (n^3-1).factorial
      ≤ (2 ^ 19 * n ^ 6) ^ (n^3) := by
  have h2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hV : 0 < n^2 := by positivity
  have hM : 0 < n^3 := by positivity
  have a1 : (n^2).factorial ≤ (n^2) ^ (n^2) := Nat.factorial_le_pow _
  have a2 : n^3 * n^2 + (n^3+n^3) ≤ 4 * n^5 := by
    have : n^3 ≤ n^5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e : n^3 * n^2 = n^5 := by ring
    omega
  have a3 : n^2 * (4 * n^5) ≤ 2 ^ (9*n) := by
    calc n^2 * (4 * n^5) = 2^2 * n^7 := by ring
      _ ≤ 2^(2*n) * (2^n)^7 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_left h2.le 7)
      _ = 2 ^ (9*n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have a4 : (n^2).factorial * (n^3 * n^2 + (n^3 + n^3)) ^ (n^2) ≤ 2 ^ (9 * n^3) := by
    calc _ ≤ (n^2) ^ (n^2) * (4 * n^5) ^ (n^2) := Nat.mul_le_mul a1 (Nat.pow_le_pow_left a2 _)
      _ = (n^2 * (4 * n^5)) ^ (n^2) := (mul_pow _ _ _).symm
      _ ≤ (2 ^ (9*n)) ^ (n^2) := Nat.pow_le_pow_left a3 _
      _ = 2 ^ (9 * n^3) := by rw [← pow_mul]; congr 1; ring
  have a5 : (n^3-1).factorial ≤ (n^3) ^ (n^3) :=
    (Nat.factorial_le (Nat.sub_le _ _)).trans (Nat.factorial_le_pow _)
  calc _ ≤ 2 ^ (n^3) * (2 ^ (9 * n^3)) ^ 2 * (n^3) ^ (n^3) * (n^3) ^ (n^3) := by
        gcongr
        exact Nat.le_self_pow hM.ne' 2
    _ = (2 ^ 19 * n ^ 6) ^ (n^3) := by
        have : (2:ℕ) ^ (9 * n^3) = (2^9)^(n^3) := pow_mul _ _ _
        rw [this, ← pow_mul, mul_comm (n^3) 2, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1; ring

/-- **Theoreme.** Les conductances `u j / n^3`, dans `]1, 2]`, donnent `A', B' > 0` avec
`pgcd(A', B') ≤ (2^19 n^6)^(n-1) = exp(O(n log n))`, et `A'` au moins egal au mineur de Kirchhoff. -/
theorem blocA (n : ℕ) (hn : 2 ≤ n) :
    let L := lapS n (n^2) (by omega)
    let s : Fin (n^2) := ⟨0, by positivity⟩
    let J : Finset (Fin (n^2)) := univ.filter fun i => 0 < (i:ℕ) ∧ (i:ℕ) < n
    ∃ u : Fin (n^2) → ℕ, (∀ j ∈ J, n^3 < u j ∧ u j ≤ 2 * n^3) ∧
      0 < cf L u (n^3) J {s} ∧ 0 < cf L u (n^3) J ∅ ∧
      cf L 0 1 ∅ {s} ≤ cf L u (n^3) J {s} ∧
      Int.gcd (cf L u (n^3) J {s}) (cf L u (n^3) J ∅) ≤ (2 ^ 19 * n ^ 6) ^ (n-1) := by
  intro L s J
  have hn0 : 0 < n := by omega
  have hnn : n ≤ n^2 := Nat.le_self_pow (by norm_num) n
  have hq : 0 < n^3 := by positivity
  have hsJ : s ∉ J := by simp [J, s]
  have hlem : ∀ p : ℕ, p.Prime → ∃ R ⊆ insert s J, ¬ (p:ℤ) ∣ cf L 0 1 ∅ R := by
    intro p hp
    obtain ⟨R, hR, hd⟩ := lemme1 n L (isLap_lapS n _ hn0).symm
      (fun i k h => by
        refine (lapS_ne hn0 (by rintro rfl; omega)).trans (if_neg ?_)
        intro h'
        rcases h' with h' | h' | h' | h' <;> omega)
      (fun i k h => by
        refine (lapS_ne hn0 (by rintro rfl; omega)).trans (if_pos (Or.inr (Or.inr (Or.inl h))))) p hp
    refine ⟨R, fun i hi => ?_, by simpa [cf] using hd⟩
    have := hR i hi
    by_cases h0 : (i:ℕ) = 0
    · exact mem_insert.2 (Or.inl (Fin.ext h0))
    · exact mem_insert_of_mem (by simp only [J, mem_filter, mem_univ, true_and]; omega)
  have herase : (insert s J).erase s = J := erase_insert hsJ
  obtain ⟨u, hu, h, hpos, hprop, hb⟩ := choix L (isLap_lapS n _ hn0) s (insert s J)
    (mem_insert_self _ _) hlem (n^3) (n^3) (n^2) hq hq (fun i k => by
      exact_mod_cast lapS_bound n (n^2) hn0 i k) J herase.ge
  have hcard : J.card = n - 1 := by
    have : J.map Fin.valEmbedding = Ioo 0 n := by
      ext x
      simp only [J, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ioo]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
    rw [← card_map, this, Nat.card_Ioo]; omega
  have h0 := cf_base_nonneg n (n^2) hn0
  have hA := cf_mono L u (n^3) hq h0 J {s} (by simpa using hsJ)
  have hApos := (cf_single_pos n (n^2) hn0 s).trans_le hA
  have hBpos : 0 < cf L u (n^3) J ∅ := by
    let j : Fin (n^2) := ⟨1, by omega⟩
    have hj : j ∈ J := by simp only [J, j, mem_filter, mem_univ, true_and]; omega
    rw [← insert_erase hj, cf_insert L u (n^3) (J.erase j) ∅ j (by simp) (by simp)]
    have e1 := cf_mono L u (n^3) hq h0 (J.erase j) (insert j ∅) (by simp)
    have e2 := cf_mono L u (n^3) hq h0 (J.erase j) ∅ (by simp)
    have e3 : 0 < cf L 0 1 ∅ (insert j ∅) := by simpa using cf_single_pos n (n^2) hn0 j
    have e4 : (0:ℤ) < u j := by exact_mod_cast hq.trans (hu j hj).1
    have e5 := mul_pos (e3.trans_le e1) e4
    have e6 := mul_nonneg ((h0 ∅).trans e2) (Nat.cast_nonneg (n^3) : (0:ℤ) ≤ (n^3:ℕ))
    linarith
  refine ⟨u, fun j hj => ⟨(hu j hj).1, by have := (hu j hj).2; omega⟩, hApos, hBpos, hA, ?_⟩
  have hgh : Int.gcd (cf L u (n^3) J {s}) (cf L u (n^3) J ∅) ∣ h := by
    have := hprop 1 (Int.gcd (cf L u (n^3) J {s}) (cf L u (n^3) J ∅)) fun R hR => by
      have hR' : R ⊆ {s} := fun i hi => by
        have := mem_sdiff.1 (hR hi)
        rcases mem_insert.1 this.1 with h | h
        · simp [h]
        · exact absurd h this.2
      rw [Nat.cast_one, one_mul]
      rcases subset_singleton_iff.1 hR' with rfl | rfl
      · exact Int.gcd_dvd_right _ _
      · exact Int.gcd_dvd_left _ _
    simpa using this
  refine (Nat.le_of_dvd hpos hgh).trans ?_
  rw [hcard, Fintype.card_fin] at hb
  have := hb.trans (Nat.pow_le_pow_left (majoration n hn) (n-1))
  rw [← pow_mul, mul_comm (n^3), pow_mul] at this
  exact (Nat.pow_le_pow_iff_left hq.ne').1 this
end Spirale
end BlocA
