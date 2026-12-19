import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Définitions : pavages d'un rectangle entier par des carrés entiers

Ce fichier (avec `Challenge.lean`) est tout ce qu'il faut relire pour juger la fidélité de l'énoncé.
Le rectangle de largeur `W` et de hauteur `H` est vu comme l'ensemble des cellules unité
`[a, a+1) × [b, b+1)`, avec `a < W` et `b < H`.
-/

namespace Perkins

/-- Un carré à coordonnées entières : coin inférieur gauche `(x, y)` et côté `side`. -/
structure Square where
  x : ℕ
  y : ℕ
  side : ℕ

/-- La cellule unité de coin `(a, b)` est contenue dans le carré `q`. -/
def Square.Contains (q : Square) (a b : ℕ) : Prop :=
  q.x ≤ a ∧ a < q.x + q.side ∧ q.y ≤ b ∧ b < q.y + q.side

instance (q : Square) (a b : ℕ) : Decidable (q.Contains a b) := by
  unfold Square.Contains; infer_instance

/-- `L` est un pavage du rectangle `[0, W) × [0, H)` : les carrés sont de côté strictement positif et
inclus dans le rectangle, et chaque cellule unité du rectangle est dans exactement un carré de la liste
(compté avec multiplicité). -/
def IsTiling (W H : ℕ) (L : List Square) : Prop :=
  (∀ q ∈ L, 0 < q.side ∧ q.x + q.side ≤ W ∧ q.y + q.side ≤ H) ∧
  ∀ a < W, ∀ b < H, L.countP (fun q => decide (q.Contains a b)) = 1

/-- Le pgcd des côtés des carrés de la liste (`0` pour la liste vide). -/
def sideGcd (L : List Square) : ℕ := L.foldr (fun q g => Nat.gcd q.side g) 0

/-- `h W H` : nombre minimal de carrés entiers pavant le rectangle `W × H`. -/
noncomputable def h (W H : ℕ) : ℕ := sInf {k | ∃ L, IsTiling W H L ∧ L.length = k}

/-- `f N` : nombre minimal de carrés entiers, de pgcd `1`, pavant le carré `N × N` (OEIS A005670). -/
noncomputable def f (N : ℕ) : ℕ := sInf {k | ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧ L.length = k}

end Perkins
