module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Definitions: tilings of an integer rectangle by integer squares

This file and `Challenge.lean` are all one has to read to judge what is proved.
The rectangle of width `W` and height `H` is seen as the set of unit cells
`[a, a+1) × [b, b+1)` with `a < W` and `b < H`.
-/

@[expose] public section

namespace Perkins

/-- A square with integer coordinates: lower left corner `(x, y)` and side `side`. -/
structure Square where
  x : ℕ
  y : ℕ
  side : ℕ

/-- The unit cell with lower left corner `(a, b)` lies in the square `q`. -/
def Square.Contains (q : Square) (a b : ℕ) : Prop :=
  q.x ≤ a ∧ a < q.x + q.side ∧ q.y ≤ b ∧ b < q.y + q.side

instance (q : Square) (a b : ℕ) : Decidable (q.Contains a b) := by
  unfold Square.Contains; infer_instance

/-- `L` is a tiling of the rectangle `[0, W) × [0, H)`: the squares have positive side and lie in the
rectangle, and every unit cell of the rectangle lies in exactly one square of the list (counted with
multiplicity). -/
def IsTiling (W H : ℕ) (L : List Square) : Prop :=
  (∀ q ∈ L, 0 < q.side ∧ q.x + q.side ≤ W ∧ q.y + q.side ≤ H) ∧
  ∀ a < W, ∀ b < H, L.countP (fun q => decide (q.Contains a b)) = 1

/-- The gcd of the sides of the squares of the list (`0` for the empty list). -/
def sideGcd (L : List Square) : ℕ := L.foldr (fun q g => Nat.gcd q.side g) 0

/-- `h W H`: least number of integer squares that tile the `W × H` rectangle. -/
noncomputable def h (W H : ℕ) : ℕ := sInf {k | ∃ L, IsTiling W H L ∧ L.length = k}

/-- `f N`: least number of integer squares, with gcd `1`, that tile the `N × N` square (OEIS A005670). -/
noncomputable def f (N : ℕ) : ℕ := sInf {k | ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧ L.length = k}

end Perkins
