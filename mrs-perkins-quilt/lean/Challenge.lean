module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Mrs Perkins's quilt: the statements

Every `sorry` in this file is intended: the proofs are in `Solution.lean`. This file is self-contained. The
definitions are those of `Perkins/Defs.lean`, which the proofs use; Comparator checks that they agree.

`f N` is the least number of integer squares, with no common factor, that tile the `N × N` square (OEIS A005670).
`h W H` is the least number of integer squares that tile the `W × H` rectangle. The results are

* `f N ≤ (18/5) log₂ N + 11.83997` for all `N ≥ 2` (`perkins_bound`, `f_le`);
* `h n (n + i) ≤ (9/5) log₂ n + 6.719985` for all `n ≥ 1` and `1 ≤ i ≤ 4` (`theorem_A`, `h_le`).

The rectangle of width `W` and height `H` is seen as the set of unit cells `[a, a+1) × [b, b+1)` with `a < W` and
`b < H`. `h` and `f` are infima of sets of natural numbers, and `sInf ∅ = 0`. The existential statements show that
these sets are nonempty in the stated ranges, so the infima are minima.
-/

@[expose] public section

namespace Perkins

/-! ## Definitions -/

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

/-! ## Statements -/

/-- Theorem 2 for near-square rectangles, existential form. -/
theorem theorem_A (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    ∃ L : List Square, IsTiling n (n + i) L ∧
      (L.length : ℝ) ≤ 9 / 5 * Real.logb 2 n + 1343997 / 200000 := sorry

/-- Theorem 2 for squares (Mrs Perkins's quilt), existential form. -/
theorem perkins_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 18 / 5 * Real.logb 2 N + 1183997 / 100000 := sorry

/-- Theorem 2 for near-square rectangles, for the minimal number `h`. -/
theorem h_le (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    (h n (n + i) : ℝ) ≤ 9 / 5 * Real.logb 2 n + 1343997 / 200000 := sorry

/-- Theorem 2 for squares, for the minimal number `f`. -/
theorem f_le (N : ℕ) (hN : 2 ≤ N) :
    (f N : ℝ) ≤ 18 / 5 * Real.logb 2 N + 1183997 / 100000 := sorry

end Perkins
