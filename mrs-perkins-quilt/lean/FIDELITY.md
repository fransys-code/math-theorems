# Fidelity audit: logarithmic upper bounds for Mrs Perkins's quilt and near-square rectangles

Verdict: FAITHFUL
Lean statement file: Challenge.lean
Lean statement sha256: 6811397280ac6746b2d81f21c0e6a7760290f6ce80bf3287c7e908ec38fa52ef
Declarations: Perkins.f_le, Perkins.h_le, Perkins.theorem_A, Perkins.perkins_bound
Paper statement: STATEMENT.md, Theorem 2
Auditor: Claude (Anthropic), 2026-12-18. Proof not read.

This report compares the meaning of the Lean statements with the meaning of the paper statement. It says nothing about the proof.

**Paper statement.** All squares and rectangles have positive integer sides, parallel to the axes. h(p, q) is the least number of squares that tile a p×q rectangle. f(N) is the least number of squares that tile the N×N square when the sides of the squares have greatest common divisor 1 (OEIS A005670). *Theorem 2.* For all N ≥ 2, f(N) ≤ (18/5)·log₂ N + 1183997/100000. Moreover, for all n ≥ 1 and 1 ≤ i ≤ 4, h(n, n+i) ≤ (9/5)·log₂ n + 1343997/200000.

**Lean statements.**

```lean
theorem f_le (N : ℕ) (hN : 2 ≤ N) :
    (f N : ℝ) ≤ 18 / 5 * Real.logb 2 N + 1183997 / 100000
theorem h_le (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    (h n (n + i) : ℝ) ≤ 9 / 5 * Real.logb 2 n + 1343997 / 200000
theorem perkins_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ L : List Square, IsTiling N N L ∧ sideGcd L = 1 ∧
      (L.length : ℝ) ≤ 18 / 5 * Real.logb 2 N + 1183997 / 100000
theorem theorem_A (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4) :
    ∃ L : List Square, IsTiling n (n + i) L ∧
      (L.length : ℝ) ≤ 9 / 5 * Real.logb 2 n + 1343997 / 200000
```

**Lean definitions** (from Perkins/Defs.lean).

```lean
structure Square where
  x : ℕ
  y : ℕ
  side : ℕ
def Square.Contains (q : Square) (a b : ℕ) : Prop :=
  q.x ≤ a ∧ a < q.x + q.side ∧ q.y ≤ b ∧ b < q.y + q.side
def IsTiling (W H : ℕ) (L : List Square) : Prop :=
  (∀ q ∈ L, 0 < q.side ∧ q.x + q.side ≤ W ∧ q.y + q.side ≤ H) ∧
  ∀ a < W, ∀ b < H, L.countP (fun q => decide (q.Contains a b)) = 1
def sideGcd (L : List Square) : ℕ := L.foldr (fun q g => Nat.gcd q.side g) 0
noncomputable def h (W H : ℕ) : ℕ := sInf {k | ∃ L, IsTiling W H L ∧ L.length = k}
noncomputable def f (N : ℕ) : ℕ := sInf {k | ∃ L, IsTiling N N L ∧ sideGcd L = 1 ∧ L.length = k}
```

| Item | Paper | Lean | Result | Note |
|---|---|---|---|---|
| quantifiers | for all N ≥ 2; for all n ≥ 1 and 1 ≤ i ≤ 4 | `(N : ℕ) (hN : 2 ≤ N)`; `(n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : 1 ≤ i) (hi4 : i ≤ 4)` | OK | All variables are natural numbers and universally quantified. In the existential forms the tiling `L` is chosen after N, or after n and i, as it should be. The constants are explicit numerals, so no constant depends on a variable. |
| parameters | N ≥ 2; n ≥ 1; 1 ≤ i ≤ 4 | `2 ≤ N`; `1 ≤ n`, `1 ≤ i`, `i ≤ 4` | OK | No extra hypothesis and none missing. No auxiliary lemma, computation or existence result is passed as a parameter. |
| junk-values | f and h are minima; log₂ of a positive integer | `sInf` on a set of naturals (0 on the empty set); `Real.logb 2 N` (0 at N = 0); real division by numerals | OK | The sets under `sInf` are never empty in the stated range: the W×H unit squares form a tiling, with gcd 1 when W, H ≥ 1. So `f N` and `h n (n+i)` are attained minima, not the junk value 0. The junk value `f 0 = 0` is excluded by `2 ≤ N`, `logb 2 0` is excluded by the hypotheses, and the denominators 5, 100000, 200000 are nonzero. No subtraction occurs. `theorem_A` and `perkins_bound` do not use `sInf` at all. |
| coercions | integer counts compared with real numbers | `Nat.cast` from ℕ to ℝ applied to `f N`, `h n (n + i)`, `L.length`, and to N or n inside `logb` | OK | The fully explicit form shows the divisions 18/5, 9/5, 1183997/100000 and 1343997/200000 are in ℝ, with no truncated natural division. Only `n + i` is computed in ℕ, which is exact. |
| conventions | p×q rectangle, sides parallel to the axes, log₂ | width `W`, height `H`, cells (a, b) with `a < W`, `b < H`, rectangle placed with lower left corner at (0, 0); `Real.logb 2` | OK | Cells are half-open unit squares, so shared edges do not count as overlap. Placing the corner at the origin is a translation. The order of width and height is immaterial by reflection. `Real.logb 2` is the base 2 logarithm. ℕ contains 0, but the hypotheses exclude it. |
| definitions | tiling by squares with positive integer sides; least number of squares; gcd of the sides equal to 1 | `IsTiling`, `sideGcd`, `h`, `f` as quoted above | OK | Positive sides, inclusion in the rectangle, and each unit cell in exactly one list entry (counted with multiplicity) together mean: cover without overlap. `sideGcd` is the usual gcd, 0 for the empty list. `List.length` counts the squares. Lean requires integer corners, which the paper does not say; this loses nothing, see remark 1 below the table. No definition contains the conclusion. |
| core | Theorem 2: both inequalities | `f_le` is the first inequality, `h_le` the second | OK | Both halves of the theorem are stated in full, for the minima themselves. `perkins_bound` and `theorem_A` are the equivalent existential forms, see remark 2. The definitions are concrete; nothing is assumed, opaque or left undefined. |
| satisfiable | N ≥ 2; n ≥ 1, 1 ≤ i ≤ 4 | same | OK | witness: N = 2, with the four unit squares ⟨0,0,1⟩, ⟨1,0,1⟩, ⟨0,1,1⟩, ⟨1,1,1⟩, which tile 2×2 with gcd 1, and 4 ≤ 18/5 + 1183997/100000 = 15.43997. For rectangles: n = 1, i = 1, with ⟨0,0,1⟩, ⟨0,1,1⟩, and 2 ≤ 1343997/200000 = 6.719985. Checked by hand, not as a Lean `example`. |
| strength | ≤ with constants 18/5, 1183997/100000, 9/5, 1343997/200000 | same relation, same four constants | OK | Same direction, same explicit constants, valid for every N ≥ 2 and every n ≥ 1, not only for large values. The statement is an upper bound only; it claims neither optimality nor a lower bound, and neither does the paper. |
| boundary | smallest cases N = 2 and n = 1 | same smallest cases | OK | N = 2: f(2) = 4 and the bound is 15.43997. n = 1: h(1, 1+i) = 1+i ≤ 5 and the bound is 6.719985, since log₂ 1 = 0. N = 0, N = 1 and n = 0 are outside the range of both the paper and the Lean. |
| neighbor | the bound depends on i ≤ 4, on the additive constants and on the gcd condition | hypotheses `i ≤ 4`, `2 ≤ N`; constants 1343997/200000 and 1183997/100000 | OK | refuted: (a) `h_le` and `theorem_A` with `i ≤ 4` replaced by `i ≤ 6` fail at n = 1, i = 6: h(1,7) = 7 > 6.719985. (b) The same two statements with 1343997/200000 = 6.719985 replaced by 499/100 fail at n = 1, i = 4: h(1,5) = 5 > 4.99. (c) `f_le` and `perkins_bound` with 1183997/100000 replaced by 39/100 fail at N = 2: f(2) = 4 > 18/5 + 39/100 = 3.99. (d) `perkins_bound` without `2 ≤ N` fails at N = 0. Full justifications below. (a) and (b) are close to the statement; (c) is far from the stated constant, but shows that the gcd condition is active. |

## Justification of the refuted neighbors

All computations use the Lean definitions quoted above.

- **h(1, m) = m for m ≥ 1.** In a tiling of 1×m, each square has `0 < side` and `x + side ≤ 1`, so x = 0 and side = 1. Each square therefore contains exactly one cell of the rectangle. Each of the m cells lies in exactly one entry of the list, so the list has length m. The m unit squares do form a tiling. With m = 7 and m = 5 this gives (a) and (b), because `Real.logb 2 1 = 0` and the bound at n = 1 is just the additive constant.
- **f(2) = 4.** In a tiling of 2×2, each side is 1 or 2. If some square has side 2, then `x + 2 ≤ 2` and `y + 2 ≤ 2` put it at (0, 0) and it contains all four cells. Any further entry of the list would contain a cell already covered, so the list has one entry and `sideGcd` is 2, not 1. Hence all sides are 1, each square contains exactly one cell, and the length is 4. The four unit squares do tile with gcd 1. Since `Real.logb 2 2 = 1`, every additive constant below 2/5 is refuted at N = 2, in particular 39/100. Without the gcd condition the minimum at N = 2 would be 1 and this refutation would disappear, so the condition has an effect.
- **`perkins_bound` at N = 0.** A square of a tiling of 0×0 would satisfy `0 < side` and `x + side ≤ 0`, which is impossible. So the list is empty and `sideGcd` is 0, not 1: no tiling with gcd 1 exists. (For `f_le`, removing `2 ≤ N` gives a statement that remains true at N = 0, but only through the junk value `f 0 = 0`; the hypothesis excludes this case.)

## Discrepancies and proof-transfer obligations

No item is marked RESERVATION or FAIL. Two differences of formulation remain; both are harmless for the following elementary reasons, which were checked by hand and not in Lean.

1. **Integer corners.** The paper requires integer sides but does not mention the positions of the squares. Lean requires integer corners. The two notions agree for a rectangle with corner at (0, 0). Take a square q of a tiling whose left edge is at abscissa x > 0. Choose a height strictly inside the vertical range of q and different from the heights of all horizontal edges. Just to the left of q at this height lies another square q'; its right edge is at abscissa exactly x, otherwise q and q' would overlap. So x is the left abscissa of q' plus the integer side of q', and the left abscissa of q' is strictly smaller than x. There are finitely many squares, so repeating this ends at abscissa 0, and x is a sum of integers. The same argument applies to ordinates. Hence `h` and `f` are the minima of the paper.
2. **Minimum form and existential form.** A tiling given by `perkins_bound` or `theorem_A` bounds the minimum, which gives `f_le` and `h_le`. Conversely, the sets of lengths are nonempty (unit squares), so the minimum is attained by a tiling, which gives the existential forms. The existential forms confirm that the bounds do not rest on the convention `sInf ∅ = 0`.

For a public announcement: the exact constants are 11.83997 for squares and 6.719985 for rectangles. Rounding them up (11.84 and 6.72) is justified by the Lean statement; rounding them down is not.

## Not checked

- The proof, its axioms and its compilation: outside the scope of this audit. The `sorry`s in Challenge.lean are placeholders for the proofs, not part of the statements.
- The elaborated forms in the audit material were printed from the module that contains the proofs, which was not opened. They agree, by reading, with the statements in Challenge.lean; the automated comparison of the two modules is a separate check.
- The sha256 in the header was supplied with the audit request and was not recomputed.
- The refutations, the witnesses and remarks 1 and 2 were verified by hand, not compiled in Lean.
- OEIS A005670 was not consulted; `f` was compared with the definition written in the paper statement.
- Library definitions (`Real.logb`, `sInf` on ℕ, `List.countP`, `Nat.gcd`) were taken with their standard Mathlib and core meaning; their source was not among the files provided.
- Whether the constants 18/5 and 9/5, or the additive constants, can be improved. The paper statement makes no claim about this.
- Novelty of the result and its position relative to the literature.
