# Fidelity audit: Mrs Perkins's quilt, Theorem 2

Verdict: FAITHFUL
Lean statement file: Challenge.lean
Lean statement sha256: 23b140b0032d6b6cc89d7870f93fbdd2725c09f2d5accbb24b998391cd501343
Declarations: Perkins.f_le, Perkins.h_le, Perkins.theorem_A, Perkins.perkins_bound
Paper statement: STATEMENT.md, Theorem 2 (of PROOF.md)
Auditor: Claude Opus 5.5 (Anthropic), 2026-12-18. Proof not read.

| Item | Paper | Lean | Result | Note |
|---|---|---|---|---|
| quantifiers | For all N ≥ 2; for all n ≥ 1 and 1 ≤ i ≤ 4. | `∀ (N : ℕ), 2 ≤ N → ...`; `∀ (n : ℕ), 1 ≤ n → ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → ...` | OK | Same variables, ranges and order. The constants are explicit numerals, so no uniformity is lost. In `theorem_A` and `perkins_bound`, `∃ L` comes after all the parameters, as it should: the tiling depends on n, i or N. |
| parameters | N ≥ 2; n ≥ 1; 1 ≤ i ≤ 4. | `hN : 2 ≤ N`; `hn : 1 ≤ n`, `hi : 1 ≤ i`, `hi4 : i ≤ 4` | OK | Every binder is a range hypothesis of the paper. No extra hypothesis, no typeclass assumption, none missing. |
| junk-values | h and f are least numbers (minima that exist); log₂ of a positive integer. | `h` and `f` are `sInf` of a set of naturals; `Real.logb 2 ↑N`; real divisions `18 / 5`, `9 / 5`, `1183997 / 100000`, `1343997 / 200000` | OK | `sInf ∅ = 0` would make `f_le` and `h_le` trivial, but the sets are nonempty in the stated ranges: the W·H unit squares tile any W×H rectangle, with gcd 1 if W·H > 0. So `sInf` is an attained minimum. `theorem_A` and `perkins_bound` also give existence with no `sInf`. The logb arguments are ≥ 1 and the base is 2, so there is no junk logarithm. All denominators are nonzero numerals. No natural subtraction occurs. |
| coercions | Integer counts compared with real numbers. | `@Nat.cast Real _ (Perkins.f N)`, `@Nat.cast Real _ (Perkins.h n (n + i))`, `@Nat.cast Real _ (List.length L)`, `@Nat.cast Real _ N` | OK | Only casts ℕ → ℝ. Comparison, product, sum and quotients are in ℝ (`Real.instLE`, `HDiv Real Real Real`), so `18 / 5` is 3.6 and not 3. The only arithmetic in ℕ is `n + i`, which is exact. |
| conventions | p×q rectangle, sides parallel to the axes; log base 2; f is A005670. | Unit cell `(a, b)` with `a < W`, `b < H`; a square contains the cell if `q.x ≤ a ∧ a < q.x + q.side ∧ q.y ≤ b ∧ b < q.y + q.side`; `Real.logb 2` | OK | Cells are indexed from 0 with half-open ranges, which gives exactly W·H cells. Width and height order is immaterial, since transposing a tiling shows h(p,q) = h(q,p). `Real.logb` takes the base first. Naturals including 0 is neutralised by the lower bounds in the hypotheses. |
| definitions | Squares with positive integer sides tile the rectangle; h = least number; f = least number when the gcd of the sides is 1. | `IsTiling`: each square has `0 < q.side` and lies in the rectangle, and each cell has `List.countP ... = 1`; `sideGcd` = foldr of gcd from 0; `h W H` = sInf of the lengths of tilings; `f N` = the same with `sideGcd L = 1` | OK | Count exactly 1 gives both covering and disjoint interiors; a repeated square would count twice, so list length is the number of squares. Zero-side squares are excluded. The foldr is the gcd of all sides, and 0 for the empty list. Lean also asks for integer positions, which the paper does not mention: this is equivalent (argument below the table). The definitions printed in the packet agree with those in Challenge.lean. |
| core | Theorem 2: the bound on f, and the bound on h(n, n+i). | `f_le` and `h_le` | OK | Both parts of Theorem 2 are covered, by two separate theorems instead of one conjunction. `perkins_bound` and `theorem_A` are the existential forms. Nothing hard is assumed: no hypothesis beyond the ranges, no opaque constant; the only `sorry`s in Challenge.lean are the four theorem bodies, not definitions. |
| satisfiable | Ranges are nonempty. | `2 ≤ N`; `1 ≤ n`, `1 ≤ i`, `i ≤ 4` | OK | witness: N = 2 for `f_le` and `perkins_bound`, with L = [(0,0,1), (1,0,1), (0,1,1), (1,1,1)], gcd 1, length 4 ≤ 3.6 + 11.83997. witness: n = 1, i = 1 for `h_le` and `theorem_A`, with L = [(0,0,1), (0,1,1)], length 2 ≤ 6.719985. Checked by hand, not by a Lean `example`. |
| strength | f(N) ≤ (18/5) log₂ N + 1183997/100000; h(n, n+i) ≤ (9/5) log₂ n + 1343997/200000. | `↑(f N) ≤ 18 / 5 * Real.logb 2 ↑N + 1183997 / 100000`; `↑(h n (n + i)) ≤ 9 / 5 * Real.logb 2 ↑n + 1343997 / 200000` | OK | Same non-strict inequality, same coefficients and additive constants (11.83997 and 6.719985), same log argument (n, not n+i). Valid for all values in range, not only large ones. Each existential form implies the corresponding `_le` form, and conversely because the minimum is attained. |
| boundary | N = 2; n = 1; i = 1 and i = 4. | Same smallest cases allowed | OK | N = 2: f(2) = 4, bound 15.43997. n = 1: log₂ 1 = 0 and h(1, 1+i) = 1+i ≤ 5 ≤ 6.719985. N = 0, N = 1, n = 0 and i = 0 are excluded on both sides, so the degenerate empty rectangle is never reached. |
| neighbor | The range i ≤ 4, the range N ≥ 2 and the additive constants matter. | Each of the four statements with one change | OK | refuted, `h_le` and `theorem_A` without `i ≤ 4`: at n = 1, i = 6 every square in a 1×7 rectangle has side 1, so 7 squares are needed, but the bound is 0 + 6.719985. refuted, `perkins_bound` without `2 ≤ N`: at N = 0 only the empty list is a tiling and its `sideGcd` is 0, not 1. refuted, `f_le` with additive constant 0.39 instead of 11.83997: at N = 2 the side-2 square has gcd 2, so four unit squares are forced, f(2) = 4 > 3.6 + 0.39. The last neighbor is loose, see Not checked. All checked by hand. |

## Discrepancies and proof-transfer obligations

No RESERVATION and no FAIL. Two differences of form were examined and judged equivalent.

1. **Integer positions.** The paper asks for integer sides only; `Perkins.Square` also has natural coordinates.
   - For the upper bounds nothing has to be proved: a Lean tiling is a tiling in the paper's sense, so the paper's h and f are at most the Lean ones.
   - The two notions are in fact equal. If a square has left edge x > 0, some other square has its right edge at x, and its left edge is smaller. Descending to the boundary, x is a sum of integer sides. The same holds vertically.
2. **Two theorems instead of one.** Theorem 2 is the conjunction of `f_le` and `h_le`. A claim for the whole of Theorem 2 must cite both.

## Not checked

- **Lean runs.** I have only Read and Write. The witnesses and refutations are hand computations, not compiled `example`s.
- **Agreement of the two Lean sources.** The packet was elaborated from the module `Solution`, which I did not open. I compared its printed statements and definitions with Challenge.lean by reading; the mechanical comparison is Comparator's job.
- **Place of Theorem 2 in the paper.** I saw only the extract, so I cannot say whether PROOF.md has a stronger main theorem.
- **OEIS.** The identification of f with A005670 was not looked up; the audit uses the definition written in the extract.
- **Sharpness.** For `f_le` I refuted only a much smaller additive constant. Whether 18/5 or 11.83997 can be improved was not examined.
