# Fidelity audit: Mrs Perkins's quilt, Theorem 2

Verdict: FAITHFUL
Lean statement file: Challenge.lean
Lean statement sha256: 95e2a75912dcbbcd0a75a85d4bdd4d8cf8a03b03be7b0ae4775d4b494f30b09c
Declarations: Perkins.f_le, Perkins.h_le, Perkins.theorem_A, Perkins.perkins_bound
Paper statement: STATEMENT.md, Theorem 2 of PROOF.md
Auditor: Claude Opus 5.5 (Anthropic), 2026-12-18. Proof not read.

`f_le` and `h_le` are the two halves of Theorem 2, for the minimal numbers f and h. `perkins_bound` and `theorem_A` are the corresponding existential forms (a tiling within the bound exists).

| Item | Paper | Lean | Result | Note |
|---|---|---|---|---|
| quantifiers | For all N ≥ 2; for all n ≥ 1 and 1 ≤ i ≤ 4 | `∀ (N : ℕ), 2 ≤ N → ...`; `∀ (n : ℕ), 1 ≤ n → ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → ...`; in the existential forms `∃ L` comes after all of these | OK | Same variables, domains and order. The tiling L may depend on N, or on n and i, as it must. The constants are numerals, so they are uniform. |
| parameters | N ≥ 2; n ≥ 1; 1 ≤ i ≤ 4 | `hN : 2 ≤ N`; `hn : 1 ≤ n`, `hi : 1 ≤ i`, `hi4 : i ≤ 4` | OK | No extra hypothesis, no missing one, no typeclass or proposition passed as a parameter. |
| junk-values | f and h are least numbers; log₂ of a positive integer | `sInf {k ...}` on ℕ with `sInf ∅ = 0`; `Real.logb 2 ↑N`; divisions by 1250, 10, 100000 | OK | An empty set would make `f_le` and `h_le` true for the wrong reason. It is not empty in the stated ranges: the W·H unit squares tile the rectangle, and their gcd is 1. `perkins_bound` and `theorem_A` also give members. So each infimum is an attained minimum. The argument of logb is at least 1, the denominators are nonzero numerals, and there is no subtraction on ℕ. |
| coercions | Integer counts compared with real bounds | `Nat.cast (Perkins.f N)`, `Nat.cast (Perkins.h n (n + i))`, `Nat.cast (List.length L)`, `Nat.cast N`, `Nat.cast n` | OK | Read in the fully explicit form. The sum n + i is in ℕ, as an argument of h. All divisions, the product, the sum and the inequality are in ℝ: 4378 / 1250 is a real quotient, not a truncated one. |
| conventions | p×q rectangle, sides parallel to the axes, log₂, gcd of the sides | Cells (a, b) with `a < W`, `b < H`, indexed from 0; squares half-open; `Real.logb 2`; gcd of the empty list is 0 | OK | Half-open cells encode "cover, with disjoint interiors". The base of logb is its first argument, 2. Width n and height n + i match h(n, n+i), and h is symmetric by reflection anyway. The gcd of the empty list is irrelevant, since the empty list does not tile for N ≥ 1. |
| definitions | Squares with positive integer sides that tile the rectangle; h is the least number; f is the least number with gcd 1 | `Square` with `x y side : ℕ`; `IsTiling`: positive sides, squares inside the rectangle, `countP = 1` for every cell; `sideGcd` is a `foldr` of gcd from 0; `h`, `f` are `sInf` of the lengths | OK | No definition is trivial, opaque or contains the conclusion. Lean asks for integer corners, while the paper mentions only integer sides. This is equivalent: the left edge of a square is at 0 or is touched by the right edge of another square further left, so by induction every abscissa is a sum of sides; likewise for ordinates. Duplicates in the list are excluded by `countP = 1` and positive sides, so the length is the number of squares. The order of the list does not matter. |
| core | Both inequalities of Theorem 2 | `f_le` is the first, `h_le` the second; `perkins_bound` and `theorem_A` are the existential forms | OK | The whole of Theorem 2 is stated. The hard part is not assumed: no hypothesis beyond the ranges, and every project definition in the packet has a full body. |
| satisfiable | Ranges nonempty | Same ranges | OK | witness for `f_le` and `perkins_bound`: N = 3, L = [(0,0,2), (2,0,1), (2,1,1), (0,2,1), (1,2,1), (2,2,1)] written as (x, y, side); gcd 1, 6 squares, bound about 14.85. witness for `h_le` and `theorem_A`: n = 2, i = 1, L = [(0,0,2), (0,2,1), (1,2,1)]; 3 squares, bound about 10.47. Checked by hand, not in Lean. |
| strength | (4378/1250)·log₂ N + 93/10; (2189/1250)·log₂ n + 872273/100000; non-strict ≤ | `4378 / 1250 * Real.logb 2 ↑N + 93 / 10`; `2189 / 1250 * Real.logb 2 ↑n + 872273 / 100000`; `≤` | OK | Same constants, same direction, valid for all N and n in range, not only for large ones. The existential forms imply the forms for f and h, and conversely because the minima are attained. |
| boundary | Starts at N = 2, n = 1, i = 1 | Same | OK | N = 2: f(2) = 4, bound 12.8024. n = 1: the logarithm is 0 and h(1, 1+i) = 1 + i ≤ 5, bound 8.72273. N = 0, N = 1, n = 0 and i = 0 are excluded on both sides. |
| neighbor | Not stated | One change in each statement | OK | refuted, for `h_le` and `theorem_A`: replace `i ≤ 4` by `i ≤ 8`. At n = 1, i = 8, every square in a 1×9 rectangle has side 1, so each tiling has exactly 9 squares, h 1 9 = 9, and the bound is 8.72273. refuted, for `f_le` and `perkins_bound`: replace 93/10 by 4/10. At N = 2 a tiling with gcd 1 has no square of side 2 (it would be alone, with gcd 2), so it has 4 unit squares, f 2 = 4, and the bound is 3.9024. Also refuted, for `perkins_bound`: drop `2 ≤ N`. At N = 0 only the empty list tiles, and its sideGcd is 0, not 1. By hand, not in Lean. |

## Discrepancies and proof-transfer obligations

No RESERVATION and no FAIL.

Two differences of form, both harmless, with what links them to the paper:

- Integer corners: the Lean squares have coordinates in ℕ, while the paper asks only for integer sides. The short induction in the `definitions` row shows that the corners of any such tiling are integers. It is a paper argument, not part of the Lean statement.
- `sInf` for "least number": `sInf ∅ = 0` is harmless only because the sets are nonempty, which `perkins_bound` and `theorem_A` establish in the stated ranges.

Comparison of the packet with Challenge.lean, by reading: the four statements, with their binders and constants, and the definitions `Square`, `Square.Contains`, `IsTiling`, `sideGcd`, `h`, `f` agree. The packet shows the decidability instance as a term and Challenge.lean gives it by tactics; the choice of instance cannot change the value of `decide`.

## Not checked

- The sha256 was computed by the requester and not recomputed here. The packet itself has `Lean statement sha256: MISSING`.
- The packet was elaborated from the module `Solution` with `--no-build`, so the tool did not check the compiled statements against the source file. The agreement with Challenge.lean was checked only by reading, not by Lean or Comparator.
- No Lean code was run. The witnesses and the refuted neighbors are hand computations.
- The proofs, the axioms they use (the packet has no `#print axioms` output), and whether they compile. The `sorry`s in Challenge.lean are placeholders for the statements.
- PROOF.md was not opened, so it was not checked that STATEMENT.md reproduces its Theorem 2 exactly.
- Mathlib constants (`Real.logb`, `sInf` on ℕ, `List.countP`) were taken with their usual meaning; their sources were not read.
- The identification of f with OEIS A005670 was not checked against the OEIS entry.
