# Fidelity audit: spiral tilings, constant π ln 2 / G

Verdict: FAITHFUL
Lean statement file: ChallengeSpiral.lean
Lean statement sha256: ba4c52260c8a0d3f4e7b3e1144c8b27ad8bb71be8cd8828babb4dc227a192539
Declarations: Perkins.Spiral.infinitely_many, Perkins.Spiral.liminf_le, Perkins.Spiral.explicit_square
Paper statement: STATEMENT.md, Theorem, points 1, 2, 3 (in this order)
Auditor: Claude Opus 5.5 (Anthropic), 2026-12-19. Proof not read.

Below, S denotes the Lean term `∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2`. (1), (2), (3) denote the three points of the theorem and the three Lean declarations.

| Item | Paper | Lean | Result | Note |
|---|---|---|---|---|
| quantifiers | (1) for every ε > 0, infinitely many N; (2) no variable; (3) for every n ≥ 2 there is N ≥ 2 | (1) `(ε : ℝ) (hε : 0 < ε) (N₀ : ℕ) : ∃ N, N₀ ≤ N ∧ ∃ L, ...`; (3) `(n : ℕ) (hn : 2 ≤ n) : ∃ N : ℕ, 2 ≤ N ∧ (∃ L, ...) ∧ ...` | OK | A set of naturals is infinite iff it is unbounded, so "for all N₀ there is N ≥ N₀" is exactly "infinitely many N", for each fixed ε. N may depend on ε and N₀, as in the paper. In (3) the tiling and the size bound concern the same N. |
| parameters | (1) ε > 0; (2) none; (3) n ≥ 2 | (1) `hε : 0 < ε`, plus the bound variable `N₀`; (2) none; (3) `hn : 2 ≤ n` | OK | No extra hypothesis and none missing. `N₀` only encodes "infinitely many". Nothing about spirals, networks or summability is assumed. |
| junk-values | f(N) and the quotient are meant for large N; G is a convergent series | `sInf` in `f`, `logb` at 0 and 1, division by `logb`, `tsum`, `Real.log` | OK | `sInf`: for N ≥ 1 the N² unit squares form a tiling of gcd 1, so the set is nonempty and f(N) is a true minimum, at least 1. For N = 0 the set is empty and f 0 = 0 (junk). The quotient is junk (equal to 0) only at N = 0 and N = 1, which `atTop` ignores. In (1), N = 0 is impossible (only the empty list tiles, with gcd 0) and N = 1 is impossible (a nonempty list, right side 0), so no junk witness exists. `tsum`: the series is absolutely convergent (terms bounded by 1/(2k+1)²), so S is its real sum, not the default 0; S ≥ 1 − 1/9 > 0, so the division by S is genuine. In (3), N ≥ 2 and n ≥ 2, so every logarithm has a positive argument. |
| coercions | Real inequalities between integer quantities | `(L.length : ℝ)`, `(n : ℝ)`, `(k : ℝ)`, `(N : ℝ)`, `(f N : ℝ)`; `ℝ → EReal` in (2) | OK | Explicit form read in full: every sum, product, power, difference and quotient is computed in ℝ after the cast of the variables; exponents 2, 3, 19 and k are naturals. There is no subtraction or division in ℕ. In (2) the division is done in ℝ and its finite value is then sent to `EReal`; no arithmetic is done in `EReal`. |
| conventions | log₂, ln, arsinh, G = 1 − 1/9 + 1/25 − ... | `Real.logb 2`, `Real.log`, `Real.arsinh`, S indexed from k = 0 | OK | S starts with 1, −1/9, 1/25, as in the paper; `(-1 : ℝ) ^ k` is the power of −1, not the opposite of 1 ^ k. Operator priority checked on the explicit form: the constant is (π · ln 2) / S, then + ε, then times log₂ N; `4 * S / Real.pi * n ^ 2` is ((4 · S) / π) · n². The unconditional sum equals the usual ordered sum by absolute convergence. Decimals: 15623/10000 = 1.5623 and 680033/100000 = 6.80033. |
| definitions | Tiling by axis-parallel squares with positive integer sides; no common factor; f(N) least number of squares | `IsTiling`, `sideGcd`, `f` in `Defs.lean`; `Filter.liminf` in `EReal` | OK | `IsTiling`: positive sides, squares inside the rectangle, each unit cell in exactly one entry of the list, counted with multiplicity, so no overlap, no gap, no duplicate. Integer positions are not a restriction: the left side of a tile lies on the boundary or on the right side of another tile, so by induction all positions are integers; same for heights. `sideGcd` is the gcd of all sides (0 for the empty list), so `sideGcd L = 1` means no common factor. `L.length` is the number of squares. `EReal` is a complete lattice, so `liminf` is the true lower limit in [−∞, +∞]. No definition contains a conclusion. |
| core | The theorem, points 1 to 3 | Three theorems, one per point | OK | All three points are stated in full, with no hard part passed as a hypothesis or hidden in an opaque constant. The `sorry` in this file are the intended placeholders of a statement file. The approximation π ln 2 / G ≈ 2.3774 is a remark of the paper outside the theorem; it is not a Lean statement. |
| satisfiable | ε > 0; n ≥ 2 | `0 < ε`; `2 ≤ n` | OK | witness: ε = 1, N₀ = 0 for (1); n = 2 for (3); (2) has no hypothesis. Not compiled as Lean examples. |
| strength | (1) at most (π ln 2 / G + ε) log₂ N; (2) lim inf ≤ π ln 2 / G; (3) the stated count and the stated lower bound on ln N | Same inequalities, all non-strict, with the same constants | OK | Every term of (3) compared one by one: 4n², 2n(1.5623 log₂(n³+1) + 6.80033), + 2; (4G/π)n², (2 arsinh 1 + ln 2)n, n ln(2¹⁹n³). Consistency: the leading terms of (3) give the ratio 4 ln 2 / (4G/π) = π ln 2 / G, the constant of (1) and (2). |
| boundary | N → ∞; n ≥ 2; N ≥ 2 | Same ranges; N = 0 and N = 1 discussed under junk-values | OK | At n = 2 the count bound is about 65.01 and the lower bound on ln N is about −30.7, so N = 2 with four unit squares satisfies (3). The lower bound on ln N stays negative up to n = 21 and is about 16.7 at n = 22. The paper statement is equally weak there: this is a property of the theorem, not a gap between paper and Lean. |
| neighbor | ε > 0, the constants and n ≥ 2 matter | Statements with one change, under the Lean definitions | OK | refuted: (3) without `hn`, at n = 0: at most 2 squares must tile an N×N square with N ≥ 2 and gcd 1. The empty list has gcd 0; one square has side N, gcd N ≥ 2; with two squares, one contains two corner cells, so it has side N and the other overlaps it. (1) without `hε`, at ε = −3, N₀ = 1: the right side is ≤ 0, so L is empty and its gcd is 0, not 1. (2) with the constant replaced by 0.99: false, since f(N) ≥ log₂ N for N ≥ 2 (see below). Not compiled as Lean examples. |

## Discrepancies and proof-transfer obligations

There is no RESERVATION and no FAIL, hence no transfer obligation. Four facts used above to identify the Lean statement with the paper statement are elementary, and are argued here, not checked in Lean:

- the positions of the squares in a tiling of the N×N square by integer squares are integers;
- the set defining f(N) is nonempty for N ≥ 1 (unit squares);
- the series S converges absolutely and its sum is Catalan's constant, by definition of that constant;
- an unbounded set of naturals is infinite, and conversely.

Closer neighbors, refuted with the classical bound f(N) ≥ log₂ N. This bound comes from the electrical network of a tiling (Brooks, Smith, Stone, Tutte): a tiling of gcd 1 by k squares gives a network with k edges, and N divides its number of spanning trees, which is at most 2^k. It is cited here, not checked in Lean.

- (1) with ε = −1.4 (constant about 0.977) and N₀ = 2 is false.
- (2) with any constant below 1 is false.
- (3) with the division by π removed (4G n² instead of (4G/π) n²) is false at n = 1000: it would require ln N ≥ 3 627 000, while the count bound gives ln N ≤ 2 847 000.
- (3) with "for every N ≥ 2" instead of "there is N ≥ 2" (size bound kept) is false at n = 2, N = 2^66: at least 66 squares are needed, and the bound allows 65.

These neighbors do not show that π ln 2 / G is optimal; the paper statement does not claim it.

Editorial remark, without effect on the verdict: the header of `Defs.lean` refers to `Challenge.lean`, whereas the statement file audited here is `ChallengeSpiral.lean`.

## Not checked

- The sha256 was copied from the file `SHA256`, which gives it for `mrs-perkins-quilt/bounds/lean/spiral/ChallengeSpiral.lean` in the publication repository. The auditor cannot compute a hash and did not compare that file with the copy audited here.
- The explicit form was produced from a file named `Forme.lean`, not directly from `ChallengeSpiral.lean`. The three elaborated statements agree with the source text of `ChallengeSpiral.lean`.
- The explicit form does not print the project definitions. They were read in the source `Defs.lean`; that this file is the imported module `PerkinsV4.Defs` was taken from the caller.
- Mathlib definitions (`liminf`, `tsum`, `SummationFilter.unconditional`, `Real.logb`, `Real.arsinh`, `EReal`) were not in the material; they were judged from their known meaning.
- Numerical values were computed by hand. No Lean command was run. Whether the theorems are proved, and with which axioms, is outside this audit.
