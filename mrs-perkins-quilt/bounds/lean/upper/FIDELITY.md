# Fidelity audit: Mrs Perkins 3.1246 and near-square rectangles 1.5623

Verdict: FAITHFUL
Lean statement file: Challenge.lean
Lean statement sha256: 3827f42a901f9d116dcf8c496a926da58ee716b14dbc9dffb741852df572621d
Declarations: Perkins.f_le, Perkins.h_le, Perkins.theorem_A, Perkins.perkins_bound
Paper statement: STATEMENT.md, unnumbered Theorem (two sentences: bound on f, bound on h)
Auditor: Claude Opus 5.5 (Anthropic), 2026-12-19. Proof not read.

Packet: the `PACKET.md` read for this audit was elaborated from the compiled module `Solution`. The requester reports having
compared it by diff with the version elaborated from `Challenge`: only the header and the module name differ; statements, explicit
forms and definitions are identical. That comparison was made by the requester, not by the auditor.

| Item | Paper | Lean | Result | Note |
|---|---|---|---|---|
| quantifiers | For all N ≥ 2; for all n ≥ 1 and 1 ≤ i ≤ 4 | `∀ (N : ℕ), 2 ≤ N → ...`; `∀ (n : ℕ), 1 ≤ n → ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → ...` | OK | Same variables, all in ℕ. In `theorem_A` and `perkins_bound` the list `L` is quantified after N, resp. after n and i, so the tiling may depend on them, as intended. |
| parameters | N ≥ 2; n ≥ 1, 1 ≤ i ≤ 4 | `hN : 2 ≤ N`; `hn : 1 ≤ n`, `hi : 1 ≤ i`, `hi4 : i ≤ 4` | OK | One-to-one with the paper. No extra hypothesis, no typeclass or structure argument carrying mathematical content. |
| junk-values | h and f are minima, log₂ of a positive integer | `sInf` on ℕ (0 on the empty set), `Real.logb 2 ↑n` (0 at n = 0), real division by the literals 5000, 10000, 50000, 100000 | OK | `sInf ∅ = 0` would make `f_le` and `h_le` true for the wrong reason, but neither set is empty in the stated range: the W·H unit squares tile W × H, and their `sideGcd` is 1 when N ≥ 1. The argument of `logb` is ≥ 1 and the base is 2. Denominators are nonzero literals. Junk does occur at N = 0 (`f 0 = 0`, since the only tiling is `[]` and `sideGcd [] = 0`), which `2 ≤ N` excludes. |
| coercions | Count compared with a real bound | `(Nat.cast (Perkins.f N) : ℝ)`, `(Nat.cast (Perkins.h n (n + i)) : ℝ)`, `(Nat.cast L.length : ℝ)`, `Real.logb 2 (Nat.cast N)` | OK | The only ℕ arithmetic is `n + i`, done before the cast as an argument of `h` or `IsTiling`, as intended. Quotients, product, sum and inequality are all in ℝ (`HDiv.hDiv Real Real Real`), so there is no truncated division. Parsing is `(15623/5000) * logb 2 N + 623803/50000`. |
| conventions | p × q rectangle, sides parallel to the axes, log base 2 | `IsTiling W H L` with cells `a < W`, `b < H`; `Contains` half-open: `q.x ≤ a ∧ a < q.x + q.side` | OK | Cells are indexed from 0 and half-open, so a square of side s covers exactly s × s cells. Width n and height n+i match h(n, n+i); swapping the axes gives the same count. Constants: 15623/5000 = 3.1246, 623803/50000 = 12.47606, 15623/10000 = 1.5623, 680033/100000 = 6.80033, all exact. |
| definitions | Tiling by squares with positive integer sides; h least number of squares; f least number with gcd of sides equal to 1 | `IsTiling`: each square has `0 < q.side` and fits in W × H, and each cell has `List.countP ... L = 1`; `h = sInf {k, ∃ L, IsTiling W H L ∧ L.length = k}`; `f` adds `sideGcd L = 1`; `sideGcd = List.foldr gcd 0` | OK | Exactly-once covering of unit cells is equivalent to a tiling with disjoint interiors when positions are integers. Lean requires integer positions, the paper only integer sides; this loses nothing: if a tile has left edge x > 0, some tile has its right edge at x, so x = x' + s' and by induction x is a sum of integer sides (same for y). A square listed twice would give count ≥ 2, so `L.length` is the number of tiles. `foldr gcd 0` is the usual gcd. The fields of `Square.mk` are x, y, side, in that order. No definition contains the conclusion. |
| core | Both bounds, on f and on h | `f_le` and `h_le` state them literally; `perkins_bound` and `theorem_A` give the tilings | OK | Both sentences of the theorem are covered with their full ranges. Nothing is assumed: no hypothesis beyond the ranges, no opaque constant in the definitions shown. The `sorry` in `Challenge.lean` are the intended placeholders of the statement file. |
| satisfiable | N ≥ 2; n ≥ 1, 1 ≤ i ≤ 4 | same | OK | witness for `f_le` and `perkins_bound`: N = 2, L = [⟨0,0,1⟩, ⟨1,0,1⟩, ⟨0,1,1⟩, ⟨1,1,1⟩], `sideGcd L = 1`, length 4 ≤ 3.1246 + 12.47606 = 15.60066. witness for `h_le` and `theorem_A`: n = 2, i = 1, L = [⟨0,0,2⟩, ⟨0,2,1⟩, ⟨1,2,1⟩], a tiling of 2 × 3, length 3 ≤ 1.5623 + 6.80033 = 8.36263. Checked by hand, not with lean_check. |
| strength | ≤ with explicit constants, for all N ≥ 2, resp. all n ≥ 1 | ≤ with the same constants, same ranges | OK | `perkins_bound` is equivalent to `f_le`, and `theorem_A` to `h_le`: a tiling of length k gives `sInf ≤ k`, and conversely a nonempty set of naturals contains its `sInf`. No "for large N", no hidden constant. |
| boundary | N ≥ 2 and n ≥ 1 | N ≥ 2 and n ≥ 1 | OK | N = 2: f(2) = 4 ≤ 15.60066. n = 1: the log term is 0 and h(1, 1+i) = 1+i ≤ 5 ≤ 6.80033. The empty list is excluded: a W × H rectangle with W, H ≥ 1 has a cell to cover. N = 0 and n = 0, where junk values appear, are outside the range on both sides. |
| neighbor | Bounds that can fail | see note | OK | `f_le`, refuted: replace 12.47606 by 1. At N = 3, the side-3 square alone has gcd 3, so all sides are ≤ 2; two side-2 squares both contain cell (1,1), so there is at most one and f 3 = 1 + 5 = 6, while 3.1246·log₂3 + 1 < 5.953. `perkins_bound`, refuted: drop `2 ≤ N`. At N = 0 no square has 0 < side ≤ 0, so L = [], `sideGcd [] = 0 ≠ 1`. `h_le`, refuted: replace `i ≤ 4` by `i ≤ 6`. At n = 1, i = 6, every square has side 1, so h 1 7 = 7 > 6.80033. `theorem_A`, refuted: same change, same values, every tiling of 1 × 7 has length 7 > 6.80033. All checked by hand, not with lean_check. |

## Discrepancies and proof-transfer obligations

No RESERVATION and no FAIL. Two remarks that do not affect the table:

1. Integer positions. Lean places squares at natural-number coordinates; the paper extract only says the sides are integers. The
   equivalence is the short induction given in the `definitions` row. The article should contain that sentence, or say that squares
   are placed on the integer grid.
2. Further neighbors.
   - `f_le` without `2 ≤ N` adds only N = 0 and N = 1, where it still holds: f 1 = 1, and f 0 = 0 only because of junk values.
     Hence the choice of another neighbor for it.
   - The additive constant of `h_le` cannot go below 5 (n = 1, i = 4, h 1 5 = 5).
   - In `perkins_bound`, replacing `sideGcd L = 1` by "all sides equal 1" is refuted at N = 5: 25 squares, while
     3.1246·log₂5 + 12.47606 < 19.74.
   - The refuted neighbor of `f_le` is far from the stated additive constant (1 against 12.47606). It shows that the statement can
     fail, not that the constants are close to optimal.

## Not checked

- The `Challenge` version of the packet. I read only the `Solution` version; its equality with the `Challenge` version rests on the
  requester's diff (see "Packet" above). I compared the four statements of the packet with the text of `Challenge.lean` by reading.
  I was not given the source of `PerkinsV4.Defs`; the definitions were read in the packet's `#print` form.
- The sha256 above is the requester's. The packet has no `Lean statement sha256:` line, so nothing in it ties it to this hash.
- `STATEMENT.md` is a short extract. I did not compare it with the article.
- The witnesses and refutations are hand computations; no Lean `example` was supplied or run.
- Axioms, and whether the proofs compile, are outside this audit.

## Requester's note (not written by the auditor)

A second packet was elaborated from the module `Challenge`; `diff` shows that only the header and the module names differ from the packet read by the auditor.
Statements, explicit forms and definitions are identical.
