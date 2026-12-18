# Lean 4 proof of Theorem 2

Complete formalisation (no `sorry`, no `native_decide`) of f(N) ≤ (18/5) log₂ N + 1183997/100000 for N ≥ 2, and of
h(n, n+i) ≤ (9/5) log₂ n + 1343997/200000 for n ≥ 1, 1 ≤ i ≤ 4. Axioms used: `propext`, `Classical.choice`,
`Quot.sound`. Lean 4.37.0, Mathlib v4.37.0.

**To judge what is proved, read only `Challenge.lean`.** It is self-contained: definitions and statements.

| File | Content |
|---|---|
| `Perkins/Defs.lean` | the same definitions as in `Challenge.lean`, used by the proofs: squares, tilings by unit cells, gcd of the sides, the minima `h` and `f` |
| `Challenge.lean` | the definitions and the statements, without proofs (the `sorry`s are intended; not a default target) |
| `Solution.lean` | the same statements, proved; also that the minima `h` and `f` are attained |
| `Perkins/Tiling.lean` | area criterion, scaling, transposition, translation, filling a hole |
| `Perkins/Certificate.lean` | boolean checkers for moves and base cases, and their correctness |
| `Perkins/Induction.lean` | the strong induction, and the reduction from the square |
| `Perkins/Data/` | generated data, checked with `decide +kernel` |
| `scripts/generate_data.py` | generates `Perkins/Data/` from `../data/certificate.json`; need not be trusted |
| `scripts/replay.sh` | optional: replays the modules with `leanchecker`, one by one, under a memory cap |
| `formalization.yaml` | provenance, authorship, automation and review, in the community format |
| `STATEMENT.md`, `FIDELITY.md` | paper statement, and comparison of the Lean statement with it by an AI agent that did not see the proof |

## Build

```bash
lake exe cache get    # downloads Mathlib
lake build
```

## Compare the statements with the proofs

Comparator checks that the definitions and statements of `Challenge.lean` and `Solution.lean` agree and that only the
three axioms above are used. It runs in a sandbox (Linux, needs bubblewrap), with every bundled
kernel. Run it in a fresh clone, before `lake build`:

```bash
lake comparator --paranoid
```
