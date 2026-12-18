# Lean 4 proof of Theorem 2

Complete formalisation (no `sorry`, no `native_decide`) of f(N) ≤ 3.5024 log₂ N + 9.3 for N ≥ 2, and of
h(n, n+i) ≤ 1.7512 log₂ n + 8.72273 for n ≥ 1, 1 ≤ i ≤ 4. Axioms used: `propext`, `Classical.choice`,
`Quot.sound`. Lean 4.37.0, Mathlib v4.37.0.

**To judge what is proved, read only `Challenge.lean`.** It is self-contained: definitions and statements.

| File | Content |
|---|---|
| `Perkins/Defs.lean` | the same definitions as in `Challenge.lean`, used by the proofs: squares, tilings by unit cells, gcd of the sides, the minima `h` and `f` |
| `Challenge.lean` | the definitions and the statements, without proofs (the `sorry`s are intended; not a default target) |
| `Solution.lean` | the same statements, proved; also that the minima `h` and `f` are attained |
| `Perkins/Tiling.lean` | area criterion, scaling, transposition, translation, filling a hole |
| `Perkins/Certificate.lean` | boolean checkers for moves, explicit tilings and exceptions, and their correctness |
| `Perkins/Induction.lean` | the strong induction, the bounds for all n, and the reduction from the square |
| `Perkins/Data/` | generated data, checked with `decide +kernel` |
| `scripts/generate_data.py` | generates `Perkins/Data/` from `../data/certificate.json`, with the help of `scripts/exceptions.c` (needs a C compiler); need not be trusted |
| `scripts/replay.sh` | optional: replays the modules with `leanchecker`, one by one, under a memory cap |
| `formalization.yaml` | provenance, authorship, automation and review, in the community format |
| `STATEMENT.md`, `FIDELITY.md` | paper statement, and comparison of the Lean statement with it by an AI agent that did not see the proof |

## How the induction is organised

For each gap j from 1 to 4 and each residue of N modulo 576, the certificate gives one move: a tiling of the
N×(N+j) rectangle by a few squares and one smaller near-square rectangle, or a division by a common factor. The bound
proved by induction is h(N, N+j) ≤ 1.7512 log₂ N + Φ(j, N mod 576) + 0.26928, with max Φ = 5.13192. It is claimed for
all pairs (N, j) except 272 listed exceptions. The kernel checks that every move leads to a pair that is not an
exception, except for 13,629 listed pairs (N ≤ 7,235,280), the 272 exceptions included. Each of these has an explicit
tiling, also checked by the kernel. For the exceptions, the tiling satisfies the two weaker bounds needed for the
final statements. Tilings are stored as one integer each (`decode` in `Perkins/Certificate.lean`).

## Build

```bash
lake exe cache get    # downloads Mathlib
lake build            # about 30 minutes of CPU time
```

## Compare the statements with the proofs

Comparator checks that the definitions and statements of `Challenge.lean` and `Solution.lean` agree and that only the
three axioms above are used. It runs in a sandbox (Linux, needs bubblewrap). Run it in a fresh clone, before
`lake build`:

```bash
lake comparator
```

With `--paranoid` it also runs the other bundled kernels. On this project, `leanchecker-paranoid`, `lean4lean` and
`nanoda` accept the solution; `con-leche` exceeded our memory cap of 14 GB, so it gave no verdict and the run stopped
before `con-ron`.
