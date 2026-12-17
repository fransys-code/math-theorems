# Hexagonal faces in the regular drawing of K_n

**Theorem.** For n ≥ 3, the regular drawing of K_n (a regular n-gon with all its sides and diagonals drawn as
straight segments) has a bounded hexagonal face if and only if

  n ∉ {3, 4, 5, 6, 7, 8, 10, 12, 14}.

In particular **n(6) = 15** in the notation of Problem 2 of Balko, Brötzner, Klute and Tkadlec,
*Faces in rectilinear drawings of complete graphs* ([arXiv:2507.00313](https://arxiv.org/abs/2507.00313),
European J. Combin. 2025). This settles the case k = 6 of that problem in its strong form. To our knowledge the
question was open; their Table 2 already gives 9 as the smallest n with a 6-face, and one of the two families below
extends the method of their §7. Equivalently, OEIS [A067153](https://oeis.org/A067153) vanishes exactly at
n = 6, 7, 8, 10, 12, 14 among n ≥ 6.

The full proof is in **[NOTE.md](NOTE.md)**:

| Range of n | Argument | Kind |
|---|---|---|
| odd n ≥ 9 | explicit hexagon, family A (§3) | by hand, six trigonometric identities |
| n ≥ 48 | explicit hexagon, family B (§4) | by hand; the threshold 48 comes from 25 > 24 |
| even 16 ≤ n ≤ 46 | one explicit hexagon per n (appendix, C+) | exact computation |
| n ∈ {3,…,8, 10, 12, 14} | complete enumeration of faces (appendix, C−) | exact computation |

## Status

This proof was found and written by AI agents (Claude Code with the
[Certus](https://github.com/fransys-code/certus) plugin). It was checked by several independent AI reviewers in fresh
contexts, and every computation is exact and replayable. **It has not yet been reviewed by a human
mathematician and is not formalised in a proof assistant.** Corrections and reviews are welcome via issues.

## Reproduce

Python ≥ 3.10. The proof computations use the standard library only (integers and `fractions`, no floating point in
any decision).

```sh
python3 scripts/exact/certify_face.py table          # Theorem C+: one certified hexagon for each even n, 16..46 (~2 s)
python3 scripts/exact/certify_face.py controls       # positive and negative controls of the certifier (~1 s)
python3 scripts/exact/enumerate_faces.py 3 4 5 6 7 8 10 12 14   # Theorem C−: no hexagon for these n (~2 s)
```

Supplementary checks, not needed by the proof (`pip install -r requirements.txt` for the first three):

```sh
python3 scripts/checks/identities.py                 # symbolic identities of §2–§4 (sympy)
python3 scripts/checks/lemmaP.py                     # exact bounds of Lemma P
python3 scripts/checks/geomB.py                      # numerical replay of family B, with negative controls
python3 scripts/supplementary/certify_B2.py          # independent exact certificate of Theorem B on (0, π/48]
python3 scripts/supplementary/negative_control.py    # the same certificate must fail for N = 47, 46, 40
```

## License

Code: MIT ([LICENSE](LICENSE)). Text of the note: CC BY 4.0.
