# More than n points of the n × n × n grid with no four coplanar

## Statement

For large n, the grid [n]³ = {0, …, n−1}³ contains at least (1.2656 − o(1))·n points with no four in a common plane. Such a set also has no three collinear points. The constant obtained by this proof is (13173/10240)·(2/2.1)^{1/3} = 1.26567… ; it is a lower bound and is not claimed to be optimal.

The proof is in `PROOF.md`. One part is computer assisted.

## Context

- **Upper bound.** 3n, because each of the n planes z = const contains at most three points. We found nothing better.
- **Earlier lower bound.** n − o(n), from the moment curve (x, x², x³) modulo a prime. This is the best earlier bound that we found.
- **A related theorem.** Ghosal, Goenka, Grebennikov, Keevash, Kwan and Pham (arXiv:2607.05255) obtain (4−η)n points with at most four on a plane. Their theorem does not cover "at most three on a plane".
- **Method.** The method is known in dimension 2 ("no three collinear" in the plane grid). We adapt T. Prellberg's Theorem 2 (arXiv:2612.12629): one trial per site, arbitrary order, two inequalities. He builds on earlier public work: agolkjaoi's repository, public since 9 November 2026 (compensation on short lines, mixed moments, weights saved at retirement), and radon_spectrist's rStation papers 133 and 135 (wavefront order, blocking by earlier points only). Related: CptDaviJones announces a Lean formalisation of a sweep theorem, in dimension 2 only. See `PROOF.md`, Section 2.
- **Novelty.** We found no earlier statement of a constant larger than 1 for this problem, and no earlier transfer of the ordered sweep to dimension 3. Only this transfer appears to be new. This describes searches made on 2026-12-18, not the state of the world. They covered the web, arXiv, OEIS, OpenAlex, Semantic Scholar, zbMATH, Zenodo, GitHub, MathOverflow and rStation. Some queries were inconclusive (API failures, incomplete results). Seminars, the Lean Zulip and social networks were not searched. The topic is very active, so the search should be repeated before any announcement.

## Status

- The proof was **written and reviewed by AI agents only**. No human mathematician has checked it.
- It is **not formalised in Lean** or in another proof assistant.
- The computation was certified by two programs. The second was written independently and uses directed rounding. Both use the same mathematical enclosures (`PROOF.md`, Section 12), and both were written by AI agents.
- The term o(1) is not explicit. The proof gives no value of n from which the bound holds; such a value would be enormous.

`PROOF.md`, Section 16, lists the points to check first.

## Files

| file | content |
|---|---|
| `PROOF.md` | complete proof |
| `verify/run.sh` | runs all checks |
| `verify/certify.c` | first verifier of the bound T ≤ τ (double precision with explicit rounding allowance) |
| `verify/ver.c` | second verifier (directed rounding, all cells, no symmetry) |
| `verify/planes.py`, `verify/planes2.py` | two exact computations of the largest plane mass |
| `verify/tables/uniform8.txt` | uniform density, cells ordered from the centre outwards |
| `verify/tables/seven.txt` | density with seven nonzero integers, lexicographic order |
| `verify/logs/full.log` | output of the full run |

Format of a table: q and the denominator, then q³ integers (density times denominator), then q³ integers (rank of the cell).

## How to run the checks

Requirements: Linux, gcc with OpenMP, a processor with AVX2, python3 (standard library only).

    cd verify
    ./run.sh                    # quick: uniform density, T ≤ 1.6, constant 1.0772
    THREADS=6 ./run.sh full     # also the seven-integer density, T ≤ 2.1, constant 1.2656

The quick check takes less than a minute. The full check took 23 minutes with 6 threads on a busy machine, with 113 MB of memory. The script ends with `ALL CHECKS PASSED` and exit status 0 if every check succeeds. The second verifier needs a large stack; the script raises the limit.

## References: what was read and what was not

"Read" means that the source was opened and the relevant passage was read, not always the whole document.

**Read**

- T. Prellberg, *A discrete wavefront construction for the no-three-in-line problem*, [arXiv:2612.12629](https://arxiv.org/abs/2612.12629). Read in full. Every step that we reuse is proved again in `PROOF.md`.
- A. Pór, D. R. Wood, [*No-three-in-line-in-3D*](https://users.monash.edu/~davidwo/papers/PorWood-No3InLine3D-Algo07.pdf): introduction. Source for the bound n − o(n) and its attribution, and for the upper bound 3n.
- H. Lefmann, [*Extensions of the No-Three-In-Line Problem*](https://www.tu-chemnitz.de/informatik/ThIS/downloads/publications/lefmann_no_three_submitted.pdf): beginning.
- A. Suk, J. Zeng, [arXiv:2211.15968](https://arxiv.org/abs/2211.15968): passages on the grid.
- Ghosal, Goenka, Keevash, [arXiv:2509.06935](https://arxiv.org/abs/2509.06935): introduction, Section 3, conclusion.
- Dong, Xu, [arXiv:2506.18113](https://arxiv.org/abs/2506.18113): introduction.
- Ghosal, Goenka, Grebennikov, Keevash, Kwan, Pham, [arXiv:2607.05255](https://arxiv.org/abs/2607.05255): Sections 1 and 5. Their Theorem 1.4 gives (4−η)n points with at most four on a plane. It needs k ≥ d+1, so it does not cover "at most three on a plane".
- A. Kudriashov, [note on Zenodo](https://doi.org/10.5281/zenodo.22023079), on finite configurations. The article [arXiv:2609.25133](https://arxiv.org/abs/2609.25133) was only skimmed.

**Read in part only (summary or word search); proofs not checked**

- The repository [agolkjaoi/no-three-in-line-lean](https://github.com/agolkjaoi/no-three-in-line-lean): overview read, text files searched. radon_spectrist's rStation papers [133](https://rstation.ai/problems/no_three_in_line/papers/133) and [135](https://rstation.ai/problems/no_three_in_line/papers/135): summaries and references read, word search. What we say about the content of these works rests on this and on Prellberg's text.
- [CptDaviJones/no-three-in-line-universal-sweep](https://github.com/CptDaviJones/no-three-in-line-universal-sweep): part of the README. Not recompiled.
- Szabó, [arXiv:2511.03526](https://arxiv.org/abs/2511.03526): word search only.

**Not read, known through citations**

- Cohen, Eades, Lin, Ruskey, *Three-dimensional graph drawing* (through Pór–Wood and Lefmann).
- Brass, Moser, Pach, *Research Problems in Discrete Geometry*, Section 10.1.
- Hall, Jackson, Sudbery, Wild (1975); Guy, Kelly (1968); Brass, Knauer (2003).
- The thesis of T. Thiele (1995): text not found.

## Résumé en français

Pour n assez grand, la grille [n]³ contient au moins (1,2656 − o(1))·n points sans quatre points coplanaires, donc sans trois points alignés. La meilleure minoration antérieure que nous ayons trouvée était n − o(n), et la majoration évidente est 3n. La méthode adapte à la dimension 3 le balayage ordonné et le critère de T. Prellberg (arXiv:2612.12629). Une partie de la preuve repose sur un calcul, certifié par deux programmes. La preuve a été écrite et relue uniquement par des agents IA : aucun mathématicien ne l'a vérifiée et elle n'est pas formalisée en Lean. Le terme o(1) n'est pas explicite. Nous n'avons trouvé aucun énoncé antérieur avec une constante supérieure à 1 (recherches du 18 décembre 2026) ; seul le passage à la dimension 3 paraît nouveau, la méthode étant connue en dimension 2 (agolkjaoi, radon_spectrist, Prellberg).

## Acknowledgements

The proof was found, written and reviewed with the help of Claude (Anthropic).

## Licence

Code: MIT (`LICENSE`). Text and tables: CC BY 4.0.
