# Mrs Perkins's quilt: f(N) ≤ 3.5024 log₂ N + 9.3

> **Newer results: see [bounds](bounds).** f(N) ≤ 3.1246 log₂ N + 12.48 for all N ≥ 2 (Lean proof), lim inf f(N)/log₂ N ≤ π ln 2 / G ≈ 2.3774 (Lean proof), and
> lower bounds. This page describes the earlier bound 3.5024 log₂ N + 9.3, which is still the smaller one for N < 340.

Let **f(N)** be the least number of integer squares, with no common factor, that tile an N×N square
([OEIS A005670](https://oeis.org/A005670), "Mrs Perkins's quilt"). Trustrum proved in 1965 that
f(N) ≤ 6 log₂(3N−1) − 10 < 6 log₂ N for N > 2, and Conway that f(N) ≥ log₂ N. We prove two bounds with a smaller
constant, for all N ≥ 2:

| | Bound | Proof |
|---|---|---|
| Theorem 1 | f(N) ≤ (13/2) log₃ N + 11 < **4.102 log₂ N + 11** | by hand, twelve tiles and one table; not formalised |
| Theorem 2 | **f(N) ≤ 3.5024 log₂ N + 9.3** | finite certificate; formalised in Lean 4 |

Theorem 2 also gives h(n, n+i) ≤ 1.7512 log₂ n + 8.72273 for n ≥ 1 and 1 ≤ i ≤ 4, where h(p, q) is the least number of
squares that tile a p×q rectangle. Because of the additive constants, these bounds are smaller than
Trustrum's only for N ≥ 68 (Theorem 1) and N ≥ 16 (Theorem 2). Theorem 1 does not imply Theorem 2. Full proof: [PROOF.md](PROOF.md).

The [first version](https://github.com/fransys-code/math-theorems/tree/2d5391be9334c7075ac45053372f3dad102d28d5/mrs-perkins-quilt)
of Theorem 2, with a certificate modulo 144, gave f(N) ≤ 3.6 log₂ N + 11.84 and h(n, n+i) ≤ 1.8 log₂ n + 6.72. The bound for f
is now smaller for every N ≥ 2. For h, the constant 8.72273 is the one proved in Lean; the earlier bound is smaller than it for n
up to about 2·10¹². The computation in `small_cases.c` gives the better h(n, n+i) ≤ 1.7512 log₂ n + 5.3968 (PROOF.md, section 5.2), not formalised.

**Earlier work.** The recursive scheme is not new. According to Szabados (2014), Trustrum's proof examines dissections of
n×(n+d) rectangles with d = 1, 2, 4. In work on Latin squares, Szabados finds the case d = 3 more efficient: he dissects
n×(n+3) rectangles into a few squares and one hole that is twice a smaller rectangle of the same kind, and proves
h(n, n+3) ≤ 5 log₄ n + 3/2 for n ≥ 2 (Lemma 1). Combined with the cut of the square used here, this gives
f(N) ≤ 5 log₂(N−3) for odd N ≥ 7 not divisible by 3, a consequence that we have not found stated. His master's thesis
(2013, section 3.5) describes a general family of such recursive dissections, where the size is divided by 2d at each step for a fixed d ≥ 2, and
conjectures that none of them improves the constant 5. We use several gaps and several factors together. Two of our twelve tiles (A1 and A2, for gap 3) are among the dissections of Szabados.

The proof in one paragraph: following Trustrum, the square is cut into two squares and two copies of a rectangle
a×(a+i) with i = 1, 2 or 4. Such a rectangle is tiled by a few squares and one smaller near-square rectangle, the
hole. The tiling is chosen according to the residue of the side (modulo 18 for Theorem 1, modulo 576 for Theorem 2)
so that the two sides of the hole have a common factor, at once or, in a few cases, after further
steps. Dividing by this factor shrinks the problem at no cost, and an induction gives the bound.

> **Status.** The tiles, the proofs, the programs and the Lean formalisation were produced with the help of an AI
> assistant. **No human mathematician has reviewed them.** Theorem 2 is checked by the Lean kernel, so what remains
> to be read is the statement (`lean/Challenge.lean`, about 80 lines). Theorem 1 is not
> formalised. Other AI agents reviewed `PROOF.md` and redid its computations with their own programs; they found no
> error in the proofs. To our knowledge these bounds are the first improvement of the constant 6 that is valid for
> all N (search of 18 December 2026); the method is not new, see above. We could read only the first page of
> Trustrum's paper, and neither Conway's paper nor the full text of Zeng's note. Corrections and pointers to prior work are welcome: please open an issue.

*Résumé en français : f(N) est le nombre minimal de carrés entiers, sans facteur commun, qui pavent un carré N×N
(OEIS A005670). Trustrum a démontré en 1965 f(N) < 6 log₂ N pour N > 2. Nous démontrons, pour tout N ≥ 2,
f(N) ≤ (13/2) log₃ N + 11 (moins de 4,102 log₂ N + 11), à la main avec douze motifs, puis
f(N) ≤ 3,5024 log₂ N + 9,3 avec un certificat fini ; ce second résultat est formalisé en Lean 4. Aucun mathématicien
humain n'a relu ces preuves. À notre connaissance, c'est la première amélioration de la constante 6 valable pour tout
N ; le schéma récursif, lui, existe déjà chez Trustrum, puis chez Szabados (2014).*

## Files

- `PROOF.md`: the two proofs.
- `data/twelve_tiles.json`: the tiles of Theorem 1. A coordinate `[u, v]` means un + vj, a room is
  `[x, y, width, height]`, and W = an + dj.
- `data/certificate.json`: the certificate of Theorem 2 (2304 states, 200 tiles). The format is described in
  `verify_certificate.py`.
- `verify_short_proof.py`: checks Theorem 1. It reads the table of tiles from `PROOF.md`; the induction table and the
  base cases are transcribed in the program, which checks their arithmetic and the tilings they produce.
- `verify_certificate.py`: checks the certificate of Theorem 2 in exact arithmetic, and the bound for h.
- `list_moves.py`, `small_cases.c`: the computation for N < 23 040 500 that gives the constant 9.3 in the bound for f.
- `lean/`: the Lean 4 proof of Theorem 2; see [lean/README.md](lean/README.md).

## Verification

Python 3.9 or later, standard library only. Both programs take less than a minute.

```bash
python3 verify_short_proof.py
python3 verify_certificate.py
```

The constant 9.3 needs one more computation (C compiler with OpenMP), independent of the Lean proof:

```bash
python3 list_moves.py > moves.txt
gcc -O2 -fopenmp small_cases.c -o small_cases -lm
./small_cases moves.txt
```

Outputs obtained (Python 3.12):

```
$ python3 verify_short_proof.py
12 tiles: valid for all n, j > 0, and equal to the table of PROOF.md
induction table: arithmetic correct
10000 rectangles: tilings valid and within the bounds
15 base cases (gap, N, squares): [(1, 1, 2), (1, 2, 3), (2, 1, 3), (2, 3, 4), (2, 5, 5), (2, 11, 8), (4, 1, 5), (4, 3, 5), (4, 5, 6), (4, 7, 6), (4, 9, 7), (4, 11, 7), (4, 13, 8), (4, 15, 8), (4, 23, 10)]
3498 squares: tilings valid, gcd 1, within 13/2 log3 N + 11
SHORT PROOF CHECKED
```

```
$ python3 verify_certificate.py
OK: 2304 states, 200 tiles (306 pairs tile-gap) checked
c = 2189/1250; least margin 0.000200; N0 = 444; C = 359081/100000; max Phi = 64149/12500
For all n >= 1 and 1 <= i <= 4: h(n, n+i) <= 2189/1250 log2 n + 872273/100000
For all N >= 2: f(N) <= 2189/625 log2 N + 797153/50000
CERTIFICATE VERIFIED
```

(This program alone gives 797153/50000 = 15.94306 as the constant for f; the next one gives 9.3.)

```
$ ./small_cases moves.txt
C = 0.264806 for 40000 <= N < 23040500
h(n, n+i) <= 1.7512 log2 n + 5.0000 for n < 23040500
f(N) <= 3.5024 log2 N + 6.7004 for 3 <= N < 46080000 (largest at N = 490)
```

Lean (needs [elan](https://github.com/leanprover/elan); the first command downloads Mathlib):

```bash
cd lean
lake exe cache get
lake build
```

## Room for improvement

We do not expect 3.5024 to be optimal. The best known values collected by Pegg for N ≤ 40000 suggest about 2.7 log₂ N for f, and Zeng reports
numerical evidence for about 1.23 log₂ n for h(n, n+1), against 1.7512 log₂ n here.

## References

- J. H. Conway, Mrs Perkins's quilt, Proc. Cambridge Philos. Soc. 60 (1964), 363–368.
- G. B. Trustrum, Mrs Perkins's quilt, Proc. Cambridge Philos. Soc. 61 (1965), 7–11. The reduction of the square to
  two a×(a+i) rectangles with i ∈ {1, 2, 4} is Lemma 1 of this paper.
- M. Szabados, Distances of group tables and Latin squares via equilateral triangle dissections, J. Combin. Theory
  Ser. A 123 (2014), 1–7. Lemma 1 and Figure 1.
- M. Szabados, Dissections of triangles and distances of groups, master's thesis, Charles University, Prague, 2013,
  https://dspace.cuni.cz/handle/20.500.11956/55324. Sections 3.2 and 3.5.
- N. J. Cavenagh, D. M. Donovan, F. Demirkale, Orthogonal trades in complete sets of MOLS, Electron. J. Combin. 24(3)
  (2017), P3.15, arXiv:1607.04429.
- R. Kenyon, Tiling a rectangle with the fewest squares, J. Combin. Theory Ser. A 76 (1996), 272–291: O(log) bound for
  all rectangles, with a constant that is not computed; asks for the best constants.
- R. L. Brooks, C. A. B. Smith, A. H. Stone, W. T. Tutte, The dissection of rectangles into squares, Duke Math. J. 7
  (1940), 312–340.
- D. Fomin, arXiv:2103.10523 (2021): improves the lower bound to about 1.113 log₂ N.
- E. Pegg Jr., post on Mrs. Perkins's quilts, Wolfram Community, 2017, https://community.wolfram.com/groups/-/m/t/1139715
- C. Zeng, A logarithmic asymptotic bound and combinatorial invariants for OEIS A279317, Zenodo, 2026,
  doi:10.5281/zenodo.22733643.
- F. Majchrzak, Two-port substitution and the growth of the smallest current in planar networks, Zenodo, 2026,
  doi:10.5281/zenodo.24497699: related technique, for a different extremal problem.

## Acknowledgements

The search, the proofs and the verification code were written with the help of Claude (Anthropic).

## Licence

Code: MIT (`LICENSE`). Data in `data/`: CC BY 4.0 (`LICENSE-DATA.md`).
