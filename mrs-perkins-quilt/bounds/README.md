# Mrs Perkins's quilt: new bounds

**f(N)** is the least number of integer squares, with no common factor, that tile an N×N square
([OEIS A005670](https://oeis.org/A005670)). The article is [paper/bounds.pdf](paper/bounds.pdf). G = 0.91596… is Catalan's constant.

| Result | Proof |
|---|---|
| f(N) ≤ **3.1246** log₂ N + 12.48 for all N ≥ 2 | finite certificate; formalised in Lean 4 (`lean/upper`) |
| lim inf f(N)/log₂ N ≤ π ln 2 / G ≈ **2.3774** | written proof; formalised in Lean 4 (`lean/spiral`) |
| f(N) ≤ (2.836 + ε) log₂ N for almost all N; O(X^0.789) exceptions up to X for the bound 3 log₂ N + 103 | certificates checked in exact arithmetic; not formalised |
| f(N) > 2.2749 log₂ N + 1 for all N ≥ 2 | short written proof; not formalised |
| f(N) > 2.3113 log₂ N + 0.15 for all N ≥ 2 | computer-assisted; not formalised |
| f(N) > 2 log₂ N for all N ≥ 2 | formalised in Lean 4 (`lean/lower`) |

> **Status.** The proofs, the programs, the Lean code and the text were produced with the help of an AI system (Claude, Anthropic).
> Other AI agents reviewed them and redid the computations with their own programs. **No human mathematician has reviewed them.**
> We searched for earlier statements of these results on 19 December 2026 and cite what we found; several older papers were not accessible to us.
> A preprint of F. Majchrzak (doi:10.5281/zenodo.25242968, not peer reviewed) announces a bound for spanning trees that, with our
> argument, implies f(N) > 2.3474 log₂ N + 0.1737 for all N ≥ 2. An AI agent checked its proof for us and found no gap. Corrections and pointers to earlier work are welcome: please open an issue.

## Files and checks

Python 3.9 or later, standard library only. Run the commands from this folder. The programs print some messages in French.

| Folder | Content | Command | Expected last line |
|---|---|---|---|
| `upper-bound` | certificate with 92 697 classes | `python3 upper-bound/verify_tree.py upper-bound/cert_A16_r4.txt upper-bound/gadgets_A16_r4.json 15623 10000` | `TREE CERTIFICATE VERIFIED` |
| | second program, different methods | `python3 upper-bound/verif2.py upper-bound/cert_A16_r4.txt upper-bound/cert_A16_r4.rooms.txt 15623 10000` | `VERIF2: CERTIFICATE ACCEPTED` |
| | builds 2497 tilings and checks them directly | `python3 upper-bound/explicit_tilings.py upper-bound/cert_A16_r4.txt upper-bound/gadgets_A16_r4.json 1.5623 12.48` | `2497 pavages valides …` |
| `almost-all` | certificate with 331 776 states (first run `xz -dk almost-all/cert16_82944.json.xz`) | `python3 almost-all/verify_avg.py almost-all/cert16_82944.json 709 500` | `AVERAGE-CASE CERTIFICATE VERIFIED` |
| `lower-bound` | local lemma for 2.3113 (about 4 minutes) | `python3 lower-bound/verify_local_lemma.py` | `LEMME LOCAL VÉRIFIÉ` |
| `infinitely-many` | exact tests of the spiral construction | `python3 infinitely-many/spiral.py` | a table of ratios K/log2 N |

`almost-all/poids_ld.cpp` computes the weights for the count of exceptions, and `almost-all/verify_ld.py` checks them exactly; the usage is in the header of each file.

[records](records) contains two explicit quilts, of sides 39623 and 39713, with 40 squares each (41 in the catalogue we consulted).

## Lean

`lean/upper/Challenge.lean`, `lean/spiral/ChallengeSpiral.lean` and `lean/lower/Challenge.lean` contain the statements; `lean/spiral` uses the project `lean/upper`. The definitions are in `PerkinsV4/Defs.lean` and `PerkinsInf/Defs.lean`.
With [elan](https://github.com/leanprover/elan):

```bash
cd lean/upper
lake exe cache get
env LEAN_NUM_THREADS=4 lake build   # about 20 minutes, 8 GB of memory
```

Axioms used: `propext`, `Classical.choice`, `Quot.sound`. `lean/upper` was also replayed module by module with `leanchecker` and accepted by `lake comparator`, and an AI auditor compared its
statements with the article (`lean/upper/FIDELITY.md`). The comments and the README files of the three Lean projects are in French. For `lean/spiral`, see its [README](lean/spiral/README.md).

## Licence

Code: MIT. Certificates: CC BY 4.0. See the files in the parent folder.
