# Proved theorems in discrete geometry

Results with a written proof, possibly computer-assisted for finitely many cases. Each folder is a
self-contained project with its own README, proof and verification scripts. Run the commands of a
project's README from inside its folder.

Results obtained by large computer searches are in [math-computations](https://github.com/fransys-code/math-computations).

| Project | Result |
|---|---|
| [cube-tetrahedra-volumes](cube-tetrahedra-volumes) | Cutting a cube into tetrahedra of nearly equal volume: Δ₃(5) = 1/6, Δ₃(7) = 1/18 |
| [mrs-perkins-quilt](mrs-perkins-quilt) | Tiling an N×N square by squares with no common factor: f(N) ≤ 3.1246 log₂ N + 12.48 for all N ≥ 2 (OEIS A005670), and lim inf f(N)/log₂ N ≤ π ln 2 / G ≈ 2.3774, both with a Lean proof |
| [no-four-coplanar-grid](no-four-coplanar-grid) | For large n, the n×n×n grid contains at least (1.2656 − o(1))·n points with no four coplanar (computer-assisted) |
| [regular-kn-hexagons](regular-kn-hexagons) | The regular drawing of K_n has a hexagonal face iff n ∉ {3,…,8, 10, 12, 14}; n(6) = 15 |
| [six-faces](six-faces) | A closed surface contained in six planes is a sphere; a polyhedral torus has at least 7 faces (known statement, proof without the usual restriction on faces) |
| [unit-circles-nine-points](unit-circles-nine-points) | Nine points carry at most 20 unit circles: a(9) = 20 (OEIS A003829); another proof of a value published earlier by Mahajan and Chopra |

> **Status.** These proofs were found and written with the help of AI agents (Claude Code). None has
> yet been reviewed by a human mathematician: see the status note in each project. Corrections and
> reviews are welcome: please open an issue.

Code: MIT ([LICENSE](LICENSE)). Data and text: see each project.
