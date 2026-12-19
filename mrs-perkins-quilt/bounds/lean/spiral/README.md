# Mrs Perkins : liminf f(N)/log₂ N ≤ π ln 2 / G ≈ 2,3774 en Lean 4

Preuve sans `sorry` (hors `ChallengeSpiral.lean`), sans `native_decide` et sans axiome ajouté. Axiomes utilisés : `propext`,
`Classical.choice`, `Quot.sound`. G est la constante de Catalan, écrite comme la somme de sa série.

| Théorème (`SolutionSpiral.lean`) | Énoncé |
|---|---|
| `infinitely_many` | pour tout ε > 0, une infinité de N ont un pavage de pgcd 1 en au plus (π ln 2 / G + ε) log₂ N carrés |
| `liminf_le` | liminf f(N)/log₂ N ≤ π ln 2 / G, la liminf étant prise dans [−∞, +∞] |
| `explicit_square` | version chiffrée, pour chaque n ≥ 2 |

Pour juger les énoncés, il suffit de relire `ChallengeSpiral.lean` et `../upper/PerkinsV4/Defs.lean`.

## Méthode

Le réseau est une grille n × n enroulée en spirale, dont les sommets 1, …, n−1 sont reliés à un pôle par des conductances (m+1)/m.

| Fichier de `PerkinsSpirale/` | Contenu |
|---|---|
| `Algebre`, `Choix` | choix des entiers m ≤ n³+1 pour que le pgcd des deux déterminants reste petit |
| `Spirale`, `PavageSpirale`, `Rectangle` | du réseau au rectangle pavé |
| `Integrale`, `Determinant`, `Grille` | croissance du déterminant, constante G |
| `Raccord`, `DeuxCopies`, `Assemblage` | raccord, passage du rectangle au carré, limite |

Les rectangles m × (m+1) sont pavés par `theorem_A` du projet voisin `../upper`, requis par `lakefile.toml`.

## Construire

```
lake exe cache get
env LEAN_NUM_THREADS=4 lake build
```

La première construction compile aussi `../upper` (environ 20 minutes, 8 Go de mémoire).

## Contrôles des 19 et 20/12/2026

- `leanchecker` : les modules de la preuve acceptés un par un, avant leur renommage pour ce dépôt.
- `lake comparator` : « Your solution is okay! ». Le bac à sable de cet outil ne voit que le dossier du projet : pour ce contrôle, `../upper` a été copié dans
  `upper` et les chemins de `lakefile.toml` et de `lake-manifest.json` adaptés. Les fichiers compilés de `../upper` et Mathlib étaient déjà présents.
- Audit de fidélité des énoncés par un agent IA qui n'a pas vu la preuve : `FIDELITY.md`.

Aucun mathématicien n'a relu ce travail.
