# Mrs Perkins : f(N) ≤ 3,1246 log₂ N + 12,47606 en Lean 4

Preuve sans `sorry` (hors `Challenge.lean`), sans `native_decide` et sans axiome ajouté, à partir du certificat en arbre
de résidus `cert_A16_r4` (92 697 feuilles, 4 866 couples motif-écart). Axiomes utilisés : `propext`, `Classical.choice`,
`Quot.sound`. `Defs.lean` est identique à l'octet près à celui de `PerkinsV2` et `PerkinsV3`.

| Théorème (`Solution.lean`) | Énoncé |
|---|---|
| `theorem_A`, `h_le` | h(n, n+i) ≤ 15623/10000 log₂ n + 680033/100000, n ≥ 1, 1 ≤ i ≤ 4 |
| `perkins_bound`, `f_le` | f(N) ≤ 15623/5000 log₂ N + 623803/50000, N ≥ 2 |
| `h_attained`, `f_attained` | ces minima sont atteints (la convention `sInf ∅ = 0` ne joue pas) |

Cette borne est meilleure que celle de la v3 (3,30 log₂ N + 16,351559) pour tout N ≥ 2, et que celle de la v2
(3,5024 log₂ N + 9,3) dès que log₂ N > 8,41, soit N ≥ 340.

Pour juger l'énoncé, il suffit de relire `PerkinsV4/Defs.lean` et `Challenge.lean`.

## Méthode

La méthode est celle de `PerkinsV3` (voir son README) : `Verif.lean` et `Recurrence.lean` sont paramétrés par le
certificat et ne contiennent aucune donnée. Deux changements :

- **Élagage.** Chaque nœud de l'arbre porte un majorant des potentiels de son sous-arbre, contrôlé par `wf`. Le parcours
  `maj` s'arrête dès que ce majorant suffit, ce qui divise le nombre de nœuds visités par 6 à 10.
- **Découpage.** L'arbre est réparti en sous-arbres nommés (`Branches*`), et les feuilles en listes de 300, quatre par
  fichier. Des listes de 1 200 feuilles ne s'élaborent pas en temps utile. À l'inverse, avec 477 petits modules,
  `lake` seul dépasse 8 Go, car il garde en mémoire les imports transitifs de chaque module.

Il reste 1 359 petits cas, avec pavage explicite. `scripts/gen_certificat.py` est hors de la base de confiance : le noyau
revérifie tout par `decide +kernel`.

## Construire

Mathlib v4.37.0 doit être dans `.lake/packages` (ici, un lien vers `../SixFaces/.lake/packages`). Depuis ce dossier :

```
env LEAN_NUM_THREADS=4 systemd-run --user --scope --slice=claude.slice -p MemoryMax=8G -p MemorySwapMax=0 ~/.elan/bin/lake build
python3 -I scripts/gen_certificat.py CERT.txt ROOMS.txt 15623 10000     # régénère PerkinsV4/Data (≈ 2 min)
```

Build complet à froid hors Mathlib, avec 4 processus : 20 min (69 min de CPU). Le pic du groupe atteint le plafond de
8 Go, cache de fichiers compris : avec plus de 4 processus, relever le plafond.

`CERT.txt` et `ROOMS.txt` sont `cert_A16_r4.txt` et `cert_A16_r4.rooms.txt` (dossier `calc-perkins-v3/arbre`).
Les mêmes vérificateurs ont aussi accepté `cert_T1625b` (13/8, soit 3,25 log₂ N + 10,894158) ; les constantes de `Challenge.lean`
et de `Solution.lean` sont à adapter à la main.

Rejeu par `leanchecker` sur copie neuve : 126 modules sur 126 acceptés (19/12/2026).
Audit de fidélité des énoncés : `FIDELITY.md`.
`lake comparator` sur copie neuve : « Your solution is okay! » (19/12/2026).
