# Mrs Perkins : f(N) > 2 log₂ N en Lean 4

Formalisation sans `sorry` (hors `Challenge.lean`) ni `native_decide` de la version simple de
`docs/mrs-perkins/borne-inferieure/THEOREME.md` (étapes 1 à 5 et parenthèse après l'étape 6).
Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

| Théorème (`Solution.lean`) | Énoncé |
|---|---|
| `sq_lt_two_pow_length` | pour N ≥ 2, tout pavage de N × N par k carrés de pgcd 1 vérifie N² < 2^k |
| `f_attained` | pour N ≥ 2, le minimum `f N` est atteint (donc pas de `sInf ∅ = 0`) |
| `two_logb_lt_f` | 2 log₂ N < f(N) pour N ≥ 2 |

À relire pour juger l'énoncé : `PerkinsInf/Defs.lean` (identique à l'octet près à celui de `PerkinsV2`) et `Challenge.lean`.
Ni le lemme planaire, ni la constante θ (2,2749), ni la version renforcée (2,3113) ne sont formalisés.

## Preuve

- `Gram.lean` : `det_incidence`, une matrice carrée de lignes δ_p − δ_q a un déterminant 0 ou ±1 ; `det_gram_le`,
  forme utile de Cauchy-Binet (absente de Mathlib) : 0 ≤ det(AᵀA) ≤ C(|E|, |W|).
- `Reseau.lean` : `sq_dvd_det_gram`, N² divise det(AᵀA) ≠ 0, par l'adjointe de la matrice bordée ; `network_bound`,
  théorème abstrait sur un réseau entier.
- `Pavage.lean` : du pavage au réseau (`tiling_bound`), et pavage par carrés unité (`exists_unit_tiling`).

## Écarts avec le papier

- **Sommets.** Pas de segments maximaux : deux bords sont identifiés s'ils ont la même hauteur et une colonne unité
  commune ; les bords de hauteur 0 sont tous identifiés, ceux de hauteur N aussi. Aux croix, et pour des bords alignés
  qui se touchent en un point ou sont disjoints, il n'y a donc rien à traiter à part. La conservation se prouve
  colonne par colonne. Variante contrôlée en Python sur les 515 pavages de pgcd 1 pour N = 2 à 5.
- **Majoration.** C(k, |W|) < 2^k remplace le comptage des arbres couvrants ; le théorème de Kirchhoff n'est pas utilisé.

## Construire

Mathlib v4.37.0 doit être dans `.lake/packages` (ici, un lien vers `../SixFaces/.lake/packages`).

```
systemd-run --user --scope --slice=claude.slice -p MemoryMax=8G -p MemorySwapMax=0 ~/.elan/bin/lake build
```

Le rejeu par `leanchecker` et `lake comparator` n'ont pas été lancés.
