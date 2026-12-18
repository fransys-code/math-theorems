# A closed surface contained in six planes is a sphere

**Theorem A.** Let S ⊂ R³ be homeomorphic to a connected closed surface, and contained in the union of at most six
planes. Then S is a sphere.

The embedding is only assumed topological. The planes are arbitrary: parallel planes, several planes through a line and
four or more planes through a point are allowed. Two consequences:

- **Corollary B.** If a connected closed surface embedded in R³ is a finite union of plane polygons and is not a sphere,
  its faces lie in at least seven distinct planes. So a polyhedral torus has at least seven faces. The Szilassi
  polyhedron shows that seven is sharp.
- **Corollary C.** No closed polyhedral surface with 5 or 6 faces has the property that any two faces share an edge. (The
  precise definitions are in the proof.)

Full proof, by hand: **[PROOF.md](PROOF.md)**.

**The statement is not new.** Stewart (1980) writes that the minimal number of faces of a torus is seven, for simply
connected faces. Szilassi (1983) says that the bound can be seen from Euler's formula and the fact that toroids are
ordinary polyhedra, without details; in 1986 he states it for face planes ("it can be seen"). Grünbaum (1999) treats the
case of at most six faces as easy, for all polyhedra with simple polygonal faces and no self-intersection. Euler's
formula is enough when two faces meet in at most a vertex or an edge. But two non-convex faces can share several edges.
For this case, the question for six faces was asked on Mathematics Stack Exchange (question 5148156), and had no answer on
18 December 2026. This is, to our knowledge, the first complete proof that does not assume that two faces meet in at most a
vertex or an edge.

## Idea of the proof

1. The surface S bounds a solid T, which is a union of bounded cells of the arrangement of the k ≤ 6 planes.
2. Suppose first that the planes are in general position. A loop inside T bounds a membrane in the union of all bounded
   cells. The membrane may cross bounded cells that are not in T. The Gale diagram of a cell given by six planes is a set of
   six points in a plane. It shows that in such a cell the membrane only goes around one vertex or one edge. So it can be
   pushed onto the boundary of the cell, and the loop bounds in T.
3. A small perturbation of the planes extends this to every arrangement of at most six planes.
4. So H₁(T; F₂) = 0, and Lefschetz duality shows that S = ∂T is a sphere.

With seven planes the Gale diagram lies in space instead of a plane, and step 2 fails, as it must.

> **Status.** This proof was found and written with the help of an AI assistant. **It was reviewed only by AI agents; no
> human mathematician has reviewed it, and it is not formalised in a proof assistant.** The AI reviews judged the
> argument correct. They found a wrong theorem number and several inaccuracies of wording, and a later check found a false
> remark in the overview; all are corrected here. The proof uses no computation. It relies on quoted theorems of
> topology, and on the contractibility of the bounded complex of an arrangement (Björner–Ziegler), whose theorem number we
> could not check in the book. The parts that most need a human reader are Appendix B.5 (case h(c) = h(d) = 4, which
> occurs in no example we know), Appendix B.4 and Lemma B.0. The novelty claim describes our search of 16 and 18 December
> 2026, not the whole literature. Corrections and pointers to prior work are welcome: please open an issue.

*Résumé en français : une surface fermée connexe plongée dans R³ et contenue dans la réunion d'au plus six plans est une
sphère. Un tore polyédral a donc au moins sept faces, portées par au moins sept plans distincts ; le polyèdre de Szilassi
montre que cette borne est atteinte. L'énoncé n'est pas nouveau : Stewart (1980), Szilassi (1983, 1986) et Grünbaum (1999)
l'affirment ou le tiennent pour évident. À notre connaissance, ceci est la première preuve complète qui ne suppose pas que
deux faces se rencontrent en au plus un sommet ou une arête. La preuve est faite à la main. Elle a été trouvée et rédigée
avec l'aide d'un assistant IA, et relue seulement par des agents IA : aucun mathématicien humain ne l'a relue, et elle
n'est pas formalisée.*

## Files

- `PROOF.md`: the complete proof, with its references.
- `LICENSE`: licence.

There is no verification script, because no step of the proof is computed. Section 4 of `PROOF.md` quotes a few exact
computations as illustrations, with the equations of the planes; the programs are not included.

## References

What we read is stated for each source.

- B. M. Stewart, *Adventures Among the Toroids*, 2nd ed., 1980, p. 240 and 244. States F(1,1) = 7, without a justification of
  the lower bound at that place. We searched the book by keywords and read these pages and the exercises around them, not
  the whole book. We have not read the first edition (1970).
- L. Szilassi, Egy poliéder, melynek bármely két lapja szomszédos, 1977, 131–139,
  http://acta.bibl.u-szeged.hu/18050/1/tanarkepzo_1977_2_131-139.pdf (in Hungarian, read in full). The torus with seven
  faces; nothing on minimality.
- L. Szilassi, Extremális tulajdonságú toroidok, 1983, 43–56,
  http://acta.bibl.u-szeged.hu/18361/1/jgytf_tudkozl_physica_1983_043-056.pdf (in Hungarian, read in full). The bound is on
  p. 47.
- L. Szilassi, Regular toroids, *Structural Topology* 13 (1986), 69–80 (read). On p. 75: "It can be seen that a toroid cannot be
  constructed with fewer than seven facial planes".
- B. Grünbaum, Acoptic polyhedra, *Contemp. Math.* 223 (1999), 163–199 (read). The statement is implicit in the count of
  polyhedra with six faces, introduced by "It is easy to see" (p. 7 of the author's version). A note there refers to Norgate,
  Non-convex pentahedra, *Math. Gazette* 54 (1970), 115–124, which we could not read.
- B. Grünbaum, L. Szilassi, Geometric realizations of special toroidal complexes, *Contrib. Discrete Math.* 4 (2009), 21–39
  (read). The bound for tori with hexagonal faces, when two faces meet in at most a vertex or an edge.
- RavenclawPrefect, Are there toroidal polyhedra with six faces, if we allow faces to meet along multiple edges?,
  Mathematics Stack Exchange, https://math.stackexchange.com/questions/5148156 (2026). Treats the case of at most one common
  edge per pair of faces and the case of at most five faces, and asks about six.
- E. Arseneva, L. Kleist, B. Klemz, M. Löffler, A. Schulz, B. Vogtenhuber, A. Wolff, Adjacency graphs of polyhedral surfaces,
  *Discrete Comput. Geom.* 71 (2024), 1429–1455, arXiv:2103.09803 (arXiv text read). Implies Corollary C when the faces are convex.
- G. Röst, V. Vígh, arXiv:2609.32998 (2026, read). A polyhedral surface with eight faces, any two of them adjacent; nothing on six faces
  or fewer.

The references used in the proof are at the end of `PROOF.md`.

## Acknowledgements

The proof was found and written with the help of Claude (Anthropic).

## Licence

Code: MIT (`LICENSE`). Text: CC BY 4.0.
