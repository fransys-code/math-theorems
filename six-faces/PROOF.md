# A closed surface contained in six planes is a sphere

The proof is entirely by hand. The few computer results that are quoted (in the remarks of section 4) are
illustrations; no step of the proof uses them.

**Conventions.** An *arrangement* is a finite set 𝒜 = {H₁, …, H_k} of **pairwise distinct** affine planes of R³,
with Hᵢ = {fᵢ = 0} and fᵢ(x) = nᵢ·x − dᵢ. Nothing else is assumed. A *cell* is a connected component of
R³ ∖ ⋃Hᵢ. It is determined by its sign vector s ∈ {±1}^k: c = {x : sᵢfᵢ(x) > 0 for all i}, and its closure is
c̄ = {x : sᵢfᵢ(x) ≥ 0 for all i}. The *faces* of 𝒜 are the cells and their faces (relatively open convex
polytopes, possibly unbounded). A *facet* of a cell is one of its 2-dimensional faces, and a *segment* of 𝒜 is a
1-dimensional face. The *neighbouring cells* of a face are the cells whose closure contains it. The arrangement 𝒜
is **simple** if any three planes have exactly one common point and no four planes have a common point. For k ≥ 3
this excludes parallel planes.

We write adh(X) for the closure of X, int X for its interior in R³, N_η(X) for the set of points at distance less
than η from X, cone(…) for the set of linear combinations with coefficients ≥ 0, and F₂ for the field with two
elements.

**Contents.** 1. Statements. 2. Plan of the proof. 3. Step 1: reduction to a solid T. 4. Step 2: the theorem for
simple arrangements. 5. Step 3: all arrangements of at most six planes. 6. Step 4: from homology to the sphere.
Appendix A: topological facts. Appendix B: proof of Theorem 2. Appendix C: proof of Theorem 3. Appendix D: cell
structure of a polyhedral surface. References.

---

## 1. Statements

**Theorem A.** Let S ⊂ R³ be a subspace homeomorphic to a connected closed surface (compact, without boundary).
Suppose that S is contained in the union of k ≤ 6 planes. Then S is homeomorphic to the sphere S².

Exact hypothesis: a **topological** embedding is enough. No tameness, polyhedrality or orientability is assumed.
The polyhedrality of S is a *consequence* (Proposition 1). If S is not connected, each of its components is a
sphere, because Theorem A applies to each of them.

**Corollary B (seven planes, seven faces).** Let S be a connected closed surface embedded in R³ which is a finite
union of plane polygons (its *faces*). If S is not a sphere, in particular if S has genus ≥ 1, then its faces lie
in **at least 7 distinct planes**, so S has at least 7 faces. The bound is sharp: the Szilassi torus has 7 faces
(Szilassi 1977, 1986).

*Proof.* S is contained in the union of the planes of its faces. If at most 6 of them were distinct, Theorem A
would make S a sphere. ∎

Corollary B does not use that the faces have disjoint interiors, nor that adjacent faces are not coplanar, nor that
the polygons are simple. It makes no general position assumption.

**Corollary C (face-neighbourly surfaces).** A *polyhedral surface* is a surface S as in Corollary B whose faces
F₁, …, F_F satisfy three conditions:

- (i) each face is a closed simple polygon (a plane disc bounded by a simple polygonal line);
- (ii) the relative interiors of the faces are pairwise disjoint;
- (iii) two *adjacent* faces, i.e. two faces whose intersection contains a segment not reduced to a point, are not
  coplanar.

There is no **face-neighbourly** polyhedral surface with 5 or 6 faces, i.e. no such surface in which any two faces
share an edge (see Appendix D for the notion of edge).

*Proof.* Appendix D (under (i) to (iii)) gives S the structure of a finite CW complex: V vertices, E edges, F faces,
with χ(S) = V − E + F. Every vertex has degree ≥ 3, so 2E ≥ 3V. Every edge belongs to a single pair of faces, so
E ≥ C(F, 2). Hence

  χ(S) ≤ F − E/3 ≤ F − F(F − 1)/6,

which is 5/3 for F = 5 and 1 for F = 6. So χ(S) < 2 and S is not a sphere. But S is contained in the union of at
most F ≤ 6 planes: this contradicts Theorem A. ∎

The tetrahedron (F = 4) is face-neighbourly and spherical, which is consistent. Hypotheses (i) to (iii) serve only to
obtain the cell structure. Neither the parity of χ nor orientability is needed.

**Facts quoted** (without proof here):

- **F1** (Alexander duality): if K ⊂ Sⁿ is compact, locally contractible, non-empty and proper, then
  H̃ᵢ(Sⁿ − K; Z) ≅ H̃ⁿ⁻ⁱ⁻¹(K; Z). Reference: Hatcher, *Algebraic Topology* (2002), Corollary 3.45 (a consequence of
  Theorem 3.44). Used for n = 3 (Appendix A.3) and n = 2 (Lemma B.0).
- **F2**: a closed surface embedded in R³ is orientable. Reference: Hatcher, remark following Corollary 3.46.
- **F3** (collar): the boundary of a compact manifold with boundary has a collar neighbourhood, so int M ↪ M is a
  homotopy equivalence. Reference: Hatcher, Proposition 3.42.
- **F4** (Schoenflies): a simple closed curve C ⊂ S² bounds a closed disc on each side. Reference: E. E. Moise,
  *Geometric Topology in Dimensions 2 and 3* (1977), ch. 9 (Schoenflies theorem in R²) [checked on the table of
  contents only]. One passes to S² by stereographic projection from a point outside C: a homeomorphism of R² that
  sends C to the unit circle extends to S². No polygonal hypothesis is needed.
- **F5** (classification): a connected closed surface with H₁(· ; F₂) = 0 is a sphere, since
  H₁(Σ_g; F₂) = F₂^{2g} and H₁(N_h; F₂) = F₂^h. We also use the classification of compact surfaces with boundary in
  Lemma B.0 (iv).
- **F6** (Björner–Ziegler): the bounded complex of an affine arrangement **with at least one vertex** (normals of
  rank 3), i.e. the union of its bounded faces, is contractible. Reference: Björner, Las Vergnas, Sturmfels, White,
  Ziegler, *Oriented Matroids*, 2nd ed. (1999), Theorem 4.5.7 [number confirmed by secondary citations only, not
  checked in the book]. Other reference: X. Dong, *Discrete Comput. Geom.* 35 (2006), Theorem 6.11 (collapsible).
  Everything else we use about the bounded complex of a simple arrangement (B is pure and is a compact 3-manifold
  with boundary) is proved in Appendix B.1 (Lemma B.0).
- **F7** (Poincaré–Lefschetz duality): for a compact manifold M of dimension n with boundary,
  Hᵏ(M; F₂) ≅ H_{n−k}(M, ∂M; F₂). Reference: Hatcher, Theorem 3.43. Only this isomorphism is used, without any
  compatibility with exact sequences.

Two standard facts are quoted and also *proved* here, so as not to depend on a reference number that we have not
checked: the Jordan–Brouwer separation theorem (Appendix A.3), and the retraction lemma of Munkres (*Elements of
Algebraic Topology*, 1984, Lemma 70.1 [number not checked in the book]), proved in Appendix A.1.

---

## 2. Plan of the proof

```
 S ⊂ ⋃ (k ≤ 6 planes)
   │  (1) Prop. 1, Jordan–Brouwer: S = ∂T, T a union of closed bounded cells of 𝒜
   ▼
 T, a solid of the arrangement 𝒜 (arbitrary, ≤ 6 planes)
   │  (3) Theorem 3: perturbation (P1–P3)  ◄──  (2) Theorem 2: simple case (Gale, belts, Lemma B.0)
   ▼
 H₁(int T; F₂) → H₁(T; F₂) is zero
   │  (4) Prop. 4: T is a 3-manifold, H₁(T) = 0, Lefschetz duality
   ▼
 S = ∂T is a sphere
```

Steps (1) and (4) are standard topology. The geometric content is step (2). Step (3) is one page of perturbation,
which carries (2) over to degenerate arrangements **without** trying to preserve the manifold structure.

---

## 3. Step 1: reduction to the solid T

**Proposition 1.** Let 𝒜 be an arrangement and S ⊂ ⋃𝒜 a connected closed (topological) surface. Then R³ ∖ S has
exactly two components: U, bounded, and V, unbounded. Moreover T := adh(U) is a **non-empty** union of closed
bounded cells of 𝒜, and its frontier is ∂T = S.

*Proof.*

- *Two components.* By Jordan–Brouwer (Appendix A.3), R³ ∖ S has two components, and S is their common frontier.
  The component that contains the complement of a large ball is V; the other one, U, is bounded.
- *Cells.* Every cell of 𝒜 is connected and disjoint from S, since S ⊂ ⋃𝒜. So it is contained in U or in V. An
  unbounded cell meets V, so it is contained in V. The planes have empty interior, so U ∖ ⋃𝒜, which is the union of
  the cells contained in U, is dense in U. Thus T = adh(U) is the finite union of the closures of the (bounded)
  cells contained in U. U is a non-empty open set, so it contains at least one cell: T ≠ ∅. In particular, an
  arrangement without bounded cells (for example k ≤ 3) contains no closed surface.
- *Frontier.* We have ∂T ⊂ ∂U = S. Conversely, every p ∈ S is in the closure of U, so p ∈ T. It is also in the
  closure of V, which is open and disjoint from T. So p is not interior to T, and p ∈ ∂T. ∎

Once S = ∂T is established, S is polyhedral: it is the frontier of a finite union of convex polytopes.

---

## 4. Step 2: the theorem for simple arrangements

**Theorem 2.** Let 𝒜 be a **simple** arrangement of k ≤ 6 planes, and T a union of closed bounded cells of 𝒜. The
map H₁(int T; F₂) → H₁(T; F₂) induced by inclusion is zero.

The complete proof is in Appendix B. Here is the idea.

**(a) Membrane.** A 1-cycle of int T can be read in the *dual complex*: one vertex per cell, and one edge per 2-face
whose two cells are in T (Appendix B.1). By Lemma B.0, the interior of the union B of the bounded cells is
contractible. So the cycle bounds a *membrane* Σ in the dual complex D_B (homotopy equivalent to int B, Lemma B.1).
This membrane is a sum of dual "squares", one per *interior segment*, i.e. a segment whose four neighbouring cells
are bounded. The only problem comes from the **empty** cells (bounded, outside T) that the membrane crosses. In such a
cell c, the segments of Σ form, on the boundary of c, a cycle Σ_c of the facet graph: the *belt* of c.

**(b) Belts are local.** The key point is that Σ_c goes around either **one vertex** of c (3 edges) or **one edge**
of c (4 edges). There is always one side of the belt, the *anchor side*, that contains no other facet. We can then
replace the part of the membrane that crosses c by a cap lying on ∂c, on the anchor side (Appendix B.6). It remains to
check that two neighbouring empty cells choose the same cap on their common facet (Appendix B.5).

**Why the belt is local: the Gale dual.** Let c be a bounded cell and u₁, …, u₆ its outer normals (one per plane of
𝒜, whether or not this plane touches c). The kernel of the map (x_l) ↦ Σ x_l u_l has dimension 3, and c is bounded
if and only if this kernel contains some λ > 0. The rows of a basis of the kernel, divided by the λ_l, give **six
points p₁, …, p₆ of an affine plane**: the *Gale diagram* of c. Everything can be read there (Appendix B.3):

- if an edge of c carried by Hᵢ ∩ Hⱼ is an *interior segment*, then [pᵢ, pⱼ] is a **side of the convex hull**. We
  then say that {i, j} is an *interior pair*. The converse is false: a side of the hull may correspond to no edge of
  c (counterexample below). Only this direction is used. Precisely, [pᵢ, pⱼ] is a side if and only if
  ⋂\_{l≠i,j} h_l(c) is bounded (B.3 (b)), where h_l(c) is the closed half-space of H_l containing c, and an edge of c on
  Hᵢ ∩ Hⱼ, *if it exists*, is then an interior segment (B.3 (c));
- two planes whose points are **interior to the hull** carry **adjacent** facets of c.

A belt uses only interior pairs, so only sides of the hull. A (mod 2) cycle contained in the cycle of the sides is
this whole cycle: the belt follows the whole polygon of the hull, whose sides then do carry edges of c. The planes
whose points are interior to the hull are pairwise adjacent, so they are all on the same side of the belt. The other
side is the anchor side.

*Counterexample to the converse.* Take the planes nᵢ·x = dᵢ with normals (−1, −4, 0), (4, −6, −5), (2, −5, −1),
(3, −6, 2), (−3, −6, −5), (0, 0, −5) and right-hand sides −3, −5, 2, 0, −6, 3, and the cell with signs
(1, 1, −1, 1, 1, −1). Then [p₅, p₆] is a side of the hull (the quadrilateral p₁p₄p₅p₆), but the cell has no edge on
H₅ ∩ H₆ (exact computation).

**Worked example.** Take the six planes

  H₁: x = 0, H₂: y = 0, H₃: z = 0,
  H₄: −x − 2y + 2z = 1, H₅: −2x + 2y − z = 1, H₆: 2x − y − 2z = 1,

and the cell c = {x, y, z < 0; −x − 2y + 2z < 1; −2x + 2y − z < 1; 2x − y − 2z < 1}.

- *Combinatorics.* The arrangement is simple. c has 6 facets, 12 edges and 8 vertices: it is a **combinatorial cube**.
  Its opposite facets are (1, 5), (2, 4) and (3, 6), and one of its vertices is the origin O = H₁ ∩ H₂ ∩ H₃.
- *Outer normals.* u₁ = e₁, u₂ = e₂, u₃ = e₃, u₄ = (−1, −2, 2), u₅ = (−2, 2, −1), u₆ = (2, −1, −2). Their sum is
  zero, so λ = (1, …, 1) > 0: c is bounded.
- *Kernel.* A basis is (1, 2, −2, 1, 0, 0), (2, −2, 1, 0, 1, 0) and (−2, 1, 2, 0, 0, 1). The Gale vectors (rows) are
  u\*₁ = (1, 2, −2), u\*₂ = (2, −2, 1), u\*₃ = (−2, 1, 2), then u\*₄ = e₁, u\*₅ = e₂ and u\*₆ = e₃. Since
  λ = (1, …, 1), they already lie in the plane y₁ + y₂ + y₃ = 1. In the coordinates (y₁, y₂) we obtain

  p₁ = (1, 2), p₂ = (2, −2), p₃ = (−2, 1), p₄ = (1, 0), p₅ = (0, 1), p₆ = (0, 0).

- *Reading.* The hull is the triangle p₁p₂p₃, and p₄, p₅, p₆ are interior. So the only possible interior pairs are
  {1, 2}, {1, 3} and {2, 3}. The three edges from O are carried by these lines, so they are interior segments
  (B.3 (b), (c)). Among the 12 edges of the cube, only the **three edges from O** are interior segments. So the only
  possible belt in c is the star of O, and the membrane is pushed onto the corner O, onto the pieces of the facets 1,
  2 and 3 near O. The facets 4, 5 and 6 are pairwise adjacent, as expected.
- *What is excluded.* An "equatorial" belt of the cube, for example the four edges that separate facet 1 from facet 5
  (carried by 2∩3, 3∩4, 4∩6 and 6∩2), would require the hull to be the quadrilateral p₂p₃p₄p₆, with p₁ and p₅
  interior. The facets 1 and 5 would then be adjacent, whereas they are opposite. This is the general mechanism: a
  belt with facets **on both sides** would force two facets separated by it to be adjacent.

**Why this breaks with 7 planes.** With 7 planes, the kernel has dimension 4 and the Gale diagram is a cloud of 7
points of **R³**. The interior pairs no longer form a single polygon, and "two points outside the hull cycle are
adjacent" no longer controls the two sides of a belt. Take the seven planes ax + by + cz = d, numbered 0 to 6, where
(a, b, c | d) is

  H₀: (50, 5, −38 | −2), H₁: (−51, 32, 34 | 4), H₂: (3, 22, −9 | 1), H₃: (−69, −9, 4 | −9),
  H₄: (−76, 82, 53 | −9), H₅: (−1, 37, 52 | 2), H₆: (−45, 69, 16 | −8).

This arrangement carries a torus with seven faces of the Szilassi type. The bounded cell with sign vector
(+, −, −, +, +, +, +) (sign of ax + by + cz − d) has 7 facets. Its edges carried by H₀∩H₃, H₀∩H₅ and H₃∩H₅ are three
interior segments **without a common vertex**. Together they form a belt, even on every facet, which separates the
facets {1, 2} from the facets {4, 6}, as the belt of a prism separates its two bases. No side is free: the membrane
cannot be pushed away, and the method of Appendix B no longer applies. Theorem 2 itself is false for 7 planes: this
same arrangement contains 228 unions T whose boundary is a torus (exact computation). For such a T, the map
H₁(int T; F₂) → H₁(T; F₂) is not zero: otherwise steps 1 to 3 of Proposition 4, which use the number of planes only
through this vanishing, would make ∂T a sphere.

---

## 5. Step 3: extension to every arrangement of at most 6 planes

**Theorem 3.** The conclusion of Theorem 2 holds for **every** arrangement of k ≤ 6 planes: parallel planes, pencils
around a line and vertices on ≥ 4 planes are allowed.

We do not redo Appendix B in the degenerate case. Several of its ingredients are false or not proved there: Lemma B.0 is
established only in the simple case; the cells are no longer simple polytopes; the Gale points are no longer in
general position. Example: for z = 0, z = 1, x = 0, y = 0, the segment {x = y = 0, 0 ≤ z ≤ 1} is bounded, but there is
no bounded cell, because ±e_z, e_x and e_y do not positively span R³. So the union of the bounded faces is no longer
the union of the bounded cells.

**Idea.** We approximate 𝒜 by simple arrangements 𝒜ⁿ → 𝒜 and we keep in Tⁿ the cells of 𝒜ⁿ that have **the same sign
vector** as the cells of T. Three facts suffice:

- (P1) these cells exist, are bounded and stay close to T;
- (P2) every compact subset of int T that avoids the double lines is in int Tⁿ for n large;
- (P3) T is a retract of an open neighbourhood.

A loop of int T, pushed off the lines, then bounds in Tⁿ by Theorem 2, and we retract it into T. We never ask that
∂Tⁿ be a manifold: the new cells of 𝒜ⁿ (a small tetrahedron near a degenerate vertex, a thin prism along a pencil)
are never put into Tⁿ. The complete proof is in Appendix C.

---

## 6. Step 4: from homology to the sphere, and conclusion

**Proposition 4.** Let 𝒜 be an arrangement of k ≤ 6 planes and T a union of closed bounded cells whose frontier ∂T
is a surface (2-manifold). Then every component of ∂T is a sphere.

*Proof.*

1. *T is a compact 3-manifold with boundary ∂T.* T is a finite union of convex polytopes of dimension 3, so
   T = adh(int T) is a polyhedron, and so is ∂T. Let p ∈ ∂T. By the link lemma (Appendix A.2), T is, near p, the cone
   on L := lk(p, T), and ∂T is the cone on the frontier C of L in S². C is a circle, since ∂T is a surface (A.2), and
   it is made of arcs of great circles. By F4, S² ∖ C has two components, whose closures are discs. L ∖ C is open and
   closed in S² ∖ C. So it is ∅, one component, or both. It is not both, because then L = S² and C = ∅. It is not ∅
   either: L ≠ ∅, because p belongs to a closed cell of T, and L is a finite union of spherical polygons with
   non-empty interior, so it is the closure of its interior. Thus L is a closed disc, and T is a half-space near p.
   The points of int T are interior points of the manifold.
2. *H₁(T; F₂) = 0.* By F3, int T ↪ T induces an isomorphism in homology. By Theorem 3, this isomorphism is zero, so
   H₁(T; F₂) = 0.
3. *Spheres.* The exact sequence of the pair gives H₂(T, ∂T; F₂) →∂ H₁(∂T; F₂) → H₁(T; F₂) = 0, so ∂ is surjective.
   By Lefschetz duality (F7, the isomorphism only), H₂(T, ∂T; F₂) ≅ H¹(T; F₂) = Hom(H₁(T; F₂), F₂) = 0. So
   H₁(∂T; F₂) = 0, and every component is a sphere by F5. ∎

*Remark.* Step 3 is a special case of the lemma "half lives, half dies": Hatcher, *Notes on Basic 3-Manifold Topology*,
Lemma 3.5 (coefficients Q); the same proof works over Z₂, see the proof of his Lemma 3.11. We do not need it here,
since H₁(T; F₂) = 0.

**Proof of Theorem A.** Let 𝒜 be the set of the k ≤ 6 distinct planes whose union contains S. By Proposition 1,
S = ∂T, where T is a union of closed bounded cells of 𝒜. By Proposition 4, S, which is connected, is a sphere. ∎

---

## Appendix A. Topological facts

### A.1 Retraction lemma

**Lemma A.1.** Let K be a finite simplicial complex, A a **full** subcomplex (every simplex of K whose vertices are
in A is in A), and C the set of simplices of K that have no vertex in A. Then |C| is a deformation retract of
|K| ∖ |A|.

Munkres (1984, Lemma 70.1 [number not checked in the book]) also states the symmetric half, "|A| is a retract of
|K| ∖ |C|". It is the same thing, since C is full and A is the set of simplices with no vertex in C. Only the form
above is used.

*Proof.* Write x ∈ |K| in barycentric coordinates (x_v). Since A is full, the support simplex of x meets |A| exactly in
its face spanned by its vertices in A. So x ∉ |A| if and only if t(x) := Σ_{v∉A} x_v > 0. On |K| ∖ |A|, put
r(x) = Σ_{v∉A} (x_v / t(x)) v. This is a point of the simplex spanned by the vertices outside A of the support of x,
hence of |C|. r is continuous, since the barycentric coordinates are, and it is the identity on |C|. The homotopy
(1 − σ)x + σ r(x) stays in the support of x, with a weight outside A at least equal to t(x) > 0: it stays in
|K| ∖ |A|. ∎

### A.2 Link of a point

**Lemma A.2.** Let P ⊂ R³ be a finite union of convex polytopes (of any dimensions) and p ∈ P. For r > 0 less than
the distance from p to every face (of one of the polytopes) that does not contain p, including the polytopes themselves
that do not contain p, P ∩ B̄(p, r) is the cone with apex p on lk(p, P) := P ∩ ∂B(p, r). If P has dimension 2, P is a
surface near p if and only if lk(p, P) is a circle.

*Proof.* A convex polytope that contains p coincides near p with its tangent cone at p. If the link is a circle, the
cone is a disc. Conversely, suppose that P is a surface near p. The link is not empty: otherwise p would
be an isolated point of P. The link is a finite graph made of arcs of great circles. If a point of the link has valence
v ≠ 2 (the number of arcs of the link that leave it), a point q of the corresponding ray has as link the suspension of v
points. If v ≥ 1, then H₂(P, P − q) ≅ Z^{v−1}, which is not Z; if v = 0, P is an arc near q and H₂(P, P − q) = 0. Both
contradict that P is a surface near q. So all points have valence 2, and the link is a non-empty finite union of disjoint
circles. Finally H₁(P, P − p) ≅ H̃₀(lk) must be zero: there is exactly one circle. ∎

### A.3 Jordan–Brouwer separation (topological surface)

**Fact.** A connected closed surface S ⊂ R³ (topological embedding) separates R³ into exactly two components, whose
common frontier is S. Classical reference: G. Bredon, *Topology and Geometry*, ch. VI, §8 [number not checked].
Proof from F1 and F2:

- We have S ⊂ S³ = R³ ∪ {∞}, and S is locally contractible (manifold). By F2, S is orientable, so H²(S; Z) = Z, and
  F1 gives H̃₀(S³ − S) ≅ Z: there are two components, one of which contains ∞. Removing ∞ from an
  open connected subset of S³ does not disconnect it, so R³ − S also has exactly two components.
- *S is the frontier of each.* Let p ∈ S not be in the closure of the component U. Choose an open **chart** disc
  D ⊂ S containing p (the image of a round open disc, whose closure is a closed disc), disjoint from adh(U).
  K = S ∖ D is a connected compact surface with non-empty boundary, locally contractible, and H²(K; Z) = 0. By F1,
  S³ − K is connected. But U is open in S³ − K, and its closure in S³ − K is contained in (U ∪ S) ∖ K = U ∪ D, but
  does not meet D. So U is open and closed in S³ − K, non-empty and different from S³ − K, a contradiction. The same
  holds for the other component. ∎

---

## Appendix B. Proof of Theorem 2 (simple arrangement)

Throughout this appendix, 𝒜 is simple, k ≤ 6, and T is a union of closed bounded cells. (Lemmas B.1 and B.0 do not use
k ≤ 6.) If k ≤ 3, there is no bounded cell and T = ∅. For a cell c and a plane H_l, h_l(c) denotes the closed half-space
bounded by H_l that contains c, and u_l(c) its outer normal. B is the union of the closed bounded cells. An **interior
segment** is a bounded segment of 𝒜 whose four neighbouring cells are bounded. (Since 𝒜 is simple, a segment lies on
exactly two planes and has four neighbouring cells; a vertex lies on three planes and has eight neighbouring cells.)

### B.1 Dual complex

Let X be a union of closed bounded cells. Let 𝒰_X be the set of faces of 𝒜 **all** of whose neighbouring cells are in
X. 𝒰_X is stable under passing to larger faces, and int X is the union of the open faces of 𝒰_X. The *dual complex*
D_X has one cell per element of 𝒰_X: a vertex per cell of X, an edge per 2-face whose two cells are in X, a square per
segment whose four cells are in X, and a cube per vertex whose eight cells are in X.

**Lemma B.1.** D_X has the homotopy type of int X. The cellular boundary (mod 2) of a dual edge is the sum of its two
cells; that of a square is the sum of the four 2-faces around the segment.

*Proof.* Let K be the barycentric subdivision of the face complex of X: its vertices are the barycentres b_σ, and its
simplices are the chains σ₀ < … < σ_m. Let A be the subcomplex spanned by the b_σ, σ ∉ 𝒰_X. It is full, like every
subcomplex spanned by vertices in a barycentric subdivision.

- *|K| ∖ |A| = int X.* A point of the open face σ is in a simplex whose largest chain element is σ. It is outside |A|
  if and only if this support has a vertex in 𝒰_X, which is equivalent to σ ∈ 𝒰_X, since 𝒰_X is stable upwards.
- *Retraction.* The simplices with no vertex in A form the order complex Δ(𝒰_X). By A.1, |Δ(𝒰_X)| is a deformation
  retract of int X.
- *Dual blocks.* For σ ∈ 𝒰_X, the *dual block* of σ is |Δ({τ ∈ 𝒰_X : τ ≥ σ})|. It is the cone with apex b_σ on the
  order complex of the faces > σ, which is a sphere of dimension codim σ − 1 (the link of σ in the decomposition of
  R³). So it is a ball, and its boundary is the union of the blocks of the τ > σ. These blocks form a regular CW
  structure on |Δ(𝒰_X)|, which is D_X. The announced boundaries can be read from it. ∎

**Lemma B.0.** Let 𝒜 be simple, with k ≥ 4. Then B is the union of all bounded faces, it is a compact 3-manifold with
boundary, and int B is contractible. In particular, H₁(D_B; F₂) = 0 by B.1.

*Proof.*

*Coordinates.* Let v = H₁ ∩ H₂ ∩ H₃ be a vertex, and xᵢ = nᵢ·(p − v) for i = 1, 2, 3. In these coordinates
Hᵢ = {xᵢ = 0}. For l ≥ 4, v is not on H_l; write the closed half-space of H_l that contains v as
h_l(v) = {y_l·x ≤ β_l}, with β_l > 0. Simplicity gives

(G) any three vectors of {e₁, e₂, e₃, y₄, …, y_k} are linearly independent.

In particular, each y_l has three non-zero coordinates, and two of the y_l are never parallel. Put
K = cone(y_l)_{l≥4} and R = {x : y_l·x ≤ 0 for all l ≥ 4} = K° (the polar cone; also K = R° by Farkas). R is the
recession cone of ⋂\_{l≥4} h_l(v). For t ∈ {+, 0, −}³, let C_t = {x : tᵢxᵢ ≥ 0, and xᵢ = 0 if tᵢ = 0}, and let supp t be
the set of i with tᵢ ≠ 0. For s ∈ {±}³, O_s is the open orthant {sᵢxᵢ > 0 for all i}, and P_s = C_s ∩ ⋂\_{l≥4} h_l(v) is
one of the eight closed cells at v. The *cube graph* Q₃ has the sign vectors s ∈ {±}³ as vertices; two of them are joined
when they differ in exactly one coordinate.

(i) *Criterion.* Let F_t be the face at v with local sign vector t ∈ {+, 0, −}³. **F_t is bounded if and only if there
is y ∈ K with tᵢyᵢ > 0 for all i ∈ supp t.** In particular P_s is bounded if and only if K ∩ O_s ≠ ∅.

The closure of F_t is C_t ∩ ⋂ h_l(v), a non-empty polyhedron with recession cone C_t ∩ R. So F_t is bounded if and only
if C_t ∩ R = {0}.

- (⇐) Let y ∈ K with tᵢyᵢ > 0 on supp t, and let x ∈ C_t ∖ {0}. Then y·x = Σ yᵢxᵢ > 0: every term is ≥ 0, and at least
  one is > 0. But y is a non-negative combination of the y_l, so y·x ≤ 0 for all x ∈ R. Hence C_t ∩ R = {0}.
- (⇒) The set C_t ∩ {Σ tᵢxᵢ = 1} is a compact simplex, disjoint from the closed convex cone R. So they can be strictly
  separated: there is y with y·x > 0 on C_t ∖ {0} and y·x ≤ 0 on R. This y belongs to the polar R° = K, and
  y·(tᵢeᵢ) > 0, i.e. tᵢyᵢ > 0, for i ∈ supp t.

(ii) *Purity.* The closure of a bounded face F is a polytope, which has a vertex v of 𝒜; near v, F is a face F_t. If
y ∈ K is suitable for t, then y′ = y + εy₄ ∈ K, for ε > 0 small enough, keeps the signs of y where yᵢ ≠ 0, and equals
εy₄ᵢ ≠ 0 (by (G)) where yᵢ = 0. Its sign s extends t, and the cell P_s, which contains F, is bounded by (i). So every
bounded face is contained in a closed bounded cell, and B is the union of all bounded faces.

(iii) *Convex signs.* Let Z be a non-empty convex set with 0 ∉ Z, which is either open, or relatively open in a subspace
Π that meets the axes only in 0. Then the set S(Z) of the s such that Z meets the open orthant O_s has two properties:

- it is connected in the cube graph Q₃;
- if s and s′ ∈ S(Z) differ in two coordinates, one of their two common neighbours is in S(Z).

Indeed, let a ∈ Z ∩ O_s and b ∈ Z ∩ O_{s′}. In the open case, we move b inside Z ∩ O_{s′} off the three planes
span(a, eᵢ), so that [a, b] avoids the axes; in the other case, [a, b] ⊂ Π avoids the axes because 0 ∉ Z. On [a, b],
every coordinate is affine, not identically zero, and vanishes at most once, and two coordinates never vanish at the same
point. The orthants crossed form a path of Q₃ from s to s′, of length equal to the Hamming distance, contained in S(Z).
This gives connectedness and, for distance 2, the common neighbour (the middle of the path).

(iv) *Link.* Let S be the set of s such that P_s is bounded, S^c its complement in {±}³, and
L_v = ⋃\_{s∈S} (C_s ∩ S²), a union of triangles of the octahedral decomposition of S². We show that L_v is the sphere S²
or a closed disc.

*Shape of K.* K is pointed or equal to R³. The lineality space K ∩ (−K) is positively spanned by the y_l that it contains:
if x = Σ λ_l y_l (λ_l > 0) and −x ∈ K, then −λ_l y_l = −x + Σ_{m≠l} λ_m y_m ∈ K. A subspace of dimension 1 or 2 that is
positively spanned requires two opposite generators or three coplanar generators. Both are excluded by (G).

*Case K = R³.* All cells at v are bounded by (i), and L_v = S².

*Case K pointed.*

- *Bounded octants.* S = S(relint K), by (i) and the density of relint K (the interior of K in its linear span) in K (O_s
  is open). We have 0 ∉ relint K, because
  K is pointed and non-zero. If k ≥ 6, K has dimension 3 by (G) and relint K is open. If k = 4 or 5, relint K is
  relatively open in span(y₄) or span(y₄, y₅), which meets the axes only in 0 by (G). In both cases (iii) applies. The
  set S contains sign(y₄), so it is not empty.
- *Unbounded octants.* S^c = {s : C_s ∩ R ≠ {0}} = S(int R). The set int R is open and convex, non-empty (K is pointed)
  and does not contain 0 (K ≠ {0}), so (iii) applies to it. The inclusion S(int R) ⊂ S^c is clear. Conversely, let
  r ∈ C_s ∩ R be non-zero, and let J be the set of indices where r vanishes.
  - If |J| = 2, r is on an axis. Then y_l·r ≠ 0 for all l by (G), so r ∈ int R. A neighbourhood of r meets O_s.
  - If J = {i}, at most one constraint y_l·x ≤ 0 is active at r: two active constraints would give r ⊥ eᵢ, y_l, y_m,
    hence r = 0. Near r, R coincides with a half-space {y_l·x ≤ 0} (or with the whole space), and O_s with {sᵢxᵢ > 0}.
    The two corresponding open half-spaces have non-parallel boundaries (y_l is not parallel to eᵢ), so they meet
    arbitrarily close to r.
  - If J = ∅, then r ∈ O_s, and r is in the closure of int R.

*Topology (K pointed).* In the octahedral decomposition, two triangles have a common edge if and only if their sign
vectors are neighbours in Q₃; they have only a vertex ±eᵢ in common if they differ in two coordinates; they are disjoint
if they are antipodal.

- *L_v is a surface with boundary.* A point in the interior of an edge is in at most two triangles. The four triangles
  around a vertex ±eᵢ form a 4-cycle of Q₃. At this vertex L_v fails to be a surface only if its triangles there are
  exactly two opposite ones (a *pinch*), i.e. two sign vectors that differ in two coordinates and have no common
  neighbour in S. This is excluded by (iii) applied to relint K.
- *L_v is connected*, by (iii) applied to relint K.
- *S² ∖ L_v is connected and non-empty.* It is the union of the open triangles with s ∈ S^c, of the open edges common to
  two such triangles, and of the vertices all of whose triangles are in S^c. The open triangles are chained through the
  edges, since S^c is connected in Q₃ ((iii) applied to int R). The edges and the vertices are in the closure of these
  triangles. S^c = S(int R) is not empty.
- *Conclusion.* L_v is a connected compact surface with non-empty boundary, whose complement in S² is connected. Alexander
  duality in S² (F1, n = 2) gives H¹(L_v; Z) ≅ H̃₀(S² ∖ L_v; Z) = 0. A connected compact surface with b ≥ 1 boundary
  components has H¹ of rank 2g + b − 1 if it is orientable, and of rank ≥ 1 otherwise. So g = 0, b = 1, and L_v is a
  disc.

(v) *Manifold.* Let U(v) be a ball with centre v as in A.2. Then B ∩ U = U ∩ (v + cone L_v), because the only cells that
meet U are the P_s. The cone on S² is R³, and the cone on a closed disc is homeomorphic to a closed half-space; so every
point of B ∩ U has a ball or half-ball neighbourhood. Let p be in a bounded open face F of B, of dimension 1 or 2, and v
a vertex of the closure of F. Near p, B = p + T_F, where T_F is the union of the tangent cones along F of the bounded cells
containing F; the translation p ↦ p′ ∈ F ∩ U sends a neighbourhood of p in B to a neighbourhood of p′ in B. The points of
the open bounded cells are interior. B is compact, so it is a compact 3-manifold with boundary, whose manifold interior
is int B (invariance of domain).

(vi) *Conclusion.* By (ii), B is the bounded complex, which is contractible (F6, which applies because 𝒜, simple with
k ≥ 4 planes, has vertices). By the collar (F3), int B ≃ B is contractible. ∎

The squares of D_B are exactly the interior segments.

*Remark.* Dong (*J. Combin. Theory Ser. A* 115, 2008) states that the bounded complex of a uniform affine oriented matroid
is a ball. We do not use this theorem, because Ehrenborg, Morel and Readdy (*J. Comb. Algebra*, 2022, arXiv:1912.00506, §6)
write that they do not understand the proof of its Lemma 4.7, which belongs to the local part. Lemma B.0 proves the local
part that we need. For affine arrangements in dimension ≤ 3, Okazaki and Yanagawa (*J. Combin. Theory Ser. A*, 2018,
arXiv:1512.06040, Remark 6.5 (2)) also indicate, with a sketched argument, that the bounded complex is a ball when the
plane at infinity is in general position.

### B.2 Membrane

**Lemma B.2.** Let a be a 1-cycle (mod 2) of D_T. There is a set Σ of interior segments such that ∂Σ = a in D_B. Let Z_Σ
be the set of **empty** cells (bounded, outside T) neighbouring a segment of Σ. For c ∈ Z_Σ, the set Σ_c of the segments
of Σ that are edges of c is non-empty, and every facet of c contains an even number of them.

*Proof.* D_T is a subcomplex of D_B, and H₁(D_B) = 0: we obtain Σ, a sum of squares. Let φ be a facet of c ∈ Z_Σ. Let
d be the other cell of φ. If d is unbounded, no segment of ∂φ is interior, since d is one of its neighbouring cells: the
number of segments of Σ on ∂φ is 0. If d is bounded, φ is an edge of D_B, but not of D_T, since c ∉ T. So its coefficient
in ∂Σ = a is 0 (mod 2). By B.1, this coefficient is the number of segments of Σ on ∂φ modulo 2, so this number is even.
The segments of Σ neighbouring c are edges of c, hence Σ_c ≠ ∅. ∎

Since 𝒜 is simple, c is a simple polytope. Its *facet graph* G\*(c), whose vertices are the facets and whose edges are the
edges of c, is a triangulation of the sphere ∂c: one triangle per vertex of c. Σ_c is a non-empty subgraph of G\*(c) all of
whose degrees are even.

For k ≤ 5, there is no interior segment, because at most three half-spaces bound nothing (the union of the closures of the
four neighbouring cells of a segment carried by Hᵢ ∩ Hⱼ is ⋂\_{l≠i,j} h_l, as in B.3 (c); for k ≤ 5 this is an intersection
of at most three half-spaces, hence unbounded). Then Σ = ∅, a = 0, and Theorem 2 is immediate. **From now on k = 6.**

### B.3 The Gale dual of a bounded cell

Let c be a bounded cell, U = (u₁, …, u₆) with u_l = u_l(c), and c̄ = {x : u_l·x ≤ β_l for all l}. c is bounded if and only
if its recession cone {δ : u_l·δ ≤ 0 for all l} is zero, if and only if the u_l positively span R³, if and only if there is
λ > 0 with Σ λ_l u_l = 0. Let M be a 6×3 matrix whose columns form a basis of ker(U : R⁶ → R³), which has dimension 3, and
let u\*_l be its rows.

- *Duality.* {(u_l·δ)_l : δ ∈ R³} = (ker U)^⊥ = {μ : Σ μ_l u\*_l = 0}. So the vectors (u_l·δ)_l are exactly the linear
  dependences of the u\*_l.
- *Gale points.* λ = Mw for some w ∈ R³. The points p_l = u\*_l / λ_l satisfy ⟨p_l, w⟩ = 1: they are six points of an affine
  plane. μ is a linear dependence of the u\*_l if and only if ν = (μ_l λ_l) is an **affine** dependence of the p_l
  (Σ ν_l p_l = 0, Σ ν_l = 0), with the same signs.
- *General position.* u\*_i, u\*_j, u\*_k are dependent if and only if there is δ ≠ 0 with u_l·δ = 0 for the three remaining l,
  i.e. if and only if these three u_l are dependent. Since 𝒜 is simple, three of the p_l are never collinear.

Let P = {p₁, …, p₆}, P_A = {p_l : l ∈ A}, and let h be the number of vertices of conv P (h ≥ 3). We write Ā for the
complement of A in [6] = {1, …, 6}. A point interior to conv P′ (P′ not collinear) is a convex combination with weights
**all > 0** of the points of P′: write it as a combination of a point of conv P′ and of the barycentre of P′, with a weight
> 0 on the latter.

We say that {i, j} is an *interior pair* for c if ⋂\_{l≠i,j} h_l(c) is bounded. Two facets of c are *adjacent* if they
share an edge of c.

**Lemma B.3.**

(a) *Visibility.* For ∅ ≠ S ⊊ [6], there is δ with u_l·δ > 0 for l ∈ S and u_l·δ < 0 otherwise if and only if (S, S̄) is a
**strict** Radon partition of P: some point is a convex combination with weights > 0 of P_S and also of P_S̄. We then say
that S is *visible*.

(b) *Interior pairs.* ⋂\_{l≠i,j} h_l(c) is bounded if and only if [pᵢ, pⱼ] is a side of conv P. ⋂\_{l≠g} h_l(c) is unbounded
if and only if p_g is interior to conv P, and then H_g carries a facet of c.

(c) *Interior segments.* An edge e of c carried by Hᵢ ∩ Hⱼ is an interior segment if and only if ⋂\_{l≠i,j} h_l(c) is
bounded.

(d) *Connectedness.* If S is visible in the sense of (a) and contains only planes of facets of c, these facets induce a
connected subgraph of G\*(c). In particular, if S = {F, F′}, the facets F and F′ are adjacent.

*Proof.* (a) The dependence (u_l·δ)_l has the required signs if and only if the corresponding affine dependence ν has them.
Then write Σ_S ν_l p_l = Σ_S̄ |ν_l| p_l and divide by Σ_S ν_l > 0.

(b) The polyhedron is unbounded if and only if there is δ ≠ 0 with u_l·δ ≤ 0 for l ∉ {i, j}. Since c is bounded, such a δ has
a coordinate u_l·δ > 0, necessarily at i or at j. This is equivalent to an affine dependence ν ≠ 0 with positive part
A ⊂ {i, j}, A ≠ ∅, i.e. to conv(P_A) ∩ conv(P_Ā) ≠ ∅ for such an A. For A = {i}, this says that pᵢ is not a vertex of the
hull. For A = {i, j}, with pᵢ and pⱼ vertices, this says that [pᵢ, pⱼ] is not a side. A side has a supporting line that
leaves the four other points strictly on one side. A diagonal cuts the polygon into two parts, each of which contains a
vertex; the segment joining them crosses the diagonal in [pᵢ, pⱼ]. The same argument works for a single index g. Finally, if
H_g carried no facet, the inequality g would be redundant, and ⋂\_{l≠g} h_l(c) = c̄ would be bounded.

(c) The neighbouring cells of e have the signs of c outside {i, j} and arbitrary signs at i, j. The union of their closures is
⋂\_{l≠i,j} h_l(c). It is bounded if and only if the four cells are.

(d) Let δ be as in (a). δ is parallel to no facet, since the signs are strict. The facets F of c with u_F·δ > 0, i.e. those of
S, form the part of ∂c seen from the direction δ. It projects bijectively, along δ, onto the convex polygon that is the
projection of c, and it tiles this polygon. The adjacency graph of a polygonal tiling of a disc is connected, and adjacency
in the projection is adjacency in c. ∎

### B.4 Belts are local

**Lemma B.4.** Let c ∈ Z_Σ. The h planes of the vertices of conv P are facets of c. In the order of the polygon, F₁, …, F_h,
they form a cycle of G\*(c), the **belt**, and Σ_c is the set of the edges F_r ∩ F_{r+1}. Moreover h ∈ {3, 4}, and:

- if h = 3, the three edges of Σ_c are those of a vertex u = F₁ ∩ F₂ ∩ F₃ of c;
- if h = 4, Σ_c consists of the four edges that border an edge [u, v] of c, the *central edge*, carried by the line of a
  diagonal pair, for example F₁ ∩ F₃, with u = F₁F₂F₃ and v = F₁F₃F₄.

One of the two sides of the belt on ∂c, the **anchor side**, contains no facet outside the belt. It contains u, or [u, v].

*Proof.*

- *Σ_c is the belt.* By B.3 (b) and (c), every edge of Σ_c is carried by a line Hᵢ ∩ Hⱼ where [pᵢ, pⱼ] is a side of conv P.
  c has at most one edge per line, since it is convex. Seen in G\*(c), Σ_c is therefore a non-empty subgraph with even
  degrees of the cycle of the h sides. It is the whole cycle. So the h planes carry facets, and the edges F_r ∩ F_{r+1} are
  edges of c.
- *h ≤ 4.* Let p_r and p_s be two non-consecutive vertices of the hull, and ℓ the line p_rp_s. There remain vertices of the
  hull on both sides of ℓ. So ℓ cuts the interior of conv(P ∖ {p_r, p_s}) in a non-empty open interval J. J is contained in
  [p_r, p_s] and contains neither p_r nor p_s, which are outside conv(P ∖ {p_r, p_s}). A point of J gives a strict Radon
  partition ({r, s}, rest). By B.3 (a) and (d), F_r and F_s are adjacent. The h planes are pairwise adjacent:
  K_h ⊂ G\*(c), which is planar, so h ≤ 4.
- *The other planes are on the same side.* If p_g and p_{g′} are interior, [p_g, p_{g′}] is interior to
  conv P = conv(P ∖ {p_g, p_{g′}}). So the partition ({g, g′}, rest) is strictly Radon, and the facets g and g′ are adjacent
  by B.3 (b) and (d). These 6 − h ≥ 2 facets, pairwise adjacent, are on the same side of the belt cycle on the sphere ∂c
  (polygonal Jordan theorem; an edge of the plane graph does not cross the cycle).
- *The anchor side.* The other side contains no vertex of G\*(c). It is triangulated by triangles of G\*(c) all of whose
  vertices are on the belt. For h = 3, it is a single triangle, i.e. a vertex u of c. For h = 4, it is a quadrilateral without
  interior vertex. It has a single chord, say F₁F₃, and two triangles, i.e. two vertices u and v joined by the edge of c
  carried by F₁ ∩ F₃. ∎

For a facet F of the belt, with neighbours G₁ and G₂ in the belt, let e₁ ⊂ F ∩ G₁ and e₂ ⊂ F ∩ G₂ be its belt edges. The
**anchor arc** of c in F is the arc of ∂F between e₁ and e₂ on the anchor side. It is either the vertex u = e₁ ∩ e₂ or the
central edge (if F contains it).

### B.5 Compatibility of the anchors

For c ∈ Z_Σ, h(c) denotes the number h of Lemma B.4 for the cell c (not to be confused with the half-spaces h_l(c)). A
*belt facet* of c is a facet carried by one of the h planes of the belt.

**Lemma B.5.** Let c, d ∈ Z_Σ be separated by a 2-face φ ⊂ H_F, and suppose that φ is a belt facet of c. Then φ is a belt
facet of d, with the same edges e₁, e₂, and the anchor arcs of c and of d in φ coincide.

*Preliminary: reading d in the Gale diagram of c.* d and c differ only by the sign at F, so u_F(d) = −u_F(c) and
u_l(d) = u_l(c) for l ≠ F. A basis of ker U(d) is obtained by changing the sign of row F of M. So the Gale dependences of d are
those of c with the F coordinate changed in sign. This gives two criteria, expressed in P = P(c).

- **Visibility for d.** S is visible for d if and only if (S Δ {F}, complement) is a strict Radon partition of P.
- **Interior pairs for d.** For F ∉ {a, b}, {a, b} is interior for d if and only if the line p_ap_b leaves p_F strictly on one
  side and the three other points strictly on the other.

  *Proof.* By B.3 (b) applied to d, {a, b} is not interior for d if and only if there is an affine dependence ν ≠ 0 of P with
  ν_F ≥ 0 and ν_l ≤ 0 for l ∉ {a, b, F}. Put q_l = (p_l, 1) ∈ R³; an affine dependence is a relation Σ ν_l q_l = 0. Pass to the
  quotient R³ / span(q_a, q_b), which has dimension 1 (q_a and q_b are independent, since p_a ≠ p_b). This quotient is
  identified with R by φ_ab(q) = w·q, where w ≠ 0 satisfies w·q_a = w·q_b = 0. The function p ↦ w·(p, 1) is affine and
  vanishes exactly on the line p_ap_b. Such a ν exists if and only if the real numbers ε_l (w·q_l), where ε_F = +1 and
  ε_l = −1 for the three other l, have a non-zero combination with coefficients ≥ 0 and sum zero. Note that ν ≠ 0 forces a
  non-zero coefficient outside {a, b}, since q_a and q_b are independent. In dimension 1, such a combination exists if and
  only if these four real numbers are not all non-zero and of the same sign. This is the statement. ∎

(Here "{a, b} is interior for d" means that ⋂\_{l≠a,b} h_l(d) is bounded, i.e. that [a, b] is a side of the hull of the Gale
diagram of d.)

The pairs {F, G₁} and {F, G₂} are interior for c and for d, since e₁ and e₂ are interior segments, edges of c and of d
(B.3 (c)).

*Proof of Lemma B.5.* The edges of φ are edges of c and of d. The segments of Σ on ∂φ are in Σ_c, so they are exactly e₁ and
e₂. They are also in Σ_d: φ is a belt facet of d, with the same neighbours G₁ and G₂. Each anchor arc is a vertex or an edge. If
the two arcs differ, they are the two complementary arcs of ∂φ between e₁ and e₂, and ∂φ has **at most 4 sides**. We show
that this is impossible. Planes are written for their Gale points when no confusion is possible.

- *h(c) = 3.* The hull of P is the triangle p_{G₁} p_F p_{G₂}. The three other points are on the side of F with respect to the
  line G₁G₂. By the criterion, {G₁, G₂} is not interior for d. But F has G₁ and G₂ as neighbours in the belt of d: if h(d)
  were 3, this belt would be F, G₁, G₂, and {G₁, G₂} would be a side of the Gale hull of d, hence interior for d. So h(d) = 4,
  and the belt of d is G₁, F, G₂, Y with Y outside {F, G₁, G₂}. Let g and g′ be the two other planes. They are not vertices of
  the Gale hull of d, so they are facets of d (B.3 (b) for d). {F, g} is visible for d, since {F, g} Δ {F} = {g} and p_g,
  interior to the triangle, is a combination with weights > 0 of the five other points. By B.3 (d), F and g are adjacent in d,
  and so are F and g′. With the adjacencies F–G₁, F–G₂ and F–Y (the K₄ of the belt of d, B.4), φ has sides on five distinct
  lines. Contradiction.
- *h(d) = 3.* This is symmetric, since the roles of c and d are.
- *h(c) = h(d) = 4.* The hull of P is the quadrilateral G₁, F, G₂, X, in this order, and the interior points are g and g′. The
  fourth vertex of the belt of d is not X. Otherwise {G₂, X} would be interior for d, whereas the line G₂X, a side of conv P,
  leaves F on the same side as all the other points. Say it is g: the belt of d is G₁, F, G₂, g. By the K₄ of c and of d, φ has
  sides on G₁, G₂, X and g. Suppose that it has exactly 4, in the cyclic order e₁ (G₁), then an arc, e₂ (G₂), then the other
  arc. The two arcs are then edges: one is on F ∩ X, it is the central edge and the anchor arc of c, and the other is on
  F ∩ g. So the cyclic order of the neighbours of F in G\*(c) is G₁, X, G₂, g.
  - *g and X are not adjacent in c.* The facets G₁ and G₂ are adjacent in c (K₄). The 3-cycle F–G₁–G₂ of G\*(c) is a Jordan
    curve on ∂c. At F, the edges F–X and F–g leave on either side of this cycle, because X and g are separated by G₁ and G₂ in
    the cyclic order around F. So X and g are on either side of the cycle, and they are not adjacent.
  - *Yet they are.* {G₂, g} and {g, G₁} are sides of the belt of d, hence interior pairs for d. By the criterion, the lines
    p_{G₂}p_g and p_gp_{G₁} each separate p_F from all the other points. This forces p_g into the open triangle G₁FG₂.
    Otherwise p_g would be in the triangle G₁XG₂, and the line from p_{G₂} through p_g would leave the quadrilateral through
    the side ]X, G₁[. It would leave F and G₁ on the same side. The segment [p_X, p_g] then crosses the diagonal ]G₁, G₂[, and
    its points near p_g are interior to the triangle G₁FG₂, hence to conv{G₁, F, G₂, g′}. The partition ({X, g}, rest) is
    strictly Radon. By B.3 (b) and (d), X and g (facets of c) are adjacent. Contradiction. ∎

### B.6 Surgery: proof of Theorem 2

We work in the barycentric subdivision of the bounded faces. Let a be a 1-cycle of D_T, realised in |Δ(𝒰_T)| ⊂ int T (the dual
edge of φ = C | C′, the 2-face between the cells C and C′, is the path b_C b_φ b_C′). By B.1, every class of H₁(int T; F₂) is
represented in this way. Let Σ be given by B.2. The dual block of an interior segment e is the disc made of the 8 triangles
(b_e, b_φ, b_C), with φ ⊃ e a 2-face and C ⊃ φ a cell. Its boundary (mod 2) is the sum of the paths b_C b_φ b_C′ of the four
2-faces around e. So the 2-chain D = Σ_{e∈Σ} block(e) satisfies ∂D = a.

The triangles of D are in the cells of T, or in the cells c ∈ Z_Σ. For c ∈ Z_Σ, the part D_c of D in c is the cone with apex b_c
on γ_c = Σ b_e b_φ, where the sum runs over e ∈ Σ_c and over the two facets φ ⊃ e of c. Every b_e appears twice in γ_c, and every
b_φ an even number of times (B.2). So ∂D_c = γ_c. γ_c is a simple closed curve of ∂c that follows the belt: it crosses every
belt facet once, along b_{e₁} b_φ b_{e₂}. Let R_c be the 2-chain of ∂c bounded by γ_c **on the anchor side**. By B.4, its
triangles are on the belt facets: in each of them, it is the piece on the side of the anchor arc. Put

  D′ = D + Σ_{c∈Z_Σ} (D_c + R_c)   (mod 2), so that ∂D′ = a.

D′ no longer has a triangle inside an empty cell. Its other triangles are in T, or on a belt facet φ = c | d of some c ∈ Z_Σ.
Since φ contains an interior segment, d is bounded. If d ⊂ T, these triangles are in T. Otherwise d ∈ Z_Σ, and by B.5 the pieces
R_c ∩ φ and R_d ∩ φ are the same (same path b_{e₁} b_φ b_{e₂}, same anchor arc): they cancel. So D′ ⊂ T, and a = 0 in
H₁(T; F₂). ∎

---

## Appendix C. Proof of Theorem 3 (perturbation)

Let 𝒜 = {H₁, …, H_k} with k ≤ 6 and T a union of closed bounded cells c̄, for c ∈ 𝒞. Suppose T ≠ ∅, so k ≥ 4. The simple
arrangements form a dense open subset of R^{4k}, the complement of the zeros of the 3×3 determinants of the normals and of the
4×4 determinants of the (nᵢ, −dᵢ), which are polynomials that are not identically zero. Fix simple arrangements
𝒜ⁿ = {fᵢⁿ = 0}, with (nᵢⁿ, dᵢⁿ) → (nᵢ, dᵢ). The fᵢⁿ converge to the fᵢ uniformly on every bounded set. For a sign vector s, put
Pₛⁿ = {x : sᵢfᵢⁿ(x) ≥ 0 for all i}.

**Lemma C.1 (P1, identification by sign vectors).** Let c be a bounded cell of 𝒜, with sign vector s, and η > 0. For n large,
𝒜ⁿ has a cell with sign vector s, Pₛⁿ is its closure, it is bounded, and Pₛⁿ ⊂ N_η(c̄).

The identification is made by the **sign vector**, not by inclusion. Pₛⁿ is not contained in c̄, and new cells of 𝒜ⁿ may
overlap c̄ near the degenerate points. None of this is used.

*Proof.* Let z ∈ c. We have sᵢfᵢ(z) > 0, so sᵢfᵢⁿ(z) > 0 for n large. The convex open set {sᵢfᵢⁿ > 0 for all i} is non-empty,
and it is a cell of 𝒜ⁿ: it is connected, avoids the planes, and two points with different sign vectors are separated by a
plane. Its closure is Pₛⁿ (segments towards z). Suppose, after extraction, that there is xₙ ∈ Pₛⁿ with dist(xₙ, c̄) ≥ η. By
convexity, [z, xₙ] ⊂ Pₛⁿ, and this segment contains a point yₙ with dist(yₙ, c̄) = η. The yₙ are bounded; after extraction,
yₙ → y. By uniform convergence on bounded sets, sᵢfᵢ(y) = lim sᵢfᵢⁿ(yₙ) ≥ 0, so y ∈ c̄. But dist(y, c̄) = η.
Contradiction. ∎

Put Tⁿ = ⋃\_{c∈𝒞} P_{s(c)}ⁿ, where s(c) is the sign vector of c. For n large, it is a union of closed bounded cells of 𝒜ⁿ, and
Tⁿ ⊂ N_η(T).

**Lemma C.2 (P2).** Let W be the set of points of int T that lie on at most one plane of 𝒜. For every compact K ⊂ W, we have
K ⊂ int Tⁿ for n large.

*Proof.* Let x ∈ K. If x is in a cell c ⊂ T, there are ρ and δ > 0 such that s(c)ᵢfᵢ ≥ δ on B̄(x, ρ) for all i. For n large,
B(x, ρ) ⊂ P_{s(c)}ⁿ. Otherwise, x is in a 2-face carried by the single plane Hᵢ, and its two cells c₁, c₂ are in T, with sign
vectors that differ only at i; write sⱼ for their common sign at j ≠ i. Take ρ such that B̄(x, ρ) avoids the Hⱼ, j ≠ i. For n
large, sⱼfⱼⁿ > 0 on B̄(x, ρ) for j ≠ i. A point y of B(x, ρ) then satisfies the non-strict inequalities of s(c₁) if fᵢⁿ(y) has
the sign of s(c₁)ᵢ or is zero, and those of s(c₂) otherwise. So B(x, ρ) ⊂ Tⁿ. Conclude by a finite covering of K. ∎

**Lemma C.3 (P3).** There are an open set N ⊃ T of R³ and a retraction r : N → T.

*Proof.* Let Q be a cube containing N₁(T) in its interior, whose 6 planes are **distinct from those of 𝒜** (Q generic). The faces
of 𝒜 ∪ {planes of Q} contained in Q form a regular cell complex of convex polytopes. No plane of Q meets T, so T is a subcomplex
of it. Let X′ be its barycentric subdivision, T′ the (full) subcomplex that triangulates T, and A′ the full subcomplex spanned by
the barycentres of the faces not contained in T. A simplex of X′ (a chain of faces) has no vertex in A′ if and only if all its
faces are in T, i.e. if it is in T′. Lemma A.1, applied to K = X′ and A = A′ (with C = T′), shows that T = |T′| is a deformation
retract of Q ∖ |A′|. The faces of ∂Q are outside T, so ∂Q ⊂ |A′|, and N := Q ∖ |A′| = int Q ∖ |A′| is open in R³. ∎

**Proof of Theorem 3.** H₁(int T; F₂) = H₁(int T; Z) ⊗ F₂, since H₀ is free, and H₁(· ; Z) is generated by loops. By linearity, it
suffices to show that a loop γ of int T bounds in T.

- *We push γ into W.* The points of int T ∖ W are on the finite union of the lines Lᵢⱼ = Hᵢ ∩ Hⱼ. Cover γ by open balls
  B₀, …, B_m ⊂ int T, with subdivision steps smaller than the Lebesgue number. Replace γ by a polygon v₀v₁…v_m v₀ with
  vⱼ ∈ Bⱼ₋₁ ∩ Bⱼ (indices modulo m + 1). It is homotopic to γ in int T (straight-line homotopies in the convex balls). A segment
  [u, v] with u ∉ Lᵢⱼ meets Lᵢⱼ only if v is in the plane spanned by u and Lᵢⱼ. So we choose the vⱼ successively, in the open
  sets Bⱼ₋₁ ∩ Bⱼ, outside a finite union of lines and planes; the last point also avoids the planes coming from v₀. The support K
  of the polygon is a compact set contained in W.
- *It bounds in Tⁿ.* Let N and r be given by C.3, and η > 0 with N_η(T) ⊂ N (T is compact). For n large, and for a finite number
  of conditions, 𝒜ⁿ is simple with k ≤ 6 planes, Tⁿ is a union of closed bounded cells of 𝒜ⁿ, Tⁿ ⊂ N (C.1) and K ⊂ int Tⁿ
  (C.2). By Theorem 2, the cycle z of the polygon satisfies z = ∂ξ for a singular 2-chain ξ of Tⁿ.
- *It bounds in T.* r is the identity on T ⊃ K, so z = r_♯z = ∂(r_♯ξ), and r_♯ξ is a 2-chain of T. ∎

*Remark.* For k ≤ 6, no point of int T is on three or more planes. Otherwise, the intersection of the open half-spaces of the ≤ 3
other planes, on the side of this point, would have a bounded closure, the union of the neighbouring cells of the point. The push
off the lines remains necessary for C.2 as stated (points on exactly two planes), but it is elementary.

---

## Appendix D. Cell structure of a polyhedral surface (for Corollary C)

S satisfies hypotheses (i) to (iii) of Corollary C. A **vertex** is a point that belongs to at least three faces. An **edge** is the
closure of a component of the set of points that belong to exactly two faces. Hᵢ is the plane of the face Fᵢ. We use A.2 for the
polyhedron S.

**(a)** A point interior to a face Fᵢ belongs to no other face. Indeed, a small open disc D ⊂ int Fᵢ around p is open in S, by
invariance of domain. If p ∈ Fⱼ, j ≠ i, then interior points of Fⱼ are in D, which contradicts (ii).

**(b)** A point of the boundary ∂Fᵢ belongs to at least one other face. Otherwise, near p, S coincides with Fᵢ, whose link at p is an
arc and not a circle, which contradicts A.2.

**(c)** Let p be in exactly two faces i, j. The link of p is a circle made of two arcs, one per face: (ii) and (a) place p on both
boundaries, and a simple boundary passes only once through p. No interior point of one arc belongs to the other arc: near p, the
points of the corresponding ray would be interior to one of the two faces and would belong to the other, against (a). In particular,
the two arcs have disjoint interiors. But two arcs
with disjoint interiors whose union is a circle have the same endpoints. So the two sides of Fᵢ at p are carried by the same rays as
those of Fⱼ. If Hᵢ = Hⱼ, the two sectors are equal, which contradicts (ii), or complementary, and then i and j are adjacent and
coplanar, which contradicts (iii). So Hᵢ ≠ Hⱼ, and the two rays, carried by Lᵢⱼ = Hᵢ ∩ Hⱼ, are opposite. Near p, S is made of two
half-discs glued along Lᵢⱼ.

**(d)** Let v be a vertex. Its link is a circle made of one arc per face containing v. By the same argument as in (c), these arcs have
pairwise disjoint interiors. So they tile the circle in a cyclic order, and every point of the circle is an endpoint of at most two
of them. The number of these faces is deg v ≥ 3. Two consecutive arcs meet in the direction of a ray from v. The points of this ray
near v are in exactly these two faces, which are therefore adjacent, and not coplanar by (iii). The ray is carried by their common
line. If all the planes of the faces at v contained the same line ℓ, all these rays would be on ℓ, and there would be at most two of
them. So three of these planes have independent normals, and v is their only common point: **the vertices are finite in number**.

**(e)** By (c), a component of the points in exactly two faces i, j is a bounded open interval of Lᵢⱼ. Its endpoints are in Fᵢ ∩ Fⱼ.
They are not in exactly two faces, otherwise (c) would extend the interval: they are distinct vertices. Two edges with the same
endpoints are the same segment, hence the same edge. The 1-skeleton is a finite simple graph, each edge of which belongs to a single
pair of faces. The degree of a vertex in this graph is deg v ≥ 3, by (d).

**(f)** S is the disjoint union of the vertices, of the open edges (intervals) and of the interiors of faces (open discs, by (i)). By
(b), the boundary of each face is contained in the union of the edges and vertices. So we have a finite CW complex, and
χ(S) = V − E + F, with 2E = Σ deg v ≥ 3V. ∎

---

## References

Used in the proof:

- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002: Proposition 3.42, Theorem 3.43, Corollary 3.45, remark after
  Corollary 3.46. These numbers were checked on the online version.
- A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, 2nd ed., Cambridge University Press, 1999,
  Theorem 4.5.7. We have not consulted the book; the number is confirmed by later papers that cite it, such as Okazaki–Yanagawa.
- X. Dong, On the bounded complex of an affine oriented matroid, *Discrete Comput. Geom.* 35 (2006), 457–471, Theorem 6.11: second
  reference for the contractibility. The number is taken from Dong (2008), listed below.
- E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer, 1977, ch. 9. Checked on the table of contents only.

Quoted, but proved here: J. R. Munkres, *Elements of Algebraic Topology*, 1984, Lemma 70.1; G. Bredon, *Topology and Geometry*,
ch. VI, §8. Neither number was checked in the book.

Mentioned, not used: A. Hatcher, *Notes on Basic 3-Manifold Topology*, Lemmas 3.5 and 3.11; X. Dong, The bounded complex of a uniform
affine oriented matroid is a ball, *J. Combin. Theory Ser. A* 115 (2008), 651–661; R. Ehrenborg, S. Morel, M. Readdy, A generalization
of combinatorial identities for stable discrete series constants, *J. Comb. Algebra* (2022), arXiv:1912.00506; R. Okazaki,
K. Yanagawa, The Cohen–Macaulayness of the bounded complex of an affine oriented matroid, *J. Combin. Theory Ser. A* (2018),
arXiv:1512.06040.

The history of the statement and its references are in [README.md](README.md).
