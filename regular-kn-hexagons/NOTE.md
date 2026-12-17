# Hexagonal faces in the regular drawing of K_n

*Fransys — December 2026. Status: complete proof, checked by AI agents only; **not yet reviewed by a human
mathematician**. See [README](README.md#status) before relying on it.*

## Abstract

The regular drawing of K_n consists of the vertices of a regular n-gon together with all its sides and diagonals,
drawn as straight segments. We show that it has a bounded face with exactly six sides if and only if
n ∉ {3, 4, 5, 6, 7, 8, 10, 12, 14}. In particular n(6) = 15 in the notation of Problem 2 of Balko, Brötzner, Klute and
Tkadlec [BBKT], which settles the case k = 6 of that problem in its strong form (every n ≥ 15 works, and the complete
list of exceptions is determined). The proof gives two explicit families of hexagons, one for odd n ≥ 9 and one for
n ≥ 48, each proved by hand with elementary trigonometric inequalities. The remaining 16 even values 16 ≤ n ≤ 46 and
the 9 exceptional values are settled by exact (integer and cyclotomic) computation.

To our knowledge, this statement had not been settled before; [BBKT, Table 2] already lists 9 as the smallest n
with a 6-face. The second family extends the method of [BBKT, §7].

---

## 0. Statement

**Theorem.** For n ≥ 3, the regular drawing of K_n has a face of size 6 if and only if
n ∉ E := {3, 4, 5, 6, 7, 8, 10, 12, 14}.

*Corollaries.* (i) [BBKT, Problem 2], k = 6: n(6) = 15, and the set of n with a 6-face is {9, 11, 13} ∪ {n ≥ 15}.
(ii) OEIS [A067153](https://oeis.org/A067153) (number of hexagonal regions in a regular n-gon with all diagonals) is
zero exactly for n ∈ {6, 7, 8, 10, 12, 14} among n ≥ 6.

*Plan.* A: odd n ≥ 9 (§3, by hand). B: n ≥ 48 (§4, by hand). C+: even 16 ≤ n ≤ 46, existence, and C−: n ∈ E,
non-existence (appendix, exact computation). A ∪ B ∪ C+ = {9, 11, 13} ∪ {n ≥ 15}, the complement of E in {n ≥ 3}.

## 1. Setting

P_k = e^{2iπk/n}, k ∈ Z/nZ (−k = n − k); x = π/n; s(t) = sin(tx), c(t) = cos(tx), and s_t, c_t are short for
s(t), c(t). [a,b] is the segment P_aP_b (a *chord*: side or diagonal); D_n is the union of all chords. A **face** is a
connected component of R² ∖ D_n; the **size** of a bounded face is the number of vertices of the polygon it forms
[BBKT, §1]. Distinct chords have distinct lines, and a line meets the closed disk along its chord (if any), so **a
chord meets a subset of the closed disk exactly as its line does**. For a chord c, f_c is an affine form vanishing on
its line; when P_0 ∉ c we normalise it by f_c(P_0) > 0 and set N(c) = {f_c ≥ 0} ("near" side, containing P_0) and
F(c) = {f_c ≤ 0} ("far" side).

**Lemma 1 (face).** Let H be a compact convex polygon with non-empty interior, contained in the polygon
P_0…P_{n−1}, such that ∂H ⊂ D_n and no chord meets int(H). Then int(H) is a bounded face, its size is the number of
corners of H (vertices with angle < π), and the points of ∂H where two chords meet are exactly these corners.

*Proof.* int(H) is connected and avoids D_n; let Ω be its component. A path in Ω from int(H) to a point outside H
would cross ∂H ⊂ D_n, so Ω = int(H). A corner lies on two non-collinear edges, hence on two chords. Conversely, let v
lie on two chords and in the relative interior of an edge e of H with line ℓ. Then v ≠ P_k (a point P_k is extreme
in the polygon, hence interior to no segment containing it). A chord c ≠ ℓ through v therefore has no endpoint at v:
it crosses ℓ at v and enters int(H), which is excluded. So both readings of "size" agree. ∎

*Complement.* Every bounded face F is the interior of a convex polygon H satisfying the hypotheses of Lemma 1.
Indeed a chord is the intersection of its line with the polygon P_0…P_{n−1} (its endpoints are extreme points), so
int(polygon) ∖ D_n = int(polygon) ∖ (union of the lines of the chords), whose components are open cells of a finite
line arrangement, hence open convex polygons. F lies in the polygon and avoids its boundary (⊂ D_n), so it is such a
cell, and H = F̄ works. ∎

**Formula (I1).** The chord with endpoints e^{iα}, e^{iβ} has the form
f(X) = X·(cos((α+β)/2), sin((α+β)/2)) − cos((β−α)/2), and f(e^{iφ}) = −2 sin((φ−α)/2) sin((φ−β)/2).

## 2. Two lemmas shared by A and B

For 1 ≤ k ≤ n − 2, let **T_k** be the triangle P_0P_kP_{k+1}, and for 1 ≤ j ≤ k, 1 ≤ i ≤ n−1−k, let
**c_ij** = [−i, j].

**Lemma 2 (slit).** (a) A chord meeting int(T_k) is some c_ij with (i,j) ≠ (n−1−k, k).
(b) For such a c_ij: f(P_0) = 2s(i)s(j) > 0, f(P_k) = −2s(k+i)s(k−j) ≤ 0, f(P_{k+1}) = −2s(k+1+i)s(k+1−j) ≤ 0, not
both zero. Its line meets [P_0,P_k] at X ≠ P_0 and [P_0,P_{k+1}] at X′ ≠ P_0, with
  **ρ := |P_0X|/|XP_k| = s(i)s(j) / (s(k+i)s(k−j))**,  **ρ′ := |P_0X′|/|X′P_{k+1}| = s(i)s(j) / (s(k+1+i)s(k+1−j))**,
with values in (0, +∞] (+∞ iff X = P_k, resp. X′ = P_{k+1}).
(c) ρ and ρ′ are non-decreasing in i and in j. ρ is strictly increasing in j on 1…k (+∞ only at j = k) and, for
j < k, strictly increasing in i; ρ′ is strictly increasing in i on 1…n−1−k (+∞ only at i = n−1−k) and, for
i < n−1−k, strictly increasing in j.

*Proof.* (a) The vertices 0, k, k+1 split the indices into three closed arcs {0,…,k}, {k,k+1}, {k+1,…,n−1,0}. The
points P_v of one arc lie in a convex set (disk ∩ the closed half-plane bounded by a side of T_k, opposite to the
third vertex) disjoint from int(T_k); a chord with both endpoints in one arc avoids it. The others have one endpoint
j ∈ {1,…,k} and the other −i ∈ {k+1,…,n−1}, except when both lie in {k, k+1}.
(b) (I1) with α = −2ix, β = 2jx; the signs come from 0 < i, j, k+i ≤ n−1, 0 ≤ k−j, k+1+i ≤ n, and both zeros at once
give [k, k+1]. ρ = f(P_0)/(−f(P_k)) by affinity.
(c) By product-to-sum, s(p+1)s(q) − s(p)s(q+1) = s(1)s(q−p) and s(p+1)s(q+1) − s(p)s(q) = s(1)s(p+q+1). Applied to
s(i)/s(k+i) (q − p = k), s(j)/s(k−j) (p + q + 1 = k), and likewise for ρ′ (with k+1), they give differences
s(1)s(k), s(1)s(k+1) > 0: each factor is strictly increasing, and finite except s(j)/s(k−j) at j = k and
s(i)/s(k+1+i) at i = n−1−k. (All strict uses below concern finite values.) ∎

**Lemma 3 (comparison).** Let Δ = P_0YY′ be a triangle contained in the closed disk and c a chord with
f_c(P_0) > 0 ≥ f_c(Y), f_c(Y′). Its line meets [P_0,Y] at X_c ≠ P_0 and [P_0,Y′] at X′_c ≠ P_0, and
Δ ∩ N(c) = triangle P_0X_cX′_c, Δ ∩ F(c) = conv(X_c, Y, Y′, X′_c), c ∩ Δ = [X_c, X′_c]. If two such chords c, e satisfy
X_c ∈ [P_0, X_e] and X′_c ∈ [P_0, X′_e] ("c is nearer than e"), then c ∩ Δ ⊂ Δ ∩ N(c) ⊂ N(e) and Δ ∩ F(e) ⊂ F(c).
If X_c ∈ [X_e, Y] and X′_c ∈ [X′_e, Y′], then c ∩ Δ ⊂ F(e).

*Proof.* A half-plane meets a triangle in the convex hull of the vertices it contains and of the zeros of f on the
sides. The inclusions hold because the endpoints of the segment (resp. the vertices of the quadrilateral) lie in the
target convex set. ∎

With Lemma 2, "nearer" is read on the ratios: X_c ∈ [P_0, X_e] ⇔ ρ(c) ≤ ρ(e).

## 3. Theorem A: odd n ≥ 9

**Theorem A.** For n = 2m+1 ≥ 9, the chords c12 = [−1,2], [0,m], c31 = [−3,1], c13 = [−1,3], [0,m+1], c21 = [−2,1],
in this cyclic order, bound a face of size 6.

*Setting.* k = m, T = T_m, n−1−k = m. Since (m+½)x = π/2: r1 := ρ = s(i)s(j)/(c(i−½)c(j+½)) and r2 := ρ′ = r1(j,i).
The reflection σ: (X,Y) ↦ (X,−Y) maps P_k to P_{−k}, c_ij to c_ji, and T to T. M = (−cos x, 0) is the midpoint of
[P_m,P_{m+1}]; T⁺ = P_0P_mM, T⁻ = σ(T⁺). For c = c_ij ≠ [m, m+1], f(M) = (f(P_m)+f(P_{m+1}))/2 < 0, so Lemma 3
applies to T⁺ (Y = P_m, Y′ = M), and the line crosses the axis at Z ∈ ]P_0, M[ at depth
**D(i,j) := 1 − abscissa(Z) = 2s(i)s(j)/c(j−i) = 1 − c(i+j)/c(j−i)** (because f((1−d,0)) = 2s(i)s(j) − d·c(j−i),
and |j−i| ≤ m−1). D is symmetric and strictly increasing in i and j
(c(i+j)c(j+1−i) − c(i+j+1)c(j−i) = s(2i)s(1) > 0).

**Six inequalities** (n ≥ 9; positive factors omitted; identities by product-to-sum):

| | Statement | Identity | Sign |
|---|---|---|---|
| H1a | r1(2,1) < r1(1,2) | c(3/2)² − c(½)c(5/2) = sin²x | > 0 |
| H1b | r1(1,2) < r1(3,1) | s3c(½) − s2c(3/2) = ½[s(5/2) − s(½)] | > 0 |
| H1c | r1(3,1) < r1(1,3) | c(5/2)c(3/2) − c(½)c(7/2) = ½(c1 − c3) | > 0 |
| E1 | r1(1,4) ≥ r1(3,1) | 4[s4c(5/2)c(3/2) − s3c(½)c(9/2)] = s1+s3+(s5+s2−s7) | > 0 if n ≥ 11; n = 9: r1(1,4) = +∞ |
| E4 | r1(2,2) ≥ r1(3,1) | s2² − s1s3 = sin²x | > 0 |
| E5 | D(2,2) ≥ D(1,3) | s2²c2 − s1s3 = ½c4(1 − c2) | > 0 (c4 > 0 since n ≥ 9) |

(E1: s5 + s2 − s7 = s5(1−c2) + s2(1−c5) > 0 and 7x < π for n ≥ 11; the reduced form assumes c(9/2) > 0, i.e. n ≥ 10.)

**Shape.** Let H = T ∩ F(c12) ∩ F(c21) ∩ N(c13) ∩ N(c31); σ(H) = H. In T⁺ (coordinates r1 and D; D(1,2) = D(2,1), so
X_A := c12 ∩ c21 lies on the axis, and likewise X_B := c13 ∩ c31): c21 is nearer than c12 (H1a), so
T⁺ ∩ F(c12) ⊂ F(c21); c31 is nearer than c13 (H1c), so T⁺ ∩ N(c31) ⊂ N(c13) (Lemma 3). Hence
H⁺ := H ∩ T⁺ = T⁺ ∩ F(c12) ∩ N(c31). c12 is strictly nearer than c31 (H1b, and D(1,2) < D(1,3)): with
U1 = c12 ∩ [0,m], L1 = c31 ∩ [0,m], we get U1 ∈ ]P_0, L1[, X_A ∈ ]P_0, X_B[, and H⁺ is the triangle P_0L1X_B minus
the open triangle cut off on the P_0 side by c12, i.e. the convex quadrilateral X_A U1 L1 X_B. By σ,
H⁻ = X_A U2 L2 X_B, and H = H⁺ ∪ H⁻ is the convex hexagon X_A U1 L1 X_B L2 U2: its angles at U1, L1, U2, L2 are those
of the quadrilaterals, and its angles at X_A, X_B are < π (two distinct lines cross there and H lies in one of their
sectors). The six corners lie in the open disk and the edges lie on the six chords of the statement.

**No chord meets int(H).** int(H) ⊂ {f_c12 < 0, f_c21 < 0, f_c13 > 0, f_c31 > 0}. Let c be a chord. If c does not
meet int(T) there is nothing to do (this covers [0,m], [0,m+1], [m,m+1]). The four chords c12, c21, c13, c31 leave H
in a closed half-plane. Otherwise c = c_ij (Lemma 2a), and c ∩ T = (c ∩ T⁺) ∪ (c ∩ T⁻). By Lemma 3 in T⁺ (r1, D) and
in T⁻ (r2, D; σ(c12) = c21, σ(c31) = c13):
* **above**: if r1(c), r2(c) ≤ r1(1,2) and D(c) ≤ D(1,2), then c ∩ T⁺ ⊂ N(c12) and c ∩ T⁻ ⊂ N(c21);
* **below**: if r1(c), r2(c) ≥ r1(3,1) and D(c) ≥ D(1,3), then c ∩ T⁺ ⊂ F(c31) and c ∩ T⁻ ⊂ F(c13).

Every c_ij ∉ {c12, c21, c13, c31} falls in one of the two cases (monotonicity, Lemma 2c and D): (1,1) is above;
i, j ≥ 2 is below (r1, r2 ≥ r1(2,2) ≥ r1(3,1) by E4; D ≥ D(2,2) ≥ D(1,3) by E5); i = 1, j ≥ 4 is below
(r1 ≥ r1(1,4) ≥ r1(3,1) by E1; r2 = r1(j,1) ≥ r1(4,1) > r1(3,1); D ≥ D(1,4) > D(1,3)); j = 1, i ≥ 4 by symmetry.
Lemma 1 concludes. ∎

(For n = 7, E5 fails and [−2,2] crosses H: 9 is the threshold of this family.)

## 4. Theorem B: n ≥ 48

**Theorem B.** For every n ≥ 48, the chords [0,7], [1,−7], [−2,2], [−1,3], [0,8], [1,−6], in this cyclic order,
bound a face of size 6.

*Setting.* k = 7, T = T_7 = P_0P_7P_8; ρ, ρ′ as in Lemma 2 (sides [0,7] and [0,8]). The other four chords are c_ij's:
**L5 = c_{6,1} = [1,−6]**, **L1 = c_{7,1} = [1,−7]**, **a = c_{1,3} = [−1,3]**, **b = c_{2,2} = [−2,2]**. The
reflection σ′: P_k ↦ P_{1−k} swaps [0,7] ↔ L5, [0,8] ↔ L1, a ↔ b. We have 0 < x ≤ π/48, so 15x < π/2.

**Proposition S (threshold).** For 0 < x ≤ π/48: s3 s7 s14 − s5 s6 s9 > 0.

*Proof.* Product-to-sum gives s3s7s14 − s5s6s9 = s1 s3 s8 · h(x) with h = 2c12 + 2c10 − 2c2 − 1. Then
h′ = −24s12 − 20s10 + 4s2 < 0 on (0, π/48] (s10 > s2 > 0), so h ≥ h(π/48) = √2 − 1 − 4 sin(π/8) sin(π/12). Both
terms are positive, with squares 3 − 2√2 and 4 − 2√3 − 2√2 + √6; so h(π/48) > 0 ⇔ 2√3 − √6 > 1 ⇔ 5 > 2√6 ⇔ 25 > 24. ∎

(False at x = π/47: h(π/47) ≈ −0.022. This is the only place where 48 enters sharply; the family B is a face for no
n in 16…47.)

**Lemma P (products of sines).** For 0 < x ≤ π/48 and integers 1 ≤ a_r, b_r ≤ 15 (r = 1…R):
  ∏ s(a_r) / ∏ s(b_r) ≥ (∏ a_r / ∏ b_r) · ∏_{a_r > b_r} (1 − 10 a_r² / 13824).

*Proof.* g(t) = sin t / t decreases on (0, π/2] (tan t > t) and g(t) ≥ 1 − t²/6. s(a)/s(b) = (a/b)·g(ax)/g(bx); if
a ≤ b the quotient of the g's is ≥ 1; otherwise it is ≥ g(ax) ≥ 1 − a²π²/(6·48²) > 1 − 10a²/13824 > 0 (π² < 10). ∎

**Inequalities for B** (0 < x ≤ π/48; ρ(i,j) = s(i)s(j)/(s(7+i)s(7−j)), ρ′(i,j) = s(i)s(j)/(s(8+i)s(8−j))):

| | Statement | Reduced form | Proof |
|---|---|---|---|
| (S) | ρ′(6,1) < ρ′(1,3) | s5s6s9 < s3s7s14 | Prop. S |
| (D3) | ρ′(1,3) < ρ′(2,2) | s2²s5s9 − s1s3s6s10 = 4 s1² s2 s3 s5 s8 > 0 | identity |
| (D4) | ρ′(2,2) < ρ′(7,1) | s1s6s10 − s2²s15 = 4 s1 s2 s3 s5 s8 > 0 | identity |
| (N1) | ρ(1,2) ≤ ρ(6,1) | s2s13 ≤ s5s8 | Lemma P: bound ≥ 1.51 |
| (N2) | ρ′(1,2) ≤ ρ′(6,1) | s2s7s14 ≤ s6²s9 | Lemma P: ≥ 1.61 |
| (F1) | ρ(1,4) ≥ ρ(7,1) | s3s7s8 ≤ s4s6s14 | Lemma P: ≥ 1.69 |
| (F0) | ρ′(1,4) ≥ ρ′(7,1) | s9 ≤ s15 | sine increasing |
| (F4) | ρ(3,2) ≥ ρ(7,1) | s1s5s7s10 ≤ s2s3s6s14 | Lemma P: ≥ 1.23 |
| (F5) | ρ′(3,2) ≥ ρ′(7,1) | s1s6s11 ≤ s2s3s15 | Lemma P: ≥ 1.13 |

(Lemma P is applied with the indices sorted and paired in order; for example F5: (2,1), (3,6), (15,11), bound
(90/66)(1 − 40/13824)(1 − 2250/13824) > 1.13. Exact rational bounds: `scripts/checks/lemmaP.py`. Identities D3, D4:
s2² = s1s3 + s1²; s9s5 − s3s15 = s8s4 − s16s2 = 2s8s2(c2 − c8) and s10s6 − s3s15 − s1s15 = s8s4 − 2s1s16c1 =
2s8s2(c2 − c8); subtracting, s10s6 − s9s5 = s1s15. Hence D3 = s1s3(s5s9 − s6s10) + s1²s5s9 = s1²(s5s9 − s3s15)
and D4 = s1(s6s10 − s3s15 − s1s15), with c2 − c8 = 2s3s5. Symbolic check: `scripts/checks/identities.py`.)

**Shape.** By Lemma 2c, ρ(6,1) < ρ(7,1) and ρ′(6,1) < ρ′(7,1): L5 is strictly nearer than L1 in T. Let
V0 = L5 ∩ [0,7], V1 = L1 ∩ [0,7], V5 = L5 ∩ [0,8], W = L1 ∩ [0,8] (V0 ∈ ]P_0,V1[, V5 ∈ ]P_0,W[). By Lemma 3 (applied
to T, then to the triangle P_0V1W), **Q := T ∩ F(L5) ∩ N(L1) = conv(V0, V1, W, V5)**, a convex quadrilateral with
sides on [0,7], L1, [0,8], L5; σ′ fixes V0 and W and swaps V1 and V5, so σ′(Q) = Q.

By (S), (D3), (D4) and Lemma 2: a crosses the side ]V5, W[ at A, b crosses it at B, with A ∈ ]V5, B[. By σ′: b crosses
the side ]V1, W[ at B̃ = σ′(A), a crosses it at Ã = σ′(B), and B̃ ∈ ]V1, Ã[. A line carrying no side meets ∂Q in at
most two points: a ∩ Q = [A, Ã], b ∩ Q = [B̃, B]. Along ∂Q the order is V1, B̃, Ã, W, B, A, V5, V0: the endpoints
alternate, so a and b cross at a point V3 ∈ int(Q). Since V5 ∈ ]P_0, A[, V5 ∈ N(a); V0, V1 are on the same arc
A V5 V0 V1 Ã of ∂Q, so Q ∩ N(a) is the pentagon V0V1ÃAV5; b enters it at B̃ and leaves it through [Ã, A] at V3
(because B ∈ F(a) strictly). By (D3), A ∈ ]P_0, B[, so f_b(A) > 0: the arc V3 A V5 V0 V1 B̃ of the pentagon lies in
N(b), and the arc B̃ Ã V3 in F(b). Hence **H := Q ∩ N(a) ∩ N(b) is the convex hexagon V0 V1 V2 V3 V4 V5**, with
V2 = B̃ = L1 ∩ b, V4 = A = a ∩ [0,8], and edges on [0,7], L1, b, a, [0,8], L5 (the order of the statement); each
corner is the intersection of two distinct lines, hence has angle < π. H ⊂ T lies in the polygon and ∂H ⊂ D_n.

**No chord meets int(H).** int(H) ⊂ {f_L5 < 0, f_L1 > 0, f_a > 0, f_b > 0}. A chord that does not meet int(T) avoids
int(H) (this covers [0,7], [0,8]). L5, L1, a, b leave H in a closed half-plane. Otherwise c = c_ij with 1 ≤ j ≤ 7,
1 ≤ i ≤ n−8 (Lemma 2a), and by Lemma 3 it suffices that c be
* **near**: ρ(c) ≤ ρ(6,1) and ρ′(c) ≤ ρ′(6,1) (then c ∩ T ⊂ N(L5)), or
* **far**: ρ(c) ≥ ρ(7,1) and ρ′(c) ≥ ρ′(7,1) (then c ∩ T ⊂ F(L1)).

By monotonicity (Lemma 2c): j = 1 and i ≤ 5: near; j = 1 and i ≥ 8: far; j ≥ 2 and i ≥ 7: far (c dominates c_{7,1});
(1,2): near (N1, N2); (1,3) = a, (2,2) = b; i = 1, j ≥ 4: far (dominates (1,4); F1, F0); i ≥ 2, j ≥ 2,
(i,j) ≠ (2,2): dominates (3,2) — directly if j = 2, and via (2,3) if j ≥ 3, because
ρ(2,3) = s2s3/(s9s4) > s2s3/(s10s5) = ρ(3,2) and ρ′(2,3) = s2s3/(s10s5) > s2s3/(s11s6) = ρ′(3,2) (11x < π/2) — hence
far (F4, F5). All chords c_ij are covered. Lemma 1 concludes. ∎

No general-position assumption is used: the criteria are non-strict inequalities valid for every real x in
(0, π/48]; a chord through a corner is allowed.

## 5. Assembly

Odd n ≥ 9: Theorem A. n ≥ 48: Theorem B. Even 16 ≤ n ≤ 46: Theorem C+ (appendix). Union: {9, 11, 13} ∪ {n ≥ 15}.
n ∈ E: Theorem C− (appendix). The two sets partition {n ≥ 3}. n(6) = 15 since every n ≥ 15 has a hexagon and
14 ∈ E. ∎

---

## Appendix: the computed part

**Lemma 4 (face criterion, for the table).** Let L_1…L_6 be six distinct chords in cyclic order, V_i ∈ L_i ∩ L_{i+1};
(C1) the endpoints of L_i, L_{i+1} alternate on the circle (V_i is an interior crossing), or V_i is a common endpoint;
(C2) for every i and j ∉ {i−1, i}, the points V_j lie strictly on one side of the line of L_i; (C3) for every chord
c, the values f_c(V_j) are all ≥ 0 or all ≤ 0. Then int conv(V_1,…,V_6) is a face of size 6.

*Proof.* By (C2) the six V_j are distinct and each V_{i−1}V_i is an edge of the hull, whose line contains no other
corner: H = conv(V_j) is a strictly convex hexagon with edges in the L_i (V_{i−1}, V_i lie in the closed disk by (C1)).
By (C3), if f_c ≥ 0 at the six corners then f_c > 0 on int(H) (combination with positive weights of six non-collinear
points). Lemma 1 concludes. ∎

**Exact core** (`scripts/exact/exactcore.py`). The relevant signs (orientations, positions along a chord) are integer
polynomials in 2cos(2πk/n), 2sin(2πk/n). They are bracketed rigorously by interval arithmetic with directed rounding
on integers (π by Machin's formula, truncated series with bounded remainder); if the interval contains 0, an exact
zero test is performed in Z[x]/(x^M − 1) reduced modulo the cyclotomic polynomial Φ_M (M = lcm(n, 4)), then the
bracket is refined. No floating-point number is used in any decision.

**Theorem C+.** For each even n from 16 to 46, the six chords below, in this order, bound a 6-face: the criterion of
Lemma 4 is checked with the exact core (all n(n−1)/2 chords for (C3)). 16/16 cases, about 2 s.

| n | hexagon | | n | hexagon |
|---|---|---|---|---|
| 16 | [0,4] [1,7] [2,13] [1,6] [2,12] [3,15] | | 32 | [0,4] [1,8] [2,26] [1,9] [2,27] [3,31] |
| 18 | [0,7] [1,9] [4,15] [6,17] [2,12] [3,14] | | 34 | [0,4] [1,8] [2,28] [1,9] [2,29] [3,33] |
| 20 | [0,4] [1,7] [2,15] [1,8] [2,16] [3,19] | | 36 | [0,4] [1,8] [2,30] [1,9] [2,31] [3,35] |
| 22 | [0,5] [1,9] [2,17] [1,8] [2,16] [3,20] | | 38 | [0,4] [1,8] [2,32] [1,9] [2,33] [3,37] |
| 24 | [0,4] [1,8] [2,20] [1,7] [2,19] [3,23] | | 40 | [0,4] [1,8] [2,34] [1,9] [2,35] [3,39] |
| 26 | [0,4] [1,8] [2,22] [1,7] [2,21] [3,25] | | 42 | [0,5] [2,16] [3,37] [4,41] [2,15] [3,36] |
| 28 | [0,4] [1,8] [2,24] [1,7] [2,23] [3,27] | | 44 | [0,5] [1,11] [2,37] [1,10] [2,36] [3,42] |
| 30 | [0,5] [1,10] [2,24] [1,9] [2,23] [3,28] | | 46 | [0,5] [1,11] [2,39] [1,10] [2,38] [3,44] |

Replay: `python3 scripts/exact/certify_face.py table` (and `controls`: 18 controls, 6 positive cases certified and
12 negative cases rejected).

**Theorem C−.** For n ∈ E, D_n has no face of size 6. Method (`scripts/exact/enumerate_faces.py`): crossings by
alternation of endpoints; exact sorting of the crossings along each chord (concurrent crossings merged by exact
equality); exact plane graph; exact cyclic order at each vertex (the direction of P_b − P_a is encoded by the integer
(n + 2(a+b)) mod 4n); faces = orbits of σ(u→v) = (v→w), where w is the clockwise successor of u around v.

**Lemma 5 (orbits = faces).** For a connected plane graph drawn with segments and with the exact cyclic order,
F(σ(h)) = F(h) (the open sector between vu and vw contains no edge); the boundary of each bounded face is a convex
polygon (complement of Lemma 1) and that of the outer face is the cycle of sides, so σ runs through each boundary
entirely: orbits and faces are in bijection. ∎

The size of a face is the number of chord changes along its boundary (Lemma 1 and its complement). Result: no 6-face
for n ∈ E. As consistency checks (not used in the proof), the computed face counts match Euler's formula and OEIS
[A007678](https://oeis.org/A007678), [A067153](https://oeis.org/A067153) and [A331450](https://oeis.org/A331450).
Replay: `python3 scripts/exact/enumerate_faces.py 3 4 5 6 7 8 10 12 14` (about 2 s).

## Supplementary checks (not part of the proof)

* `scripts/checks/identities.py` (sympy): the product-to-sum identities of Lemma 2c, Proposition S, D3, D4, E4, with a
  planted false identity that must be rejected.
* `scripts/checks/lemmaP.py`: exact rational bounds of Lemma P for N1, N2, F0–F5.
* `scripts/checks/geomB.py` (mpmath, 60 digits): a numerical replay of the whole argument of §4 for sample n ≥ 48, and
  negative controls n = 30, 44, 46, 47 that must fail.
* `scripts/supplementary/certify_B2.py`: an independent, fully computer-checked certificate of Theorem B (exact
  rational Taylor bounds with bisection, 282 sign conditions on the continuous range x ∈ (0, π/48]);
  `negative_control.py` reruns it on (0, π/N] for N = 47, 46, 40 and must reject all three.

## References

[BBKT] M. Balko, A. Brötzner, F. Klute, J. Tkadlec, *Faces in rectilinear drawings of complete graphs*, European
Journal of Combinatorics (2025), [doi:10.1016/j.ejc.2025.104217](https://doi.org/10.1016/j.ejc.2025.104217);
[arXiv:2507.00313](https://arxiv.org/abs/2507.00313).

OEIS: [A007678](https://oeis.org/A007678), [A067153](https://oeis.org/A067153), [A331450](https://oeis.org/A331450).
