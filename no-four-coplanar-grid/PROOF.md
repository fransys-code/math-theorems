# More than n points of the n × n × n grid with no four coplanar

**Status.** This proof was written and reviewed by AI agents only. No human mathematician has checked it. It is not formalised in Lean. One part is computer assisted (Sections 12 to 14).

## 1. Result

Let [n]³ = {0, …, n−1}³. Let f(n) be the largest size of a subset of [n]³ with no four points in a common plane.

**Theorem 1 (computer assisted).** Put c₀ = (13173/10240)·(2/2.1)^{1/3} = 1.26567… . Then

    liminf_{n→∞} f(n)/n ≥ c₀ .

So for large n the grid [n]³ contains at least (1.2656 − o(1))·n points with no four coplanar.

A set of at least four points with no four coplanar has no three collinear points: three collinear points and any fourth point lie in a common plane.

**Trivial upper bound.** f(n) ≤ 3n, because each of the n planes z = const contains at most three points of the set.

A simpler density (uniform, with cells visited from the centre outwards) gives the weaker constant (2/1.6)^{1/3} = 1.0772… with about one second of computation (Theorem 16).

## 2. Earlier work and credit

**Lower bound.** The best earlier lower bound that we found is n − o(n). Take a prime p and the points (x, x² mod p, x³ mod p), 0 ≤ x < p (moment curve modulo p). No four of them are coplanar. Pór and Wood [PW] attribute this to Cohen, Eades, Lin and Ruskey [CELR]. For general n take the largest prime p ≤ n.

**A related theorem.** Ghosal, Goenka, Grebennikov, Keevash, Kwan and Pham [GGGKKP, Theorem 1.4] obtain (4−η)n points with at most four on a plane. In dimension d, for hyperplanes, their theorem needs at least d+1 points allowed on a hyperplane. So it does not cover the present problem, where at most d = 3 are allowed.

**The method in dimension 2.** The method is known in dimension 2. It comes from several recent public works.

- agolkjaoi [AG], public since 9 November 2026 (version 0.2 dated 10 November): the stopped process, the compensation on short lines, the mixed moments for trials common to two sites, and the use of weights saved at retirement. Prellberg says that he adapts the last three from this source. A supplement to [AG] uses the signed jumps of the density for integration; Prellberg does so after it, and we do so in (12.1).
- radon_spectrist [RS1, RS2], rStation papers 133 and 135, December 2026: the wavefront order of the sites, where only earlier points block a site, the integral of squared masses on the earlier parts of lines (with a related formulation in [AG], according to Prellberg), and the quadratic wavefront.
- T. Prellberg [P], arXiv:2612.12629, 7 December 2026. His Theorem 2 is the scheme that we adapt: one trial per site, an arbitrary order of the sites, and two inequalities, one on the mass of each line and one on the weight R_v of the earlier pairs that block v. We also adapt his single estimate for products of weights and indicators ([P], Lemma 3), his moments of the blocking cost under the law weighted by the saved weight Z_v, and his passage from R_v to an integral over directions with the factor log n, followed by a finite computation with a block density.

Related: CptDaviJones [CDJ] announces a Lean formalisation of a sweep theorem for an arbitrary order, in dimension 2 only. We read part of its README and did not recompile it. We do not use it.

**What appears to be new.** In searches made on 18 December 2026 we found no earlier statement of Theorem 1, and no earlier transfer of the ordered sweep to dimension 3. Only this transfer appears to be new. The method itself is not new. The transfer needs the following changes:

1. *Several common planes.* In the plane, a trial i and a site v have one common line. In space they have many common planes. We use one combined coefficient (5.1), and an inequality comparing it with the product over planes (Lemma 3(c), (d)).
2. *A potential for shared planes.* Two sites v, w also have many common planes. The cost of the trials that act on both through a common plane is not polynomially small. Lemma 6 absorbs it into a potential (7.2).
3. *A proximity rule.* After a selection, all active sites in a direction of small height from it are discarded. Without this rule a certain shared cost is of order 1 (remark in Section 5).
4. *Concentration by an exponential martingale.* For the mass used on a plane, Prellberg uses moments of order log³ n. These do not work here, because of item 2. Lemma 8 uses an exponential martingale.
5. *Skew lattices.* Normals of planes have height up to order n², not n. For height above n the lattice of a plane can be very skew. Lemma 4(a) and the error term of Theorem 13 treat this.
6. *A density, an order and a certificate in dimension 3* (Sections 12 and 13), including the second-order enclosure (12.5).

## 3. Overview

This section is informal. Nothing in it is used later.

Give each site i a mass m_i of order 1/n², with total mass about cn. Visit the sites in a fixed order. At the turn of site i, select it with probability p_i = m_i W_i. The weight W_i starts at 1. If a trial makes v illegal on success, v is removed on success, and its weight is multiplied by 1/(1−p) on failure. So the mean weight of v stays 1. If weights never became too large, the expected number of selected sites would be the total mass.

A site v is blocked when a plane through v contains three selected points. The weight of v grows at trial i when two selected points are already coplanar with v and i. So log W_v is about the sum over earlier triples coplanar with v, with mean R_v. We may allow W_v up to n^{2−ε}, because m_v W_v must stay small. This gives the condition R_v < 2 log n. The second condition is that each plane has mass less than 3. Theorem 2 says that these two conditions suffice. This is Part A.

Part B computes R_v. A plane with primitive normal of height h has mass of order 1/h, and about h² planes of height h pass through v. The triples on them weigh 1/h³ each, so the sum over h gives a logarithm. Its coefficient is an integral T(p) over directions, where only sites before v count. We need T ≤ 2 after scaling. The order of the sites matters: with uniform density and no gain from the order, T at the centre is too large and the method gives less than 1 (Proposition 18). A program bounds T for one explicit density and order.

**Conventions.** log is the natural logarithm. 𝔼 and ℙ denote expectation and probability. [x]₊ = max(x, 0). 1{…} is an indicator. ∎ ends a proof. C denotes a positive constant that may change from line to line. Letters introduced inside a lemma or proof are local to it.

---

# Part A. The criterion

## 4. Statement and notation

**Sites, heights, planes.** A *site* is a point of [n]³. The *height* h(a) of an integer vector a is its largest absolute coordinate. An integer vector is *primitive* if the gcd of its coordinates is 1. For sites a ≠ b, line(a,b) is their line, and d(a,b) is the height of its primitive direction. A plane with primitive integer normal ν has height h(ν). 𝓛 is the set of planes that contain three non-collinear sites. In Part A, "plane" without comment means a member of 𝓛. There are at most n⁹ of them. span(…) is the plane through the given non-collinear points.

**Masses and order.** Each site has a mass m_i with 0 ≤ m_i ≤ K/n². Sites of mass zero are omitted. The others form a list, ordered by an arbitrary total order <. Masses and order may depend on n and are fixed in advance. The total mass is at most Kn. For a plane L, A_L is the sum of m_i over the sites i ∈ L.

**Proper coplanarity.** Four distinct sites are *properly coplanar* if they are coplanar and no three of them are collinear. R_v is the sum of m_k m_j m_i over all k < j < i < v such that k, j, i, v are properly coplanar.

**Theorem 2 (criterion).** Let K > 0 and 0 < ε < 1/4 be fixed. Suppose that for all large n

    m_i ≤ K/n² for every site i,    A_L ≤ 3 − ε for every L ∈ 𝓛,    R_v ≤ (2 − 3ε) log n for every site v of the list.

Then the sweep of Section 5 always selects a set with no three collinear and no four coplanar points. The expected size of this set is Σ_i m_i − o(n), where o(n) depends only on K and ε.

In Part A, constants C depend on K and ε only, and C_k, C_r may also depend on k, r. "n large" depends on the same parameters. All estimates are uniform in sites, planes, order and masses.

**Parameters.**

    H = ⌈6K/(1−ε)⌉,   κ = min(1/20, ε),   θ = κ/32,   δ = n^{−κ/16} = n^{−2θ},   β = K n^{−ε} ≤ K n^{−κ}.

A plane L is *short* if h(L) ≤ H and *long* otherwise. By Lemma 4(a) below, A_L ≤ 6K/h(L). So A_L ≤ 1 − ε on long planes.

## 5. The sweep

**State.** Each site v has a weight W_v, initially 1. All sites are initially active. N_L is the number of sites selected so far on L. The turns follow the list. "At i⁻" means just before turn i, before the tests of turn i. 𝓕_{i−1} is the information available before turn i.

**Coefficients.** At the turn of an active site i, with weights and occupations at i⁻, put p_i = m_i W_i. For an active v > i let c_{vi} = 1 if a selected site lies on line(v,i), or if some long L containing v and i has N_L = 2. Let c_{vi} = 0 otherwise. Define a_{vi} by

    1 − a_{vi} = (1 − c_{vi}) · ∏_{short L ∋ v,i} (1 − 1/(3 − N_L)).                                  (5.1)

Below we show that an active site never lies on a plane with N_L ≥ 3, so (5.1) makes sense and 0 ≤ a_{vi} ≤ 1.

**Turn i.** If i is not active, nothing happens. If i is active, carry out the tests (5.4) to (5.7) below. If one fails, *cancel*: the trial of i and all later trials are skipped. Otherwise select i with probability p_i, using independent uniform variables. Let X_i be the indicator of selection. For each active v > i set

    W_v ← W_v · (1 − a_{vi} X_i)/(1 − a_{vi} p_i).                                                    (5.2)

Then do the following, in this order.

- *Remove* the sites of weight 0.
- *Retire* the active sites of weight at least n^{2−ε}.
- *Proximity rule*: if i was selected, *discard* every active v with d(v,i) ≤ n^κ.

Removed, retired and discarded sites are no longer active and are never tried. A site is also no longer active once its own turn is over. So after turn i, every active site v satisfies v > i.

**Legality.** Suppose four selected sites lie on L ∈ 𝓛. Let x₁ < x₂ < x₃ < x₄ be the first four. At the trial of x₃ we have N_L = 2, and a_{x₄,x₃} = 1: if L is short, the factor of L in (5.1) is 1 − 1/(3−2) = 0; if L is long, c = 1. So the success of x₃ removes x₄, a contradiction. The same argument shows that N_L ≤ 2 for every L containing an active site. Suppose x₁ < x₂ < x₃ are collinear and selected. Then c_{x₃,x₂} = 1 at the trial of x₂, so its success removes x₃, a contradiction. Suppose four selected points are coplanar. No three are collinear by the last argument, so their plane is in 𝓛, which is excluded. So the selected set has no three collinear and no four coplanar points. The same arguments and the proximity rule give:

    if x, y are selected and u is active, then x, y, u are not collinear;
    if x is selected and u is active, then d(x,u) > n^κ.                                              (5.3)

**Factor of a plane.** For L ∈ 𝓛 put, with the value of N_L before a trial, a_L = 1/(3 − N_L) if L is short, and a_L = 1{N_L = 2} if L is long. F_L is the product, over the trials i ∈ L made so far, of (1 − a_L X_i)/(1 − a_L p_i). F_L(i) is its value before trial i. S_L is the sum of p_i/F_L(i) over the trials i ∈ L made so far.

**Quantities used in the tests.** Write p̄_i = m_i W_i(i⁻) for a site i active at i⁻. It is defined even if the tests fail. If the trial is made, p̄_i = p_i.

- L is *loaded* at j if L is short, or if L is long and N_L = 2 at j⁻.
- U_{vw} at turn i is the sum of p̄_j over the turns j ≤ i with j < min(v,w) and j, v, w active at j⁻, such that either j ∈ line(v,w), or a_{vj} a_{wj} > 0 and the plane P = span(v,w,j) is **not** both loaded and of height at most n^θ.
- L is *saturated* when N_L ≥ 3. For L not saturated at j⁻, b^L_{uj} is defined by (5.1) with L left out of all planes, both in the definition of c and in the product. Put

      J_{L,j} = 3 · Σ m_u W_u(j⁻) 1{b^L_{uj} > 0},

  summed over the sites u ∈ L with u > j that are active at j⁻. If L is saturated at j⁻ put J_{L,j} = 0.
- B_L at turn i is the sum of p̄_j J_{L,j} over the turns j ≤ i with j active at j⁻.

**Tests at turn i** (i active at i⁻; all quantities computed from the state at i⁻):

    S_L + p̄_i/F_L(i) ≤ A_L + δ     for every L ∈ 𝓛 containing i;                                      (5.4)
    U_{vw} ≤ n^{−θ/2}               for every pair v ≠ w;                                             (5.5)
    J_{L,i} ≤ n^{−κ/2}              for every L ∈ 𝓛 that is not saturated;                             (5.6)
    B_L ≤ n^{κ/4}                   for every L ∈ 𝓛.                                                  (5.7)

All tests are 𝓕_{i−1}-measurable. So (5.4) to (5.7) hold, without overshoot, after every trial that is actually made. G denotes the event of cancellation.

**Saved weight.** Z_v is the weight of v at removal (then Z_v = 0), retirement, discard or cancellation, or just before its own turn, whichever comes first.

**Remark (why the proximity rule).** Suppose o, o′ are selected with line(v,o) and line(w,o′) both parallel to a short vector e. Then every trial i that has a selected point x on the line i + ℝe is coplanar with v, o, x and with w, o′, x. The shared cost for v and w is then of order 1. This has probability about 1/n, which is too large for Lemma 8. The rule removes this case. This remark is a heuristic explanation and is not used.

**Lemma 3 (pathwise facts).** Let n be large.

(a) p_i ≤ β and p̄_i ≤ β. Moreover 𝔼 Z_v = 1 and 0 ≤ Z_v ≤ 2n^{2−ε}.

(b) On a short L with N_L ≤ 2, F_L = (3 − N_L)/(3 − S_L). On a long L, F_L = 1 while N_L ≤ 1; while N_L = 2, 1/F_L = 1 − (S_L − S\*), where S\* is the value of S_L just after the second selection. At all times with N_L ≤ 2, 1/3 ≤ F_L ≤ C_F := 6/ε. The sum of p_i over the trials i ∈ L made while L is loaded is at most C.

(c) For each non-saturated L containing v and i, 1 − a_{vi} = (1 − a_L)(1 − b^L_{vi}). For X ∈ {0,1} and p = p_i < 1,

    (1 − a_{vi}X)/(1 − a_{vi}p) ≤ (1 − c_{vi}X)/(1 − c_{vi}p) · ∏_{short L ∋ v,i} (1 − a_L X)/(1 − a_L p).

(d) Let b = b^L_{vi}, and let μ be the quotient of the multiplier in (5.2) by (1 − a_L X)/(1 − a_L p). If a_L < 1, then 𝔼[μ | 𝓕_{i−1}] ≤ 1; μ = 1 if b = 0; on failure 0 ≤ μ − 1 ≤ 2bp; on success 0 ≤ μ ≤ 1. If a_L = 1, then μ = 1 on failure. These facts also hold for i ∉ L, with a_L replaced by 0 and b = a_{vi}.

*Proof.* (a) An active site has weight less than n^{2−ε}, and m_i ≤ K/n². This gives p_i, p̄_i ≤ β. The multipliers in (5.2) have conditional mean 1, and they are at most (1−β)^{−1} ≤ 2. So Z_v is the final value of a bounded stopped martingale that starts at 1, and Z_v ≤ 2n^{2−ε}.

(b) *Short L.* Put s = p_i/F_L(i), N = N_L, S = S_L before the trial. If F_L(i) = (3−N)/(3−S), then s/(3−S) = p_i/(3−N). The quotient of (3−N−X)/(3−S−s) by (3−N)/(3−S) is

    (1 − X/(3−N)) / (1 − s/(3−S)) = (1 − a_L X)/(1 − a_L p_i).

So the formula passes to the next step. *Long L.* While N ≤ 1, a_L = 0 and F_L = 1. While N = 2, a failure changes 1/F_L into (1−p_i)/F_L = 1/F_L − s. This gives the formula. *Bounds.* By (5.4), 3 − S_L ≥ ε − δ ≥ ε/2 on short planes, and 1 − S_L ≥ ε − δ ≥ ε/2 on long planes, for large n. This justifies the divisions inductively. It also gives the upper bounds 3·2/ε and 2/ε. The lower bounds are (3−N)/3 ≥ 1/3 and 1. *Last claim.* p_i = F_L(i)·s ≤ C_F s, and the sum of the s is at most A_L + δ ≤ 4.

(c) For short L, the factor of L is taken out of (5.1). For long L with N_L = 2, a_L = 1 and a_{vi} = 1, so both sides are 0. For long L with N_L ≤ 1, a_L = 0 and L does not contribute to c_{vi}. For the inequality it suffices to treat two factors a, b ∈ [0,1] with t = 1 − (1−a)(1−b), and to iterate. The numerators agree, since 1 − tX = (1−aX)(1−bX) for X ∈ {0,1}. For the denominators,

    (1−ap)(1−bp) = 1 − (a+b)p + abp² ≤ 1 − (a+b−ab)p = 1 − tp.

(d) Put t = a_{vi} = a_L + b − a_L b. On failure

    μ = (1 − a_L p)/(1 − tp) = 1 + b(1 − a_L)p/(1 − tp),

which lies between 1 and 1 + 2bp, as p ≤ β ≤ 1/2. If a_L = 1 this is 1. Let a_L < 1. On success μ = (1−b)(1−a_L p)/(1−tp), and (1−tp) − (1−b)(1−a_L p) = b(1−p) ≥ 0, so 0 ≤ μ ≤ 1. The conditional mean is (1−bp)(1−a_L p)/(1−tp), which is at most 1 by the inequality in (c). If b = 0 then t = a_L and μ = 1. ∎

## 6. Lattice lemmas

**Lemma 4.**

(a) If L ∈ 𝓛 has height h, then |L ∩ [n]³| ≤ 6n²/h. So A_L ≤ 6K/h. Also h ≤ 2n². Every plane with an integer normal, in 𝓛 or not, has mass at most 6K.

(b) A line whose direction has height d contains at most 1 + (n−1)/d sites. Its mass is at most K/n, and at most 2K/(nd) if it contains two sites.

(c) Let e be a primitive vector of height d. Among the planes with integer normal that contain a given line of direction e, at most max(1, 12t²/d) have height at most t. Two distinct such planes, of heights h₁, h₂, satisfy d ≤ 2h₁h₂. There is such a plane of height at most d, and it is in 𝓛 as soon as the line contains two sites.

(d) For t ≥ 1, at most 27t³ planes of height at most t pass through a given site, and at most 27t³ lines with direction of height at most t do.

*Proof.* **Fact.** Consider a translate of a planar lattice of covolume Δ, and a convex region of area S that contains N of its points, not all collinear. Then N ≤ 6S/Δ. Indeed, the convex hull of these points has a triangulation with all N points as vertices. It has at least N − 2 triangles, each of area at least Δ/2. So S ≥ (N−2)Δ/2. Also S ≥ Δ/2. Hence N ≤ 2S/Δ + 2 ≤ 6S/Δ.

(a) Let ν be the primitive normal. Project along a coordinate in which |ν| is maximal, say the third. The projection is injective on L. The sites of L go into a coset of the lattice {(a,b) : ν₁a + ν₂b ≡ 0 mod ν₃}. This lattice has index |ν₃| = h, because gcd(ν) = 1. The image lies in a square of area at most n². The Fact gives the first bound. The normal ν divides a cross product of two differences of sites, so h ≤ 2n². If the sites of a plane are collinear, its mass is at most n·K/n² ≤ 6K. Otherwise it is in 𝓛 and its mass is at most 6K/h ≤ 6K.

(b) Consecutive sites on the line differ by the primitive direction. This gives the count. The count is at most n, so the mass is at most K/n. If there are two sites then d ≤ n−1, so 1 + (n−1)/d ≤ 2(n−1)/d, and the mass is at most 2K/(nd).

(c) Suppose |e₃| = d. A normal ν satisfies e₁ν₁ + e₂ν₂ ≡ 0 mod d, and then ν₃ is determined. The pairs (ν₁,ν₂) form a lattice of covolume d, because gcd(e₁,e₂,d) = 1. Normals of height at most t give points in the square [−t,t]², of area 4t². If two planes have height at most t, then their normals together with 0 are not collinear, and the same holds for their projections. By the Fact there are at most 24t²/d such points. Each plane gives two of them (±ν). So there are at most 12t²/d planes. The cross product of the normals of two distinct planes is a nonzero integer multiple of e, and its height is at most 2h₁h₂. This gives d ≤ 2h₁h₂. If (e₁,e₂) ≠ (0,0), the vector (e₂,−e₁,0) divided by its gcd is a normal of height at most d. If e₁ = e₂ = 0, take (1,0,0). *Membership in 𝓛.* Let the line contain a site u and a second site. If (e₁,e₂) ≠ (0,0), the plane just constructed contains the direction (0,0,1), hence one of the sites u ± (0,0,1), which is off the line. If e = ±(0,0,1), the plane x₁ = u₁ contains n² sites.

(d) There are at most (2t+1)³ ≤ 27t³ integer vectors of height at most t. ∎

**Lemma 5 (sums of powers).** Let ℓ be a line with direction of height d, let P₀ be a plane containing ℓ, and let T ≥ 1. In (a), (b), (c) the sums are over L ∈ 𝓛 containing ℓ.

(a) Σ A_L² ≤ C(λ^{−2} + (log n)/d), where λ is the least height of a plane of 𝓛 containing ℓ. More generally, Σ_{h(L) > T} A_L² ≤ C(T^{−2} + (log n)/d).

(b) Σ_{L ≠ P₀} A_L² ≤ C((h(P₀)/d)² + (log n)/d).

(c) Σ_{h(L) > T} A_L³ ≤ C/T.

(d) For a site u: Σ_{L ∋ u} A_L³ ≤ C log n, and Σ_{L ∋ u, h(L) > T} A_L⁴ ≤ C/T.

*Proof.* Use A_L ≤ 6K/h(L), and split the heights into dyadic blocks t < h ≤ 2t. Only O(log n) blocks occur, since h ≤ 2n². By Lemma 4(c) a block contains at most 1 + 48t²/d planes through ℓ. So it contributes at most (1 + 48t²/d)(6K/t)^a to the sum of a-th powers. For (a) take a = 2 and start at t = λ/2, respectively at t = T. For (c) take a = 3 and start at t = T, with d ≥ 1. For (b), each L ≠ P₀ has height at least d/(2h(P₀)) by Lemma 4(c); take a = 2 and start at half this value. For (d), a block contains at most 27(2t)³ planes through u. For cubes each block contributes at most C. For fourth powers it contributes at most C/t. ∎

## 7. Products of weights

**Lemma 6.** Fix r ≥ 1. There are constants C_r, D_r such that the following holds for n large. Let distinct sites u₁, …, u_r be given, and attach to each u of them one factor M_u of the following types:

- (i) W_u(t⁻) for a fixed site t = t(u) ≤ u. It is understood as 0 if u is not active at t⁻, or if the process was cancelled at a turn before t. (The choice t = u gives p̄_u/m_u.)
- (ii) X_u/m_u.
- (iii) Z_u.

All choices are made before the sweep. Then 𝔼 ∏ M_u ≤ C_r. If moreover D ≥ D_r and no plane of height at most D contains two of the sites, then

    𝔼 ∏ M_u ≤ 1 + C_r (1/D + n^{−θ/2}).

*Proof.* **Potentials.** Put

    g₂(x) = eˣ,   g₁(x) = cosh x,   g₀(x) = eˣ/4 + e^{−x}(3/4 + x/2).

Then g_N(0) = 1, g_N′ = g_{N+1} − g_N for N = 0, 1, and g₂′ = g₂. For x ≥ 0 the following hold.

- The g_N are increasing and convex. For g₀: 4eˣ g₀″ = e^{2x} + 2x − 1 ≥ 0, and g₀′(0) = 0.
- g₀ ≤ g₁ ≤ g₂. Indeed g₁ − g₀ = g₀′ ≥ 0.
- g_{N+1} ≤ eˣ g_N for N = 0, 1. For N = 1: eˣ ≤ eˣ cosh x. For N = 0: cosh x ≤ eˣ g₀(x) = e^{2x}/4 + 3/4 + x/2, because both sides are 1 at x = 0 and the derivatives satisfy sinh x ≤ eˣ ≤ e^{2x}/2 + 1/2.
- For 0 ≤ x ≤ 1, g₀(x) ≤ 1 + x³, because g₀′ = g₁ − g₀ ≤ cosh x − 1 ≤ x².

Convexity gives

    g_N(x) ≥ g_N(y) + (x − y)(g_{N+1}(y) − g_N(y)),   0 ≤ y ≤ x,  N = 0, 1.                           (7.1)

Put r₂ = r(r−1)/2 and Γ = max(2e^{r₂}, 4C_F). Let H_r ≥ max(H, 2) be such that 6KΓ/H_r ≤ 1/2. Take n so large that Γδ ≤ 1/2 and 2Γβ ≤ 1. Put D_r = H_r.

**Process.** Represent M_u by a factor Y_u. It is the current weight W_u until it is frozen.

- In case (i) it is frozen at t(u)⁻.
- In cases (ii) and (iii) it is frozen at turn u. In case (ii) it is then replaced by X_u/m_u.
- It is also frozen on removal, retirement, discard and cancellation, if one of these comes earlier. On these events it is replaced by 0 in cases (i), (ii), and it keeps its value in case (iii).

While it is not frozen, the factor is *varying*, and then u is active. Let Y = ∏ Y_u. A pair π = {a,b} of sites of the tuple is *live* while both factors vary. For a live pair put

    Φ_π = ∏ g_{N_L}(Γ r_L)  over the planes L ∋ a, b with H_r < h(L) ≤ n^θ,    r_L = A_L + δ − S_L.  (7.2)

Put Φ_π = 1 once π is no longer live. By (5.4), r_L ≥ 0. Since a is active, N_L ≤ 2. Also Γ r_L ≤ Γ(6K/H_r + δ) ≤ 1. So Φ_π ≥ 1, and the end of liveness can only decrease Φ = ∏_π Φ_π.

**One turn, i not of type (ii).** Let i be tried, with p = p_i. First suppose that i is not a site of the tuple with a factor of type (ii). Let a_u = a_{ui} for the factors that vary after the trial of i. Freezing, or replacing by zero, at the end of the turn only decreases YΦ. Consider a live pair π that does not have i on its line. Exactly one plane containing π contains i, namely P = span(π, i). So only this plane is affected: the planes through line(π) partition the trials off that line. If H_r < h(P) ≤ n^θ, then r_P becomes r′ = r_P − s with s = p/F_P(i), and N_P becomes N_P + X_i.

- *Case N = N_P ≤ 1.* P is long, so s = p. Put 1 + η_π = g_{N+1}(Γr′)/g_N(Γr′). Then 0 ≤ η_π ≤ e − 1. By (7.1), on failure the ratio of Φ_π is at most f_π = 1/(1 + pΓη_π). Since pΓη_π ≤ 2Γβ ≤ 1, f_π ≤ exp(−pΓη_π/2). On success the ratio is at most f_π(1 + η_π).
- *Case N_P = 2.* On failure the ratio is f_π = exp(−Γs) ≤ exp(−4p), since s ≥ p/C_F and Γ ≥ 4C_F. On success a and b are removed.

Now consider a live pair π with i on line(π). On failure Φ_π does not increase, because the r_L decrease and the N_L do not change. On success there are two cases. If d(a,b) = d(i,a) ≤ n^κ, then a and b are discarded (or no longer active), and π is no longer live. If d(a,b) > n^κ > 2n^{2θ}, then by Lemma 4(c) at most **one** plane of height at most n^θ contains a and b. So Φ_π is multiplied by at most e, or a and b are removed.

Let λ_i be the number of live pairs with i on their line. Let f be the product of the f_π, and let Λ = e^{λ_i} ∏(1 + η_π), the product being over the pairs with N_P ≤ 1. Then

    𝔼[ratio of YΦ | 𝓕_{i−1}] ≤ f · [ (1−p) ∏ 1/(1−a_u p) + p Λ ∏ (1−a_u)/(1−a_u p) ]
                              ≤ f · [ 𝔼 ∏ mult_u + p(Λ − 1) ],                                          (7.3)

where mult_u = (1−a_u X_i)/(1−a_u p), because ∏(1−a_u)/(1−a_u p) ≤ 1. If some pair has N_P = 2, then a_u = 1 for its sites and the success term is 0, which is consistent.

Let b be the number of u with a_u > 0. If b ≤ 1, then 𝔼 ∏ mult_u ≤ 1. If b ≥ 2, it is at most (1−p)^{−b} ≤ e^{2pb} ≤ exp(4p·b(b−1)/2). There are at most r₂ pairs. So

    Λ − 1 ≤ [∏(1+η_π) − 1] + ∏(1+η_π)(e^{λ_i} − 1) ≤ e^{r₂} Σ η_π + e^{2r₂} λ_i.

Use e^x + y ≤ e^{x+y} for x, y ≥ 0. The right side of (7.3) is at most exp(p E_i), where

    E_i = 4·#{pairs with a_a a_b > 0} + e^{r₂} Σ η_π + e^{2r₂} λ_i
            − (Γ/2) Σ η_π − 4·#{pairs with N_P = 2, H_r < h(P) ≤ n^θ}
        ≤ 4·#{live pairs, i off line(π), a_a a_b > 0, not (N_P = 2 and H_r < h(P) ≤ n^θ)} + (4 + e^{2r₂}) λ_i.

Here we used Γ/2 ≥ e^{r₂}. Consider a live pair π counted in the first term of the last line, or a pair with i on its line. Either i is counted in U_π with mass p, or P is loaded with h(P) ≤ H_r. Indeed, a long loaded P with H_r < h(P) ≤ n^θ is exactly the case that was cancelled. By (5.5), the first kind contributes at most C_r n^{−θ/2} over the whole sweep. By Lemma 3(b), the second kind contributes at most C for each plane P of height at most H_r containing π. So, with E_i⁺ = max(E_i, 0) bounded as above, Y_tΦ_t exp(−Σ_{i≤t} p_i E_i⁺) is a supermartingale over such turns.

**One turn, i of type (ii).** Only success matters: 𝔼[(X_i/m_i)·(…) | 𝓕_{i−1}] = W_i 𝔼[(…) | 𝓕_{i−1}, success]. On success the multipliers are at most 1. The pairs containing i are no longer live. For a pair π not containing i, the ratio of Φ_π is at most g_{N+1}(Γr′)/g_N(Γr′) ≤ exp(Γr′) ≤ exp(Γ(A_P + δ)), where P = span(π, i) if i is off line(π). If i is on line(π) and d(a,b) ≤ n^κ, where π = {a,b}, then a and b are discarded on success (or are no longer active), π is no longer live, and the ratio of Φ_π is at most 1. If i is on line(π) and d(a,b) > n^κ, at most one plane of height at most n^θ contains π; call it P if it exists. In all cases where no plane P with H_r < h(P) ≤ n^θ occurs, the factor exp(Γ(A_P + δ)) is replaced by 1. So YΦ is multiplied by at most the deterministic number ∏ exp(Γ(A_P + δ)), over the pairs π not containing i. Each factor is at most e.

**Conclusion.** At the end Φ ≥ 1. Hence

    𝔼 ∏ M_u ≤ ∏_π ∏_{L ∋ π, H_r < h(L) ≤ n^θ} g₀(Γ(A_L + δ)) · ∏_{(i,π)} exp(Γ(A_P + δ))
                · exp( C_r n^{−θ/2} + C_r #{(π,L) : h(L) ≤ H_r, π ⊂ L} ),

where (i,π) runs over the sites i of type (ii) and the pairs π not containing i. We have g₀(Γ(A_L+δ)) ≤ 1 + Γ³(A_L+δ)³. By Lemma 4(c) at most 12n^{2θ} planes of height at most n^θ contain a given pair. Let T be the larger of H_r and the least height of a plane containing the pair. By Lemma 5(c), applied with T/2 ≥ 1,

    Σ (A_L + δ)³ ≤ 4 Σ A_L³ + 48 δ³ n^{2θ} ≤ C_r/T + C n^{−4θ}.

This gives the bound C_r in general. Suppose that no plane of height at most D contains two of the sites, with D ≥ H_r. Then the last count is 0, T ≥ D, and A_P ≤ 6K/D. This gives the second claim, since δ ≤ n^{−θ/2}. ∎

## 8. Deterministic sums

O denotes a set of at most k *old* sites. A *new* site is a site not in O and different from the fixed sites named in the statement. Put wt(x) = m_x for new x, and wt(x) = 1 for x ∈ O.

**Causes.** For sites u ≠ i, β_u(i) = β_u(i; O) is the sum of the weights of the *causes* for (u,i):

- type S: each short plane L containing u, i; weight 1;
- type C: each site x on line(u,i), x ≠ u, i; weight wt(x);
- type P: each long L containing u, i and each pair {x,y} ⊂ L such that x, y, u, i are properly coplanar; weight wt(x)wt(y).

A cause is symmetric in u and i, so β_u(i) = β_i(u). *If a_{ui} > 0 at i⁻ with u, i active, then there is a cause all of whose sites x, y are selected* (we call them witnesses). Indeed, if no short plane contains u, i and no selected site lies on line(u,i), then some long L ∋ u, i has N_L = 2. Its two selected sites x, y are properly coplanar with u, i, by (5.3) and since neither is on line(u,i).

For a plane P, β_u^P(i) is the same sum without the causes of type S or P that use the plane P.

For given u, i put O_L = (O ∩ L) minus line(u,i). A site o off line(u,i) lies in exactly one plane containing u, i. So the sum over causes of type P is at most

    Σ_L ( A_L²/2 + |O_L| A_L + |O_L|² ),  and at most k planes have O_L nonempty.                     (8.1)

The three terms come from pairs new-new, old-new and old-old.

**Special planes and lines.** Call *u-special*: the planes containing u of height at most n^κ (there are at most 27n^{3κ}, and the short planes through u are among them, for n large); the planes span(u,o,o′) with o, o′ ∈ O; the lines line(u,o), o ∈ O.

**Lemma 7.** Constants depend on k also. Let n be large.

(i) β_u(i) ≤ C log n.

(ii) Σ_i m_i β_u(i) ≤ C log n.

(iii) If i is on no u-special plane or line, then β_u(i) ≤ C n^{−κ} log n.

(iv) For every plane P ∈ 𝓛 and every u, Σ_{i∈P} m_i β_u^P(i) ≤ C n^{−κ} log n. If u ∈ P and h(P) ≤ n^κ, the sum is at most C n^{−3κ} log n.

(v) Σ_i m_i Σ_{x ∈ line(u,i), x ≠ u,i} m_x ≤ C/n.

(vi) Let v ≠ w. Let Θ be the sum of m_i m_x a(L_v) a(L_w) over new i, x such that L_v = span(v,i,x) and L_w = span(w,i,x) are defined and **distinct**, and **d(i,x) > n^κ**. Here a(L_v) = A_{L_v} + |(O ∩ L_v) minus line(v,i)|, and the same for w. Then Θ ≤ C n^{−κ/2} log n.

(vii) Let 1 ≤ D ≤ n^κ. Consider the triples x, y, i of new sites properly coplanar with v, such that some plane of height at most D contains two of the sites of {x,y,i} ∪ O ∪ {v}, not both in O ∪ {v}. The sum of m_x m_y m_i over these triples is at most C D³.

*Proof.* (i) Type S gives at most 27H³. Type C gives at most K/n + k. For type P use (8.1), Lemma 5(a) and A_L ≤ 6K.

(v) Group the sites by lines through u. A line of height d with at least two sites has mass at most 2K/(nd). With Lemma 4(d), the sum is at most Σ 27(2t)³(2K/(nt))² over dyadic t ≤ n, which is at most C/n.

(ii) Type S gives at most 27H³·6K. Type C gives at most the bound of (v) plus k lines of mass K/n. Type P, new-new, gives at most ½ Σ_{L∋u} A_L³ ≤ C log n. Type P, old-new, gives at most k max_o Σ_{L∋u,o} A_L² ≤ C log n. Type P, old-old: i lies on one of at most k² planes span(u,o,o′), each of mass at most 6K. Lemma 5 was used for the two sums.

(iii) There is no cause of type S. Type C comes only from new x and gives at most K/n. All planes containing u, i have height greater than n^κ. So d(u,i) > n^κ, because by Lemma 4(c) some plane of 𝓛 of height at most d(u,i) contains u and i. Type P: A_L ≤ 6K n^{−κ} on these planes. No pair {o,o′} of old sites occurs: o, o′, u are not collinear by proper coplanarity, so the plane would be u-special. Old-new pairs weigh at most k·6K n^{−κ}. New-new pairs weigh at most C(n^{−2κ} + n^{−κ} log n) by Lemma 5(a). The total is at most C n^{−κ} log n.

(iv) Consider first the i ∈ P that lie on a u-special plane other than P, or on a u-special line. They lie on at most C n^{3κ} lines of mass at most K/n. By (i) they contribute at most C n^{3κ−1} log n. This is at most C n^{−3κ} log n, as κ ≤ 1/20. Let i be another site of P. Then every u-special plane containing i equals P. So β_u^P(i) has no cause of type S, no old cause of type C and no pair {o,o′}. New causes of type C give at most K/n.

*If u ∉ P or h(P) > n^κ*: all planes containing u, i have height greater than n^κ. The estimate in (iii) applies, and we multiply by A_P ≤ 6K.

*If u ∈ P and h(P) ≤ n^κ*: the i with d(u,i) ≤ n^{4κ} lie on at most 27n^{12κ} lines. They contribute at most C n^{12κ−1} log n ≤ C n^{−3κ} log n, as κ ≤ 1/20. For the other i, every plane L ≠ P containing u, i has h(L) ≥ n^{4κ}/(2n^κ) by Lemma 4(c), so A_L ≤ C n^{−3κ}. By Lemma 5(b), Σ_{L≠P} A_L² ≤ C(n^{−6κ} + n^{−4κ} log n). So β_u^P(i) ≤ C n^{−3κ} log n. Multiply by A_P ≤ 6K.

(vi) Expand a(L_v) a(L_w).

*Old-old*: o ∈ L_v off line(v,i), and o′ ∈ L_w off line(w,i). Given i, the planes L_v = span(v,o,i) and L_w = span(w,o′,i) are determined and distinct. So x lies on a given line through i. The height of its direction is d(i,x) > n^κ. The mass of this line is at most (K/n²)(1 + n^{1−κ}). Sum over i, whose total mass is at most Kn. The result is at most C n^{−κ}.

*Old-new*: o ∈ L_v, with the weight A_{L_w}. If h(L_w) > n^κ, the sum is at most C n^{−κ} Σ_i m_i A_{span(v,o,i)} ≤ C n^{−κ} Σ_{L∋v,o} A_L² ≤ C n^{−κ} log n. If h(L_w) ≤ n^κ, choose L_w (at most 27n^{3κ} ways), then i ∈ L_w, then x on the line L_w ∩ span(v,o,i). The sum is at most C n^{3κ−1}. The same holds with v, w exchanged.

*New-new*: the weight is A_{L_v} A_{L_w}. If both planes have height at most n^κ, then i and x are on the line L_v ∩ L_w. The sum is at most C n^{6κ}(K/n)². If h(L_v) > n^κ, use

    A_{L_v} A_{L_w} ≤ ( n^{κ/2} A_{L_v}² + n^{−κ/2} A_{L_w}² )/2 .

We have Σ_{i,x} m_i m_x A_{L_v}² ≤ Σ_{L∋v} A_L⁴ over L of height greater than n^κ, and the same for w over all heights. By Lemma 5(d) the total is at most C n^{−κ/2}. The case h(L_w) > n^κ is the same.

(vii) *Case 1: a new site z of the triple and a site u ∈ O ∪ {v} lie on a plane Π of height at most D.* There are at most (k+1)·27D³ planes Π. The other two sites of the triple, with v and z, are properly coplanar in a plane L ∋ v, z, which may be short or long. By Lemma 5(a) their weight is at most ½ Σ_{L∋v,z} A_L² ≤ C(1 + (log n)/d(v,z)). Sum over z ∈ Π. The term 1 gives C A_Π ≤ C. The z with d(v,z) ≤ n^κ have mass at most 27n^{3κ}K/n, and they give at most C n^{3κ−1} log n. The other z give at most C n^{−κ} log n. So each Π contributes at most C.

*Case 2: two new sites z, z′ of the triple lie on a plane with normal ν, h(ν) ≤ D.* Then z − z′ is parallel to a primitive e with e·ν = 0, of height d_e < n. The plane L of the triple contains v and the direction e. Fix ν, e, L. Then z ∈ L has mass A_L, z′ lies on z + ℝe with mass at most 2K/(n d_e), and the third site is in L with mass A_L. By Lemma 5(a) for the line v + ℝe, the sum over L is at most C(1 + (log n)/d_e)/(n d_e). At most C t² vectors e orthogonal to ν have t < h(e) ≤ 2t, because two coordinates determine e. Sum over dyadic t ≤ n:

    C Σ_t (t²/(nt)) (1 + (log n)/t) ≤ C(1 + (log² n)/n) ≤ C .

There are at most 27D³ normals ν. ∎

## 9. Cancellation is rare

**Expansion convention.** Let k be fixed. Consider the k-th power of a sum of products of variables p̄_i, m_u W_u(t⁻), X_x. Call each product a *group*. Expand, and fix the groups one after the other. For each site keep the first factor attached to it, in this order. Bound every later factor at the same site by β (for p̄_i and m_u W_u(t⁻), since active weights are less than n^{2−ε}), or by 1 (for X_x). Apply Lemma 6 to the retained factors. Each retained factor is m times a factor of Lemma 6. So the expectation of a term is at most C_k times the product of m over the retained sites, times β for each repeated trial or weight variable. Let O be the set of sites of the previous groups; it has at most C_k elements. So it is enough to bound, uniformly in O, the *group sum*: the sum over one group, with weights wt(x) for witnesses, m_i for a new trial or weight index, and β for an old one.

Terms that violate (5.3) vanish. So for a witness x of (u,i), with u, i active at i⁻, we may assume d(x,u) > n^κ and d(x,i) > n^κ. This also holds for old witnesses.

**Lemma 8.** For every fixed A > 0, ℙ(G) = O_A(n^{−A}).

*Proof.* For (5.5), (5.6), (5.7) we bound the probability of the event "i is the first turn at which the test fails", for fixed i and fixed L or {v,w}. We use the values at i⁻, which are covered by type (i) of Lemma 6. There are at most n^{15} choices of (L or {v,w}, i).

**Test (5.5).** In this part we write i for the summation index of U_{vw} (called j in Section 5). Bound the indicator in U_{vw} by sums over causes for (v,i) and for (w,i), and let P = span(v,w,i) if i is off line(v,w). Then P is either unloaded, or loaded with h(P) > n^θ. If P is unloaded, then neither cause uses P as a plane of type S or P. If P is loaded with h(P) > n^θ, then P is long and N_P = 2, and we use as witnesses for both v and w the single pair {x,y} of selected sites on P. The group sums are as follows.

*Case 1: i old.* There are at most C_k indices i, each with weight β.

- If i ∈ line(v,w), no cause is needed. The contribution is at most C_k β.
- If P is loaded with h(P) > n^θ, then P is determined. The weight of the pair is at most A_P² + |O∩P| A_P + |O∩P|² ≤ C_k. The contribution is at most C_k β.
- If neither cause is via P and no new witness is common, the causes weigh at most C log² n by Lemma 7(i).
- Suppose that neither cause is via P and a new witness x is common. If both causes are of type P, their planes are distinct (see Case 5), and the weight is at most Σ_x m_x (a(L_v)² + a(L_w)²)/2. For v this is at most C Σ_{L∋v,i} A_L (A_L + |O_L|)² ≤ C_k log n, because at most k planes have O_L nonempty; the same holds for w. If x is of type C for one of them, the mass of x is at most K/n and the other cause then weighs at most C_k.

The total of Case 1 is at most C_k β log² n.

*Case 2: i new on line(v,w).* The contribution is at most K/n.

*Case 3: i new, same pair on P, h(P) > n^θ.* The pair {x,y} of selected sites of P need not be a cause in the sense of Section 8, since x may lie on line(v,i) or line(w,i). We only use that x, y ∈ P and that, by (5.3), none of v, w, i is collinear with x, y. The group sum is at most the sum, over the planes P ∋ v, w with h(P) > n^θ and over i ∈ P, of m_i (A_P² + |O_P| A_P + |O_P|²), where now O_P = O ∩ P.

- Both witnesses new: at most Σ A_P³ ≤ C n^{−θ} by Lemma 5(c).
- An old witness off line(v,w). This includes every old witness on line(v,i) or line(w,i), because these lines meet line(v,w) only at v and w. Then P is one of C_k planes, and A_P ≤ C n^{−θ}. The contribution is at most C_k n^{−θ}.
- Two old witnesses on line(v,w): impossible by (5.3), as they would be collinear with v.
- One old witness o on line(v,w) and one new witness. Then d(v,w) = d(v,o) > n^κ by (5.3). The sum of A_P² over the planes P ∋ v, w with h(P) > n^θ is at most C(n^{−2θ} + n^{−κ} log n).

The total of Case 3 is at most C_k n^{−θ}.

*Case 4: i new, neither cause via P, no new witness in common.* The weight factorises. The contribution is at most Ω = Σ_i m_i β_v^P(i) β_w^P(i), where P = P(i).

- If i is on no v-special plane or line, Lemma 7(iii) for v and (ii) for w give C n^{−κ} log² n. The same holds with v, w exchanged.
- If i is on a v-special or w-special line, the contribution is at most C_k (K/n) log² n.
- If i lies on a v-special plane and on a w-special plane that are different, i is on one of at most C n^{6κ} lines. The contribution is at most C n^{6κ}(K/n) log² n.
- Otherwise i lies on special planes of both kinds, and they all coincide. The common plane contains v, w, i, so it is P. If h(P) > n^κ, then P = span(v,o,o′) is one of C_k planes. Lemma 7(iv), first bound, with (i), gives C_k n^{−κ} log² n. If h(P) ≤ n^κ, there are at most 12n^{2κ} such planes P through v and w. Each gives at most C n^{−3κ} log n · C log n by Lemma 7(iv), second bound, and (i).

The total of Case 4 is at most C_k n^{−κ} log² n.

*Case 5: i new, neither cause via P, a new witness x in common.* The two causes cannot have the same two witnesses {x,y}: then both planes would be span(x,y,i), which would contain v and w and so equal P.

- Suppose x is of type C for one of them, say x ∈ line(v,i). Then x is not on line(w,i), as i is off line(v,w), so the other cause is of type P with plane span(w,i,x). This plane contains line(v,i), so it equals P, which is excluded. Hence this case does not occur.
- Suppose both causes are of type P. The planes L_v = span(v,i,x) and L_w = span(w,i,x) are distinct, since a common plane would contain v, w, i and so be P. Also d(i,x) > n^κ by (5.3). Lemma 7(vi) gives C_k n^{−κ/2} log n.

So every group sum is at most C_k n^{−θ} log² n, since θ = κ/32 and β ≤ K n^{−κ}. Hence 𝔼 U_{vw}^k ≤ C_k (n^{−θ} log² n)^k. Markov's inequality gives ℙ(U_{vw} > n^{−θ/2}) ≤ C_k n^{−kθ/4}.

**Test (5.6).** J_{L,j} is at most 3 times the sum, over u ∈ L and over the causes for (u,j) not via L, of m_u W_u(j⁻) times the indicators of the witnesses. If u is old, the group sum is at most C_k β log n. If u is new, it is at most 3 Σ_{u∈L} m_u β_j^L(u) ≤ C n^{−κ} log n by Lemma 7(iv), with j in the role of u and L in the role of P. Here we used the symmetry of causes. If j ∉ L nothing is excluded, and β_j^L = β_j on L. So 𝔼 J^k ≤ C_k (n^{−κ} log n)^k, and ℙ(J > n^{−κ/2}) ≤ C_k n^{−kκ/4}.

**Test (5.7).** A group consists of u ∈ L, j < u and a cause for (u,j), with the factors p̄_j, m_u W_u(j⁻) and the indicators of the witnesses. If u and j are both new, the sum is at most 3 Σ_{u∈L} m_u Σ_j m_j β_u(j) ≤ C log n by Lemma 7(ii). If one or both of u, j are old, it is at most C_k β log n. So 𝔼 B_L^k ≤ C_k (log n)^k, and ℙ(B_L > n^{κ/4}) ≤ C_k n^{−kκ/5}.

Take k large in terms of A, κ, θ. Then one of the tests (5.5) to (5.7) fails somewhere with probability O(n^{−A}).

**Test (5.4).** Fix L. After turn t let

    V(t) = S_L(t) + Σ m_u W_u(t)/F_L(t)   over the sites u ∈ L with u > t that are active after turn t.

From the turn at which N_L becomes 3 on, and from cancellation on, V is frozen at its previous value. We have V(0) = A_L. If (5.4) fails for L at turn i, then V(i−1) > A_L + δ, because the term u = i of V(i−1) is p̄_i/F_L(i).

At trial j let ξ_j be the change of V before retirements and discards, which can only decrease V. Put ξ_j = 0 if j saturates L. If j ∈ L, then S_L gains m_j W_j/F_L(j), which the sum loses. For every other u ∈ L, W_u/F_L is multiplied by the μ of Lemma 3(d). If a_L = 1 and j ∈ L, then μ = 1 on failure, and success saturates L. So ξ_j = 0. If a_L < 1, or if j ∉ L (then a_L is replaced by 0), μ = 1 unless b^L_{uj} > 0. By Lemma 3(b), (d),

    𝔼[ξ_j | 𝓕_{j−1}] ≤ 0,   ξ_j ≤ 2p_j J_{L,j},   |ξ_j| ≤ J_{L,j} on success,   𝔼[ξ_j² | 𝓕_{j−1}] ≤ 5 p_j J_{L,j}².

The bound 1/F_L ≤ 3 is the factor 3 in J. The last bound holds because the square is at most (2p_j J)² on failure and at most J² on success.

Put ρ₀ = n^{κ/8}. By (5.6), ρ₀ ξ_j ≤ 1 for n large. Since e^x ≤ 1 + x + x² for x ≤ 1,

    𝔼[exp(ρ₀ ξ_j) | 𝓕_{j−1}] ≤ exp(5ρ₀² p_j J_{L,j}²).

By (5.6) and (5.7), the sum of p_j J_{L,j}² over the trials made is at most n^{−κ/2} n^{κ/4} = n^{−κ/4}. So 5ρ₀² times this sum is at most 5. The process exp(ρ₀(V(t) − A_L) − 5ρ₀² Σ_{j≤t} p_j J_{L,j}²) is a positive supermartingale that starts at 1. By optional stopping,

    ℙ(V exceeds A_L + δ at some time) ≤ exp(5 − ρ₀δ) = exp(5 − n^{κ/16}).

Sum over at most n⁹ planes. ∎

## 10. Proof of Theorem 2

Legality was proved in Section 5. Fix v. Put

- I_v = sum of X_x X_y p̄_i over x < y < i < v properly coplanar with v, with v, i active at i⁻;
- I′_v = sum of X_x p̄_i over x, i < v with x ∈ line(v,i), x ≠ i, with v, i active at i⁻ and x < i.

**Retirement forces I_v to be large.** By Lemma 3(c), up to and including the turn of retirement,

    W_v ≤ ∏_{short L ∋ v} F_L · ∏_{i : c_{vi} = 1} 1/(1 − p_i),

where i runs over the trials made. There are at most 27H³ short planes through v, and F_L ≤ C. If c_{vi} = 1, then by (5.3) there is a selected x on line(v,i), or a selected pair {x,y} properly coplanar with v, i. Since −log(1−p) ≤ (1+2β)p for 0 ≤ p ≤ β,

    Z_v ≥ n^{2−ε}  ⟹  I_v + I′_v ≥ (2 − ε − o(1)) log n.                                              (10.1)

**Moments under the weighted law.** Z_v dℙ is a probability measure by Lemma 3(a). By Lemma 6 and Lemma 7(v), 𝔼[Z_v I′_v] ≤ C/n. Let k ≥ 1 be fixed and D = (log n)^{1/6}. We show, uniformly in v,

    𝔼[Z_v I_v^k] ≤ ((2 − 3ε) log n)^k + o((log n)^k).                                                 (10.2)

Expand as in Section 9, with the extra factor Z_v of type (iii). The groups are triples (x,y,i), and O is the set of sites of the earlier groups. Call a group *ordinary* if its sites are new and no plane of height at most D contains two sites of {x,y,i} ∪ O ∪ {v}, not both in O ∪ {v}. Otherwise it is *exceptional*. The group sums are as follows.

- Ordinary: at most R_v ≤ (2−3ε) log n, whatever O is, because each unordered triple occurs once.
- Exceptional, all sites new: at most C_k D³ by Lemma 7(vii).
- i old: the weight is β, and the pair (x,y) has weight at most C log n, by the argument of Lemma 7(i), which also holds for short planes. So at most C_k β log n.
- i new, one witness o old and one new: by (5.3), d(v,o) > n^κ. So the weight is at most C_k Σ_{L∋v,o} A_L² ≤ C_k(1 + n^{−κ} log n) ≤ C_k.
- i new, both witnesses old: i is on one of C_k planes span(v,o,o′). So at most C_k.

So exceptional groups have sum at most C_k D³ = C_k (log n)^{1/2}. If all groups are ordinary, then no plane of height at most D contains two sites of the whole tuple. Lemma 6 then gives the constant 1 + C_k(1/D + n^{−θ/2}) = 1 + o(1). These tuples contribute at most (1+o(1))((2−3ε) log n)^k. For tuples with at least one exceptional group the constant is C_k, and the total is at most C_k (log n)^{1/2} (log n)^{k−1}. This proves (10.2).

**Loss by retirement.** By (10.1), on {Z_v ≥ n^{2−ε}} either I′_v ≥ 1 or I_v ≥ (2−ε−o(1)) log n. Markov's inequality under Z_v dℙ gives

    limsup_{n→∞} sup_v 𝔼[Z_v 1{Z_v ≥ n^{2−ε}}] ≤ ((2−3ε)/(2−ε))^k    for every fixed k.

Let k → ∞. The limit is 0.

**Loss by discards.** If v is discarded, this is due to a selected o with d(v,o) ≤ n^κ. By Lemma 6,

    𝔼[Z_v 1{v discarded}] ≤ Σ_o 𝔼[Z_v X_o] ≤ C Σ_{o : d(v,o) ≤ n^κ} m_o ≤ C n^{3κ} · K/n → 0.

**Conclusion.** We have 𝔼 X_v = 𝔼 p_v, with p_v = 0 if v is not tried. If v is tried, p_v = m_v Z_v. If v is not tried, then Z_v = 0, or v was retired, or v was discarded, or G holds. Hence

    0 ≤ m_v − 𝔼 X_v ≤ m_v ( 𝔼[Z_v 1{Z_v ≥ n^{2−ε}}] + 𝔼[Z_v 1{v discarded}] + 2n^{2−ε} ℙ(G) ) = o(m_v)

uniformly in v, by Lemma 8 with A = 3. Sum over v, and use Σ m_v ≤ Kn. ∎

---

# Part B. The constant

## 11. Block densities and the asymptotic bound

**Setting.** Give the site v ∈ [n]³ the position p_v = (v + (½,½,½))/n ∈ (0,1)³. Fix an integer q ≥ 1 and cut [0,1)³ into the q³ half-open *cells* ∏ [c_i/q, (c_i+1)/q). A *table* gives each cell a density ≥ 0 and an integer *rank*. Both are fixed while n grows.

- ρ is the function on ℝ³ equal to the given density on each cell, and 0 outside [0,1)³. ρ_max is its maximum. The masses are m_v = ρ(p_v)/n².
- Each cell contains n³/q³ + O(n²) sites. So the total mass is Mn + O(1), where M = q^{−3} times the sum of the densities of the cells.
- *Block order*: any total order of the sites of positive mass in which the sites of cells of smaller rank come first. Inside a rank the order is arbitrary.
- For a cell Q let ρ^Q be ρ on the cells of rank at most rank(Q), and 0 elsewhere. A site of Q has only such cells before it.
- For p in the closure of Q and a unit vector ω let S_Q(p,ω) be the area integral of ρ^Q over the plane p + ω^⊥. Put

      T_Q(p) = (1/(6ζ(3))) ∫_{S²} S_Q(p,ω)³ dω.                                                     (11.1)

For Part B, let R⁺_v be the sum of m_i m_j m_l over the unordered triples {i,j,l} of sites before v such that v, i, j, l are coplanar and not all on one line. Then R_v ≤ R⁺_v, because R_v omits more triples.

**Charts.** Take ω proportional to (1,−a,−b) with |a|, |b| ≤ 1. The plane is x = p_x + a(y−p_y) + b(z−p_z). Let σ(p;a,b) be the integral of ρ^Q over it with respect to dy dz. Then S_Q = (1+a²+b²)^{1/2} σ and dω = (1+a²+b²)^{−3/2} da db. So S_Q³ dω = σ³ da db. The sphere is the union of six such pieces (choice of the axis and of the sign). Hence

      T_Q(p) = (1/(3ζ(3))) Σ_{3 axes} ∫_{[−1,1]²} σ_axis(p;a,b)³ da db.                              (11.2)

**Lemma 9 (counting).** Let Λ be a translate of a lattice of rank 2 in a plane, of covolume Δ and with shortest nonzero vector of length λ. Let Z be a convex set contained in a disc of radius r, with λ ≤ 2r. Then |#(Z ∩ Λ) − area(Z)/Δ| ≤ 9r/λ.

*Proof.* Let d be a shortest vector. Λ lies on lines parallel to d at distance η = Δ/λ ≥ (√3/2)λ. A line that meets Z in a chord of length l contains l/λ points up to an error at most 1. At most 2r/η + 1 lines meet Z. The chord length, as a function of the line, is concave on its support, hence unimodal. So |η Σ l_j − area(Z)| ≤ 2η max l ≤ 4rη. The total error is at most 2r/η + 1 + 4r/λ ≤ (2.31 + 2 + 4) r/λ. ∎

Let L be a plane containing a site, with primitive integer normal ν (defined up to sign). |ν| is its Euclidean norm. L ∩ ℤ³ is a translate of a lattice of covolume |ν| (standard). λ(ν) ≥ 1 is the length of the shortest nonzero vector of this lattice.

**Lemma 10 (mass of a plane).** Let L contain a site at position p. Let ρ′ be ρ or some ρ^Q. Let A′ be the mass of L for the masses ρ′(p_v)/n², and S′ the area integral of ρ′ over p + ν^⊥. With a constant C depending on q and ρ_max only:

(a) A′ ≤ S′/|ν| + C/n for every L;

(b) if L contains three non-collinear sites, then |ν| ≤ 3n², λ(ν) ≤ √3 n, |ν| ≤ √3 n λ(ν), and |A′ − S′/|ν|| ≤ C/(n λ(ν)).

*Proof.* Put D = √3 n and λ = λ(ν). In integer coordinates the section of each cell by L is convex and lies in a disc of radius D around the site. Suppose λ ≤ 2D. Apply Lemma 9 to each cell. The cell c contains n² S_c/|ν| + O(n/λ) sites of L, where S_c is the area of the section in the unit cube. Multiply by the density over n² and add over the cells. This gives |A′ − S′/|ν|| ≤ C/(nλ), hence (a) since λ ≥ 1. If λ > 2D, then L contains one site and A′ ≤ ρ_max/n². In (b), differences of sites of L give two independent vectors of length at most D in the lattice. So both successive minima are at most D. In particular λ ≤ D. The covolume is at most the product of the minima, so |ν| ≤ λD ≤ D² = 3n². ∎

**Lemma 11 (regularity).** Let s = (a,b) and s′ = (a′,b′) be nonzero points of [−1,1]². For every p in the closed unit cube, |σ(p;s) − σ(p;s′)| ≤ C |s − s′| / max(|s|,|s′|).

*Proof.* Let |s| be the larger norm. Passing from s to s′ moves the point of the plane over (y,z) by at most η = √2 |s − s′| in the x direction. So the density there changes only if |x_s(y,z) − j/q| ≤ η for some j = 0, …, q. Here x_s is affine with gradient s. Each condition defines a strip of width 2η/|s|, whose area in the unit square is at most 2√2 η/|s|. The density changes by at most ρ_max. ∎

**Lemma 12 (sum over primitive vectors).** Let g = σ(p;·)³ and I = ∫_{[−1,1]²} g. Uniformly in p and Q, for N ≥ 2,

      Σ_{h≤N} h^{−3} Σ_{|i|,|j|≤h, gcd(h,i,j)=1} g(i/h, j/h) = (I/ζ(3)) log N + O(1).

*Proof.* First drop the gcd condition. Attach to (i/h, j/h) the square of side 1/h centred there. By Lemma 11 and boundedness, g varies by at most C/|(i,j)| on this square if (i,j) ≠ (0,0). The squares that stick out of [−1,1]² and the square at 0 number O(h), and each costs O(1). So the inner sum is

      h² I + O(h) + O(Σ_{0<|(i,j)|≤2h} 1/|(i,j)|) = h² I + O(h).

Now insert Σ_{l | gcd(h,i,j)} μ(l), where μ is the Möbius function, and write (h,i,j) = l(h′,i′,j′). The left side of the lemma is

      Σ_{l≤N} μ(l) l^{−3} Σ_{h′≤N/l} (I/h′ + O(h′^{−2})) = Σ_{l≤N} μ(l) l^{−3} (I log N − I log l + O(1)).

Finally Σ_l μ(l) l^{−3} = 1/ζ(3), with tail O(N^{−2}), and Σ l^{−3}(1 + log l) converges. ∎

**Theorem 13.** Uniformly over the sites v of positive mass, with Q the cell of v and p = p_v,

      R_v ≤ R⁺_v ≤ T_Q(p) log n + O(1),

and A_L ≤ S(p,ν)/|ν| + O(1/n) for every plane L through a site at position p with primitive integer normal ν, in particular for every L ∈ 𝓛. Here S(p,ν) is the area integral of ρ over p + ν^⊥. The constants in O depend on q and ρ_max only.

*Proof.* The second statement is Lemma 10(a). For the first, each triple counted in R⁺_v spans with v exactly one plane L. Let 𝓛_v be the set of planes that contain v and two more sites not collinear with v. Let A′_L be the mass of L for ρ^Q. The unordered triples in L have total mass at most A′_L³/6. So

      R⁺_v ≤ (1/6) Σ_{L∈𝓛_v} A′_L³.                                                                 (11.3)

*Main term.* Let ν be the normal of L and h = h(ν) ≤ |ν| ≤ 3n² =: N. In the chart of the largest coordinate, S′/|ν| = σ/h. Choose the sign of ν so that this coordinate is positive. Then each plane is counted once. (Normals with two equal largest coordinates are counted twice, which only increases an upper bound.) By Lemma 12 for the three axes,

      (1/6) Σ_{L∈𝓛_v} (S′/|ν|)³ ≤ (1/6)(log N/ζ(3)) Σ_axes ∫σ³ + O(1) = (2 log n/(6ζ(3))) Σ_axes ∫σ³ + O(1) = T_Q(p) log n + O(1).

*Error term (skew lattices, normals up to height of order n²).* Put λ = λ(ν). By Lemma 10(b), |ν| ≤ √3 nλ gives 1/(nλ) ≤ √3/|ν|. So A′_L and S′/|ν| are both O(1/|ν|), and

      |A′_L³ − (S′/|ν|)³| ≤ C/(nλ|ν|²).

Put D = √3 n. Group the planes by a shortest vector d of their lattice. Then d is a primitive vector of ℤ³ with |d| = λ ≤ D, and ν is orthogonal to d. Moreover r₀ := (√3/2)|d|² ≤ |ν| ≤ D|d|, by Hermite's inequality in dimension 2 and Lemma 10(b). The integer vectors orthogonal to d form a lattice of covolume |d| whose shortest vector has length at least 1. By Lemma 9 it has at most πr²/|d| + 9r points in the disc of radius r, if 2r is at least the length of its shortest vector. For smaller r the disc contains only 0, which is not a normal. So there are at most C r²/|d| normals in the disc if r ≥ r₀, because r₀ ≥ (√3/2)|d|. Cut [r₀, D|d|] into dyadic pieces. Each piece contributes O(1/|d|) to the sum of |ν|^{−2}. So

      Σ_{ν with shortest vector d} |ν|^{−2} ≤ (C/|d|)(1 + log(D/|d|)).

Hence the total error is at most

      (C/n) Σ_{0<|d|≤D} |d|^{−2} (1 + log(D/|d|)).

The shell 2^{−i−1}D < |d| ≤ 2^{−i}D has O((2^{−i}D)³) vectors (only i with 2^{−i}D ≥ 1 occur). It contributes O(2^{−i}D(2+i)). So the sum is O(D), and the total error is O(D/n) = O(1). ∎

**Normalisation.** The factor 1/6 counts unordered triples. The normals ±ν give one plane, which is a factor 1/2 on the sphere. The density of primitive vectors is 1/ζ(3). And log(n²) = 2 log n. So (1/6)(1/2)(1/ζ(3))(2) = 1/(6ζ(3)), as in (11.1). The textbook facts used are Σ μ(l)l^{−3} = 1/ζ(3), the covolume |ν| of ν^⊥ ∩ ℤ³, and the reduction of binary lattices. The scheme of Lemma 12 is that of [P], Section 4, in dimension 2.

**Corollary 14.** Suppose that T_Q(p) ≤ τ for every cell Q of positive density and every p in the closure of Q. Let P be the supremum of S(p,ν)/|ν| over all p in the closed cube and all primitive integer vectors ν. Let s > 0 satisfy s³τ < 2 and sP < 3. Then the masses sρ(p_v)/n² with the block order satisfy the hypotheses of Theorem 2, with K = sρ_max and some fixed 0 < ε < 1/4. Their total is sMn + O(1). Consequently, if (2/τ)^{1/3} P < 3, then

      liminf f(n)/n ≥ M (2/τ)^{1/3}.

*Proof.* Scaling ρ by s multiplies T_Q by s³ and S by s. By Theorem 13, A_L ≤ sP + O(1/n) and R_v ≤ s³τ log n + O(1). Both hypotheses of Theorem 2 hold for ε small and n large; the conditions remain true when ε decreases. By Theorem 2 some outcome of the sweep has at least sMn − o(n) points and is legal. So liminf f(n)/n ≥ sM for every s < (2/τ)^{1/3}. Let s increase to (2/τ)^{1/3}. ∎

## 12. The certificate: what the programs prove

Two programs bound T_Q from above: `verify/certify.c` and `verify/ver.c`. The second was written independently of the first. Both use the enclosures (12.3) and (12.5) below. So they are two implementations of one mathematical method.

**Statement proved by a successful run.** Input: a table (q, densities, ranks) and a number τ. If the program prints PASS, then T_Q(p) ≤ τ for every cell Q of positive density and every p in the closure of Q.

`certify.c` requires a table invariant under permutations of the coordinates, and checks this. It treats only cells with c₁ ≤ c₂ ≤ c₃, which is enough by symmetry. `ver.c` can do the same, or treat all cells without using symmetry. `run.sh` uses the second option.

### 12.1 Enclosures on a box and a patch

Fix a cell Q and write d = ρ^Q. Consider the chart x = p_x + a(y−p_y) + b(z−p_z). Decompose the jumps of d across the planes x = j/q (j = 0, …, q, with d = 0 outside the cube) into rectangles R of constant jump c_R, at level x_R = j/q. Then

      σ(p;a,b) = Σ_R c_R · |{(y,z) ∈ R : x(y,z) ≥ x_R}|.                                             (12.1)

Consider a box of points c + π with |π_i| ≤ e_i, and a patch of slopes (a+α, b+β) with |α|, |β| ≤ δ₁. Here a, b are odd multiples of δ₁, so the slopes do not change sign. With Y = y − c_y and Z = z − c_z,

      x(y,z) = c_x + aY + bZ + t + αY + βZ,    t = π_x − (a+α)π_y − (b+β)π_z.                        (12.2)

Put t₀ = e_x + |a|e_y + |b|e_z and t_m = t₀ + δ₁(e_y + e_z). Then |t| ≤ t_m. Let F be the value of σ at π = 0, α = β = 0.

**Lemma 15.** On the whole box and patch the following hold.

**(i) First order.** Consider a rectangle with widths w_y, w_z, and let (Y,Z) be its corner where x is smallest. Write the points of the rectangle with coordinates U, V ∈ [0,1], starting from this corner. Then x lies between two affine functions of (U,V). Their values at the corner are c_x + aY + bZ ∓ es with es = t_m + δ₁(|Y| + |Z|), and their slopes are (|a| ∓ δ₁)w_y and (|b| ∓ δ₁)w_z. In (12.1) use the upper function for c_R > 0 and the lower function for c_R < 0. The result U₁ satisfies

      σ ≤ U₁ on the whole box and patch.                                                             (12.3)

So the patch contributes at most area·max(U₁,0)³ to the integral of σ³.

**(ii) Second order**, for patches that do not touch (0,0). Suppose that the derivatives of σ with respect to t, α, β lie in G_t ± R_t, G_a ± R_a, G_b ± R_b, for all values of (t,α,β) on the segments from 0 to the points reached in (12.2). Put

      φ = F + t_m R_t + δ₁(R_a + R_b),    g₀ = G_t(π_x − aπ_y − bπ_z),    g = |G_t| t₀.              (12.4)

Then, for each fixed π, the mean of σ³ over the patch is at most

      φ³ + 3φ²g₀ + 3φg² + g³ + (φ+g) δ₁² [ (|G_a| + |G_t|e_y)² + (|G_b| + |G_t|e_z)² ].              (12.5)

*Proof.* (i) The shift of the corner value is t + αY + βZ, of absolute value at most es. The slopes in U and V are |a+α|w_y and |b+β|w_z. The measure in (12.1) is increasing in x. This gives (12.3).

(ii) Consider σ as a function of (t,α,β) through (12.2). On the segment from 0 to (t,α,β) both slopes are nonzero, except possibly at the end. So each term of (12.1) is C¹ there, with

      ∂/∂t |{x ≥ x_R}| = Λ_R := ∬_R δ(x − x_R) dy dz,
      ∂/∂α |{x ≥ x_R}| = ∬_R Y δ(x − x_R) dy dz = Λ_R · Y_mid,    and the same for β with Z_mid.

Here δ(·) is the Dirac distribution, and Y_mid is the coordinate Y of the midpoint of the segment {x = x_R} ∩ R, because Y is affine on this segment. By the mean value formula, σ ≤ φ + l with l = G_t t + G_a α + G_b β. By (12.2),

      l = g₀ + α(G_a − G_t π_y) + β(G_b − G_t π_z).

As 0 ≤ σ ≤ φ + l, σ³ ≤ (φ+l)³. Average over the patch for fixed π. The linear and the cubic moments of (α,β) vanish, and the mean of α² is δ₁²/3. So the mean of σ³ is at most

      (φ+g₀)³ + (φ+g₀) δ₁² [ (G_a − G_t π_y)² + (G_b − G_t π_z)² ].

Since φ ≥ 0 and |g₀| ≤ g, this is at most (12.5). ∎

### 12.2 Enclosures of the derivatives

For one rectangle let A = |slope in y|·w_y and C = |slope in z|·w_z be the two slopes in the variables U, V, and let u be the level, that is, x_R minus the value of x at the lowest corner. Then

      Λ_R/(w_y w_z) = min(u, A, C, A+C−u)₊ /(AC),

and the segment {AU + CV = u} has U between max(0,(u−C)/A) and min(1,u/A). Let A ∈ [A₀,A₁], C ∈ [C₀,C₁], u ∈ [u₀,u₁] on the box and patch.

- *Upper bounds* of Λ_R/(w_y w_z): 1/max(A₀,C₀); u₁/(A₀C₀); and (1/A₀)·[1 − [u₀−A₁]₊/C₁]₊ with its mirror image. For the last one: if u ≥ A then (A+C−u)/(AC) = (1/A)(1 − (u−A)/C); if u < A the quantity is at most 1/A.
- *Lower bound*: the minimum of 1/max(A₁,C₁), [u₀]₊/(A₁C₁) and (A₀+C₀−u₁)/(A₀C₀); or 0 if the last numerator is ≤ 0. Justification of the third term: where A+C−u is the least of the four numbers, u ≥ A and u ≥ C. Then (A+C−u)/(AC) decreases in u. It increases in A as long as u ≥ C, and in C as long as u ≥ A. So moving to (u₁,A₀,C₀) decreases it. If A₀C₀ = 0 and A₀+C₀−u₁ > 0, the third term is omitted: say A₀ = 0; then u ≤ u₁ < C₀ ≤ C, so A+C−u > A is never the least of the four numbers.
- *Midpoint*: both ends of the segment are monotone in u, A, C on the ranges used. This gives the bounds in the code.

Multiply by c_R, w_y w_z and the bounds of Y_mid and Z_mid, and add over the rectangles. This gives the centres G and radii R of Lemma 15(ii).

### 12.3 Summation and subdivision

For each patch the programs use (i) or (ii). Patches are split adaptively. The rule for splitting is a heuristic that does not affect validity. The term 3φ²g₀ in (12.5) is linear in π. It is kept with its sign and summed over all patches and charts into one linear form Σ_i Λ_i π_i. This form is bounded at the end by Σ |Λ_i| e_i. So errors of first order cancel between directions. The sum over a partition of [−1,1]² and over the three charts is divided by 3·1.2020569 < 3ζ(3). By (11.2) the result bounds T_Q on the box.

A box with bound greater than τ is halved. The program prints PASS when the accepted boxes cover all treated cells, with bound at most τ on each.

### 12.4 Rounding

**`certify.c`** uses IEEE double precision without directed rounding, with explicit allowances. This is an a priori estimate for q = 8 and the tables of Section 13:

- The grid, the boxes and a, b, δ₁ are dyadic, hence exact.
- The levels u are sums of a few products of numbers of size at most 2, with error less than 10⁻¹⁴. The quantity es is enlarged by 10⁻⁹. This covers the error of the levels in U₁ and in all enclosures. The rounding errors in the sums for G and R are covered by the additional 10⁻⁹ added to U₁ and to φ − F in the code, and by the final enlargement.
- In F the error on u is multiplied by at most 1/max(A,C) ≤ 1/(δ₁w) ≤ 4096·8. So F is computed within 10⁻¹⁴·32768·Σ|c_R||R|. Here Σ|c_R||R| ≤ 2qM < 21 (variation along each column of cells). So the error on F is less than 7·10⁻⁹.
- By Hölder's inequality, for an accepted box the sum over patches of area·φ² is at most (3ζ(3)τ)^{2/3}·12^{1/3} < 9. So the bound on T changes by less than 3·9·7·10⁻⁹/3.6 < 10⁻⁷.
- The partial areas are computed with absolute error less than 10⁻¹⁵. The relative error can be large when u is close to A+C, but only the absolute error enters F and U₁.
- The final bound is multiplied by 1 + 10⁻⁶ and enlarged by 10⁻⁵.

**`ver.c`** does not rely on this estimate. It computes with the rounding mode set upward in every thread. Lower bounds are obtained by negation. Boxes, slopes and levels are dyadic with few bits, hence exact. It checks at each box that the rounding mode is still active. It must be compiled with `-frounding-math`, and without `-ffast-math` and `-DNDEBUG`.

### 12.5 Masses of planes

`planes.py` and `planes2.py` compute a bound for P of Corollary 14 in exact rational arithmetic. In the chart of the largest coordinate of ν, S/|ν| = σ/h with h = h(ν) and σ computed with ρ.

- For h ≥ 2, σ is at most the maximum over the axes of q^{−2} Σ_{(y,z) cells} max_x ρ. The programs print half of this.
- For h = 1 there are 13 normals up to sign. For axis normals, σ is a layer average. For the types (1,±1,0), σ is a function of the position of the plane that is affine between multiples of 1/q. For the types (1,±1,±1), σ is a quadratic polynomial between multiples of 1/q, because the section of a cell by x+y+z = const is given by the density of a sum of three uniform variables. It is maximised exactly.

`planes2.py` does not use these formulas for the sections. It computes the sections as exact polygon areas by clipping, interpolates on each interval, and checks the interpolation at a further point.

## 13. Two densities, and the proof of Theorem 1

### 13.1 Uniform density

**Theorem 16 (computer assisted).** Let q = 8, density 1 on every cell, and let the rank of the cell (i,j,l) be (2i−7)² + (2j−7)² + (2l−7)². So cells are visited from the centre outwards. Then T_Q(p) ≤ 1.6 for all cells Q and all p in the closure of Q. Moreover P = 1. Consequently liminf f(n)/n ≥ (2/1.6)^{1/3} = 1.0772… .

*Proof.* The first claim is the output of both programs for `tables/uniform8.txt` and τ = 1.6. We have σ ≤ 1 for every plane, with equality for layers, so P = 1. And (2/1.6)^{1/3}·1 < 3. Apply Corollary 14 with M = 1. ∎

### 13.2 The seven-integer density

Let q = 8 and cut each axis into three intervals F = [0,1/8), I = [1/8,7/8), G = [7/8,1). The density is invariant under permutations of the axes. It depends only on the numbers of coordinates in F, I, G. Its value times 20 is:

| type | FFI | FFG | FII | FIG | IIG | IGG | GGG | FFF, FGG, III |
|---|---|---|---|---|---|---|---|---|
| 20ρ | 83 | 210 | 54 | 38 | 27 | 48 | 69 | 0 |
| number of cells of side 1/8 | 18 | 3 | 108 | 36 | 108 | 18 | 1 | – |

The sum of 20ρ over the cells is 13173. So M = 13173/(20·512) = 13173/10240 = 1.28642… .

*Order.* Lexicographic in (largest, middle, smallest) cell index, increasing: rank = 64·max + 8·mid + min. So the cubes [0,t]³ are filled one after the other. Cells of density 0 carry the dummy rank 0 in the file; they play no role.

**Theorem 17 (computer assisted).** For this table (`tables/seven.txt`), T_Q(p) ≤ 2.1 for all Q of positive density and all p in the closure of Q. Moreover P = 477/160 = 2.98125, attained by the face layer F.

*Proof.* The first claim is the output of both programs for τ = 2.1. The second is the output of both exact programs for the plane masses. ∎

**Proof of Theorem 1.** By Theorem 17, (2/2.1)^{1/3}·P < 2.9332 < 3. Corollary 14 gives

      liminf f(n)/n ≥ M (2/2.1)^{1/3} = (13173/10240)(2/2.1)^{1/3} = 1.26567… .  ∎

### 13.3 Why the order is needed

This is not used in the proofs above.

**Proposition 18.** Let the density be constant, equal to s, on the cube, and let all ranks be equal. Then T is largest at the centre z₀ of the cube, and T(z₀) ≥ 2.3657 s³. So Corollary 14 gives no constant c ≥ 1 in this way.

*Proof.* Fix a direction ω. The area of the section of a convex body by the plane orthogonal to ω at position t is the square of a function that is concave on its support (Brunn–Minkowski). For the cube it is even about the centre. So it is largest for the plane through the centre. This holds for each ω, so T(p) ≤ T(z₀). At the centre take s = 1. If |a|+|b| ≤ 1, the plane meets all lines of the cube parallel to the x axis, and σ = 1. This region has area 2. Otherwise, by symmetry take a, b > 0. Two opposite triangles are cut off from the unit square, each of area (a+b−1)²/(8ab). So σ = 1 − (a+b−1)²/(4ab). The subtracted term increases in a and in b on this region, so it is at most 1/4. Thus ∫σ³ ≥ 2 + 2·(3/4)³ = 2.84375, and T(z₀) ≥ 2.84375/ζ(3) > 2.3657. The condition s³T(z₀) < 2 then forces s < 1. ∎

Numerically T(z₀) is about 3.009 s³, which would give 0.873.

## 14. Commands and runs

From the folder `verify/`:

    ./run.sh            # quick check: Theorem 16 (seconds)
    ./run.sh full       # quick check, then Theorem 17 (about 20 minutes)

The single steps, with the compilation flags, are in `run.sh`:

    planes.py  tables/seven.txt 2.1        exact plane masses
    planes2.py tables/seven.txt 2.1        exact plane masses and the constant, second program
    certify    tables/seven.txt 2.1 100 45 THREADS
    ver        tables/seven.txt 2.1 0      directed rounding, all cells, no symmetry

`certify` and `ver` exit with status 0 if and only if the bound is certified. `ver` needs a large stack (`ulimit -s` and `OMP_STACKSIZE`, set by `run.sh`).

Results of the run made for this document (2026-12-18, 6 threads):

| table | τ | program | verdict | largest accepted bound | patch evaluations | time |
|---|---|---|---|---|---|---|
| uniform8 | 1.6 | certify | PASS | 1.599921 | 5,356,300 | 1 s |
| uniform8 | 1.6 | ver | PASS | 1.599981847 | 44,988,548 | 2 s |
| seven | 2.1 | certify | PASS | 2.099999 | 2,040,362,348 | 275 s |
| seven | 2.1 | ver | PASS | 2.099996475 | 11,264,909,012 | 1053 s |

Both exact programs gave P = 1 and P = 477/160. All checks passed. The whole run took 23 minutes on a machine that was also busy with other work, with a peak memory of 113 MB. An earlier run of `ver.c` on the same table also gave PASS, with other numbers of boxes and patches. These numbers depend on heuristic subdivision parameters, which can be set by environment variables. We did not find out which settings the earlier run used. They do not affect the validity of an accepted bound.

The full output is in `verify/logs/full.log`.

**Sanity checks made during the work.** They are not used in the proof, and their programs are not in this folder.

- The enclosures of Section 12 were compared with an independent one-dimensional integration on 9884 random cases, without violation.
- T_Q was evaluated by plain Riemann sums with separate code at 250 random points for the seven-integer table; the largest value was 1.850. At the point (7/8,7/8,7/8) of the cell GGG the value was 2.060.
- The right side of (11.3) was estimated for n up to 640. For uniform density at the centre, without order, the slope in log n was 2.96 to 3.03; Theorem 13 gives 3.009. For the seven-integer table at one point it was 0.96 to 0.99; Theorem 13 gives 1.019. The O(1) term is still visible at these sizes.
- Lemma 3, the legality of every outcome and 𝔼 Z_v = 1 were checked in exact arithmetic on complete outcome trees for small lists of sites, without the tests (5.4) to (5.7). Lemma 4 was checked on all planes for n ≤ 5 and on all directions of height at most 14.

## 15. What is not proved

- **The term o(1) is not explicit.** The proof gives no n₀. Following the constants would give an enormous value, because savings such as n^{−θ/2} with θ ≤ 1/640 must beat powers of log n and large constants. The theorem says nothing about any practical n.
- **No construction for a given n.** The sweep is random, and the proof gives only the existence of a good outcome.
- **The constant is not optimal.** Uncertified numerical estimates suggest that the same method gives about 1.35 with finer tables. This is not proved.
- **No upper bound.** Nothing better than 3n is claimed.
- **The computer-assisted part is not a formal proof.** It relies on the C compiler, on IEEE arithmetic with rounding modes, and on two programs written by AI agents that share one mathematical method.
- **No human mathematician has reviewed the text, and it is not formalised.**

## 16. Where a reviewer should look first

1. Lemma 6, the estimate (7.3) for one turn. In particular, the claim that each pair not compensated by the potential is counted in U_π or lies on a loaded plane of height at most H_r. The constants H_r and Γ depend on r, but the sweep does not.
2. Lemma 8, test (5.5): completeness of the list of cases when the two causes share witnesses and old sites are present, and the role of (5.3).
3. The three places where the proximity rule is used: Lemma 7(vi), old-old; Case 3 for test (5.5); the case "one witness old" of (10.2).
4. Theorem 13, the error term for skew lattices.
5. Lemma 15(ii) and Section 12.2, and their implementation in the two programs.

## References

- [P] T. Prellberg, *A discrete wavefront construction for the no-three-in-line problem*, arXiv:2612.12629, December 2026.
- [GGGKKP] Ghosal, Goenka, Grebennikov, Keevash, Kwan, Pham, arXiv:2607.05255, 2026.
- [CDJ] CptDaviJones, GitHub repository `CptDaviJones/no-three-in-line-universal-sweep`, 2026.
- [AG] agolkjaoi, *A computer-assisted lower bound for the no-three-in-line problem*, GitHub repository `agolkjaoi/no-three-in-line-lean`, 2026, with the supplement *A warped square-root wavefront*. Credited by [P].
- [RS1], [RS2] radon_spectrist, rStation papers 133 and 135 on the no-three-in-line problem, December 2026. Credited by [P].
- [PW] A. Pór and D. R. Wood, *No-three-in-line-in-3D*, Algorithmica, 2007.
- [CELR] R. F. Cohen, P. Eades, T. Lin and F. Ruskey, *Three-dimensional graph drawing*. Cited through [PW].

The file `README.md` says which of these sources were read.
