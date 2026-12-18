# Two upper bounds for Mrs Perkins's quilt

All squares and rectangles have positive integer sides, parallel to the axes. **h(p, q)** is the least
number of squares that tile a p×q rectangle. **f(N)** is the least number of squares that tile the N×N
square when the sides of the squares have greatest common divisor 1 (OEIS A005670).

**Theorem 1.** For all N ≥ 2, f(N) ≤ (13/2)·log₃ N + 11. In particular f(N) < 4.102·log₂ N + 11.

**Theorem 2.** For all N ≥ 2, f(N) ≤ 3.5024·log₂ N + 9.3. Moreover, for all n ≥ 1 and
1 ≤ i ≤ 4, h(n, n+i) ≤ 1.7512·log₂ n + 8.72273.

Theorem 1 is proved by hand in sections 1 to 4. Theorem 2 uses the same scheme with a finite certificate
(section 5), checked by programs and, independently, by the Lean kernel. Theorem 2 is the stronger bound
for every N ≥ 2; Theorem 1 is not a step of its proof.

**Idea.** The scheme is not new. Following Trustrum, the square is cut into two squares and two copies of a rectangle a×(a+i) with
i ∈ {1, 2, 4}. Such a rectangle is tiled by a few squares and one *hole*, again a near-square rectangle, and
we recurse in the hole, as Szabados (2014) does for n×(n+3) rectangles; according to him, Trustrum's proof already
examines dissections of n×(n+d) rectangles with d ∈ {1, 2, 4}. The hole has a larger gap (difference of its sides) than the rectangle we started
from, but for suitable residues of N its two sides have a common factor. Dividing by it brings the gap back
and shrinks the problem at no cost.

Two facts are used throughout. Scaling: h(dp, dq) ≤ h(p, q). Filling: if a rectangle is tiled by k squares and
one p×q hole, it can be tiled by k + h(p, q) squares.

## 1. Theorem 1 from four inequalities

Put **L(x) = (13/4)·log₃ x**. Then L(9x) = L(x) + 13/2, and **L(2x) ≥ L(x) + 2, because
3⁸ = 6561 < 8192 = 2¹³**.

**Proposition.** For every N ≥ 1:

- **(H1)** h(N, N+1) ≤ L(N) + 13/2
- **(H2)** h(N, N+2) ≤ L(N) + 11/2
- **(H4)** h(N, N+4) ≤ L(N) + 5
- **(H4′)** h(N, N+4) ≤ L(N) + 7/2 if N is even, or if N ≡ 2, 3, 6, 8 (mod 9)

*Proof of Theorem 1 from the Proposition.* f(2) = 4. Let N ≥ 3. Let i = 1 if N is odd, i = 2 if 4 | N, and i = 4 if
N ≡ 2 (mod 4). Put a = (N − i)/2 ≥ 1. Then gcd(a, a+i) = 1: it divides i, and a is odd when i is even. Cut the
square into two squares of sides a and a+i, which make the gcd 1, and two a×(a+i) rectangles. Since N > 2a,
L(a) ≤ L(N) − 2, so f(N) ≤ 2 + 2(L(N) − 2 + 13/2) = 2L(N) + 11. ∎

## 2. The twelve tiles

Each row tiles the rectangle of width W and height W + j, for all real n, j > 0, by squares and one hole.
[x, y; s] is the square of side s with lower left corner (x, y).

| Tile | W | Squares | Hole: corner, width×height |
|---|---|---|---|
| A1 | 2n+j | [n+j, n+2j; n]; [0, 0; n+j]; [0, n+j; n+j] | (n+j, 0), n×(n+2j) |
| A2 | 2n+2j | [n, n+j; n+2j]; [0, 0; n+j]; [n+j, 0; n+j] | (0, n+j), n×(n+2j) |
| B | 2n+3j/2 | [0, 0; n+3j/2]; [n+j, n+3j/2; j/2]; [n+j, n+2j; n+j/2]; [0, n+3j/2; n+j] | (n+3j/2, 0), n×(n+2j) |
| C2 | 3n+2j | [2n+2j, n+3j; n]; [2n+2j, 2n+3j; n]; [0, 0; 2n+2j]; [n+j, 2n+2j; n+j]; [0, 2n+2j; n+j] | (2n+2j, 0), n×(n+3j) |
| C3 | 3n+3j | [0, 2n+3j; n+j]; [n+j, 2n+3j; n+j]; [2n+2j, 2n+3j; n+j]; [0, 0; 2n+3j]; [2n+3j, 0; n] | (2n+3j, n), n×(n+3j) |
| C5 | 3n+5j | [2n+3j, 0; n+2j]; [2n+3j, n+2j; n+2j]; [2n+3j, 2n+4j; n+2j]; [0, 0; 2n+3j]; [0, 2n+3j; n+3j] | (n+3j, 2n+3j), n×(n+3j) |
| C6 | 3n+6j | [n, 2n+4j; n+3j]; [2n+3j, 2n+4j; n+3j]; [0, 0; 2n+4j]; [2n+4j, n+2j; n+2j]; [2n+4j, 0; n+2j] | (0, 2n+4j), n×(n+3j) |
| D5 | 3n+5j/2 | [2n+5j/2, n+3j; n]; [0, 0; 2n+5j/2]; [2n+2j, 2n+5j/2; j/2]; [2n+2j, 2n+3j; n+j/2]; [n+j, 2n+5j/2; n+j]; [0, 2n+5j/2; n+j] | (2n+5j/2, 0), n×(n+3j) |
| D8 | 3n+4j | [0, 2n+3j; n+2j]; [n+2j, 2n+3j; n+2j]; [0, 0; 2n+3j]; [2n+3j, 2n+2j; j]; [2n+3j, n+j; n+j]; [2n+3j, 0; n+j] | (2n+4j, 2n+2j), n×(n+3j) |
| D11 | 3n+11j/2 | [2n+7j/2, 0; n+2j]; [2n+7j/2, n+2j; n+2j]; [0, 0; 2n+7j/2]; [2n+3j, 2n+7j/2; j/2]; [2n+3j, 2n+4j; n+5j/2]; [0, 2n+7j/2; n+3j] | (n+3j, 2n+7j/2), n×(n+3j) |
| E9 | 3n+9j/4 | [2n+9j/4, n+3j; n]; [0, 0; 2n+9j/4]; [2n+2j, 2n+9j/4; j/4]; [2n+2j, 2n+5j/2; j/4]; [2n+2j, 2n+11j/4; j/4]; [2n+2j, 2n+3j; n+j/4]; [n+j, 2n+9j/4; n+j]; [0, 2n+9j/4; n+j] | (2n+9j/4, 0), n×(n+3j) |
| E23 | 3n+23j/4 | [0, 2n+19j/4; n+2j]; [0, n+11j/4; n+2j]; [n+2j, n+3j; 2n+15j/4]; [n+2j, n+11j/4; j/4]; [n+9j/4, n+11j/4; j/4]; [n+5j/2, n+11j/4; j/4]; [0, 0; n+11j/4]; [2n+11j/4, 0; n+3j] | (n+11j/4, 0), n×(n+3j) |

*Checking a row.* For any two pieces, one of the four differences x′ − (x + width), x − (x′ + width′),
y′ − (y + height), y − (y′ + height′) has the form un + vj with u, v ≥ 0, so the interiors are disjoint. In the same
way every piece lies in the rectangle. The areas add up to W(W + j), so the pieces tile the rectangle. For A1:
2(n+j)² + n² + n(n+2j) = (2n+j)(2n+2j).

*Attribution.* For j = 3, the tiles A1 and A2 are, up to symmetry, two of the four dissections of Szabados (2014), Figure 1,
reproduced in Cavenagh, Donovan and Demirkale, arXiv:1607.04429, Figure 4.

## 3. The induction

The four inequalities are proved together by strong induction on N. If N ≥ 2m, 9m or 18m, then L(N) exceeds L(m)
by at least 2, 13/2 or 17/2. In the table j is the gap of the inequality to be proved, and congruences are
modulo 9.

| Goal | Case | Tile and n | Recurse on | Bound minus L(N) |
|---|---|---|---|---|
| H1 | N odd | A1, n = (N−1)/2 | n×(n+2), H2 | 3 + 11/2 − 2 = **13/2** |
| H1 | N even | A2, n = (N−2)/2 | n×(n+2), H2 | 3 + 11/2 − 2 = **13/2** |
| H2 | N even | divide by 2 | N/2, gap 1, H1 | 13/2 − 2 = 9/2 |
| H2 | N odd, ≡ 4, 6, 1, 3 | C2, C3, C5, C6; N − 3n = 4, 6, 10, 12 | n/3, gap 2, H2 | 5 + 11/2 − 13/2 = 4 |
| H2 | N odd, ≡ 5, 8, 2 | D5, D8, D11; N − 3n = 5, 8, 11 | n/3, gap 2, H2 | 6 + 11/2 − 13/2 = 5 |
| H2 | N odd, ≡ 0, 7 | B, n = (N−3)/2 ≡ 3, 2 | n×(n+4), H4′ | 4 + 7/2 − 2 = **11/2** |
| H4, H4′ | N even | divide by 2 | N/2, gap 2, H2 | 11/2 − 2 = **7/2** |
| H4, H4′ | N odd, ≡ 8, 3, 2, 6 | C2, C3, C5, C6; N − 3n = 8, 12, 20, 24 | n/3, gap 4, H4 | 5 + 5 − 13/2 = **7/2** |
| H4 | N odd, ≡ 1, 7, 4 | D5, D8, D11; N − 3n = 10, 16, 22 | n/3, gap 4, H4 | 6 + 5 − 13/2 = 9/2 |
| H4 | N odd, ≡ 0, 5 | E9, E23; N − 3n = 9, 23 | n/6, gap 2, H2 | 8 + 11/2 − 17/2 = **5** |

- **All cases are covered.** For H2 and H4 with N odd, the residues listed are all nine residues modulo 9.
- **Divisibility.** For the C and D tiles, N − 3n ≡ N (mod 9), so 3 | n, and the hole n×(n+3j) is three times a
  rectangle with gap j. For the E tiles, j = 4, and N and N − 3n are both odd, so they are congruent modulo 18 and
  6 | n; the hole n×(n+12) is six times a rectangle with gap 2.
- **Integers.** j/2 occurs only for j ∈ {2, 4} and j/4 only for j = 4, so all coordinates are integers.
- **Size.** N = 2·(N/2) for the divisions; N ≥ 2n for A1, A2, B; N ≥ 3n = 9·(n/3) for C, D; N ≥ 3n = 18·(n/6) for
  E. Since n ≥ 1 (section 4 treats the other cases), the recursion is always on a smaller positive number.

## 4. Base cases

The tiles need n ≥ 1. For H1 this fails only for N ≤ 2. For B, N ≥ 7 and n ≥ 2. For the C, D and E tiles, n ≤ 0
means N ≤ c, where c = N − 3n ≤ 24 is the constant of the row, N is odd and N ≡ c (mod 9). This leaves fifteen
cases, where the greedy (Euclidean) tiling is enough. Its number of squares is in parentheses:

- H1: N = 1 (2), 2 (3);
- H2: N = 1 (3), 3 (4), 5 (5), 11 (8);
- H4, H4′: N = 1 (5), 3 (5), 5 (6), 7 (6), 9 (7), 11 (7), 13 (8), 15 (8), 23 (10).

Since L(1) = 0, L(3) = 13/4 and L(9) = 13/2, the bounds hold. H4 is an equality for N = 1. ∎

## 5. Theorem 2

### 5.1 Certificates

Fix an integer Q ≥ 1 and a finite set I of positive integers (the gaps). A *state* s = (j, r), with j ∈ I and r ∈
ℤ/Q, stands for the rectangles N×(N+j) with N ≡ r (mod Q). To each state we attach a real number Φ(s) and a *move*
of one of two kinds:

- **division** by e > 1, where e divides j, r and Q, and j/e ∈ I. Put k = 0 and λ = e;
- **a tile**: a tiling of N×(N+j) by k squares and a hole n×(n+i), valid for all large n, with i fixed, all
  coordinates affine in n, and N = an + b, a > 1, b ≥ 0, together with e ≥ 1, such that for every N ≡ r (mod Q) all
  coordinates are integers, e divides n and i, and i/e ∈ I. Put λ = ae.

The *successors* of s are the states of the rectangles that remain after division by e, as N runs over the
residue class.

**Lemma.** Let c > 0 satisfy k + Φ(s′) − Φ(s) ≤ c·log₂ λ for every state s and every successor s′ of s. Let N₀ be
such that for N ≥ N₀ every tile used is a valid tiling with n ≥ 1. Let C be such that

    (*)   h(N, N+j) ≤ c·log₂ N + Φ(j, N mod Q) + C

for all 1 ≤ N < N₀ and j ∈ I. Then (*) holds for all N ≥ 1 and j ∈ I.

*Proof.* Strong induction. Let N ≥ N₀, let s be its state, and let m×(m+j′) be the rectangle left by the move, with
state s′. Then m ≥ 1 and N ≥ λm with λ > 1, so m < N and h(N, N+j) ≤ k + c·log₂ m + Φ(s′) + C ≤ k + Φ(s′) − c·log₂ λ
+ c·log₂ N + C ≤ c·log₂ N + Φ(s) + C. ∎

**Window lemma.** Let c and Φ be as in the Lemma, let M ≥ 1, and let Λ and B be upper bounds for λ and b over all moves
(b = 0 for a division). Let N₁ ≥ max(N₀, ΛM + B). If (*) holds for M ≤ N < N₁ and j ∈ I, then it holds for all N ≥ M
and j ∈ I.

*Proof.* For N ≥ N₁, the rectangle left by the move has m = (N − b)/λ ≥ M, and m < N. The computation above applies. ∎

### 5.2 The certificate

`data/certificate.json` has Q = 576, I = {1, 2, 3, 4}, 2304 states and 200 tiles with at most 12 squares (counted as
families in n and j, as in section 2; they give 306 pairs of a tile and a gap). It satisfies the Lemma with c = 1.7512
and N₀ = 444. Moreover λ ≤ 288, b ≤ 432, and the maximum of Φ is 5.13192.

**The bound for h.** For N < 444, (*) holds with C = 3.59081. Since 5.13192 + 3.59081 = 8.72273, the Lemma gives the bound.

**The bound for f.** The constant C is governed by small values of N. Take M = 40000 and N₁ = 576M + 500 = 23 040 500.
For M ≤ N < N₁, a computation gives (*) with C = 0.26481, hence for all N ≥ M by the window lemma. Let N ≥ 2M + 4 and
cut the square as in section 1. Then M ≤ a < N/2, and

    f(N) ≤ 2 + 2·(1.7512·(log₂ N − 1) + 5.13192 + 0.26481) < 3.5024·log₂ N + 9.3.

For 3 ≤ N < 1152M, the upper bounds for h(a, a+i) found by the same computation give f(N) ≤ 3.5024·log₂ N + 6.71. The two
ranges overlap. For N = 2, f(2) = 4 is below the bound. ∎

**A better constant for h.** The same computation gives h(n, n+i) ≤ 1.7512·log₂ n + 5.3968 for all n ≥ 1 and 1 ≤ i ≤ 4:
for n ≥ M because 5.13192 + 0.26481 = 5.39673, and for n < M because the computed upper bounds for h(n, n+i) are at most
1.7512·log₂ n + 5. This version is not formalised.

### 5.3 What is checked by computer

`verify_certificate.py` checks, in exact rational arithmetic:

- for each tile and gap used: the pieces are squares except the hole, which is n×(n+i); the areas add up, as
  polynomials in n; inclusion and pairwise separation for all n from an explicit threshold;
- for each state: integrality on the whole residue class, divisibility by e, the exact set of successors, and the
  inequality of the Lemma, with a rigorous rational lower bound for log₂ λ;
- N₀, and (*) with C = 3.59081 for the 1,772 pairs (N, j) with N < N₀, with upper bounds for h obtained from Euclid's algorithm,
  division and tiles of the certificate only (Euclid's algorithm alone is not enough).

`small_cases.c` does the computation used for f. `list_moves.py` lists the admissible moves (tiles of the certificate and
divisions) for each state; a dynamic programme then bounds h(N, N+j) for all N < N₁ from Euclid's algorithm (for
N < 5000) and these moves. The squares are counted in integers; only the comparison with c·log₂ N uses floating point,
with a margin of about 0.009 on the constant 9.3.

The Lean proof (`lean/`) does not rely on these programs, and does not use the window lemma. It proves (*) by induction,
with C = 0.26928, for all pairs (N, j) outside an explicit list of 272 exceptions. The kernel checks that every move
avoids the exceptions, apart from finitely many N, and checks 13,629 explicit tilings (N ≤ 7 235 280) for these N and
for the exceptions. The tiles are instantiated state by state, and log₂ λ is bounded below to 1/4096.

The tiles were found by enumerating dissections into at most thirteen rectangles, and the moves by value iteration.
Neither search is part of the proof.

## 6. Remark: the gap of the hole

This is not used in the proof. Consider a tile whose other pieces are all squares, with i and j fixed, coordinates
affine in n and N = an + b, valid for all large n. Then the gap of the hole is exactly a times the gap of the
rectangle: i = aj.

Indeed, the contacts between pieces are the same for all large n. Take two such values n ≠ n′ and write wᵣ, hᵣ, W, H and
w′ᵣ, h′ᵣ, W′, H′ for the dimensions. The pieces met by a vertical line in the first dissection have, in the second
one, heights h′ᵣ that add up to H′. Integrating over the position of the line gives Σ wᵣh′ᵣ = WH′, and likewise
Σ w′ᵣhᵣ = W′H. Subtract: each square contributes 0, the hole contributes n(n′+i) − n′(n+i) = i(n − n′), and the right
side is NN′ + Nj − N′N − N′j = (N − N′)j = aj(n − n′). Hence i = aj. ∎

The identity is a form of Tellegen's theorem under the electrical correspondence of Brooks, Smith, Stone and Tutte.
So in this scheme the gap stays bounded only by dividing out common factors.
