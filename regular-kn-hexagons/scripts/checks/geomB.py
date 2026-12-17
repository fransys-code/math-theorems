"""Geometric check (mpmath, 60 digits) of the hand proof of Theorem B of NOTE.md (family B, n >= 48).
For each n: (1) Lemma 2(a): the chords meeting int(T7) are exactly the announced c_ij;
(2) formulas for rho, rho'; (3) near(L5)/far(L1)/side classification of all chords c_ij, compared with the geometry;
(4) H = Q ∩ N(a) ∩ N(b) has corners V0..V5 in order, and no chord meets int(H) (direct test on the
6 corners, all chords). Negative control: n = 47, 44, 30 must fail on the shape chain.

Usage: python3 geomB.py [n ...]     (default: n = 48..120, 168, 210, 240, 360, 420)"""
import sys, mpmath as mp
mp.mp.dps = 60
def P(n, k): return (mp.cos(2*mp.pi*k/n), mp.sin(2*mp.pi*k/n))
def f(n, a, b, X):  # affine form of chord [a,b], positive at P_0 when P_0 is off the line
    (x1, y1), (x2, y2) = P(n, a), P(n, b)
    v = (x2-x1)*(X[1]-y1) - (y2-y1)*(X[0]-x1)
    v0 = (x2-x1)*(0-y1) - (y2-y1)*(1-x1)
    return v if v0 >= 0 else -v
def inter(n, c1, c2):
    (a, b), (cc, d) = c1, c2
    p1, p2, p3, p4 = P(n, a), P(n, b), P(n, cc), P(n, d)
    den = (p1[0]-p2[0])*(p3[1]-p4[1]) - (p1[1]-p2[1])*(p3[0]-p4[0])
    t = ((p1[0]-p3[0])*(p3[1]-p4[1]) - (p1[1]-p3[1])*(p3[0]-p4[0]))/den
    return (p1[0]+t*(p2[0]-p1[0]), p1[1]+t*(p2[1]-p1[1]))
def tri_meets_int(n, a, b, tri):  # chord [a,b] meets int(triangle) iff it strictly separates two of its vertices
    sg = [f(n, a, b, P(n, v)) for v in tri]
    eps = mp.mpf(10)**-40
    return any(u > eps for u in sg) and any(u < -eps for u in sg)
def rho(n, k, i, j):
    s = lambda u: mp.sin(u*mp.pi/n)
    d = s(k+i)*s(k-j)
    return mp.inf if abs(d) < mp.mpf(10)**-40 else s(i)*s(j)/d
def run(n, verbose=False):
    K = 7; err = []
    chords = [(a, b) for a in range(n) for b in range(a+1, n)]
    cij = {((-i) % n, j % n) for j in range(1, K+1) for i in range(1, n-K)} - {((K+1) % n, K)}
    cij = {tuple(sorted(t)) for t in cij}
    meets = {c for c in chords if tri_meets_int(n, *c, (0, K, K+1))}
    if meets != cij: err.append(("lemma2a", sorted(meets ^ cij)[:5]))
    # ratio formulas (side [0,7]) for a few chords
    for (i, j) in [(1, 2), (3, 2), (6, 1), (7, 1), (1, 3), (2, 2), (2, 5)]:
        X = inter(n, ((-i) % n, j), (0, K))
        r = mp.sqrt((X[0]-1)**2+X[1]**2)/mp.sqrt((X[0]-P(n,K)[0])**2+(X[1]-P(n,K)[1])**2)
        if abs(r - rho(n, K, i, j)) > mp.mpf(10)**-30: err.append(("rho", i, j))
    L5, L1, A, B = (6, 1), (7, 1), (1, 3), (2, 2)
    chain = [rho(n, 8, *L5), rho(n, 8, *A), rho(n, 8, *B), rho(n, 8, *L1)]
    if not (chain[0] < chain[1] < chain[2] < chain[3]): err.append(("chain", [mp.nstr(c, 8) for c in chain]))
    # corners of H
    ch = lambda ij: ((-ij[0]) % n, ij[1])
    V = [inter(n, ch(L5), (0, 7)), inter(n, (0, 7), ch(L1)), inter(n, ch(L1), ch(B)),
         inter(n, ch(B), ch(A)), inter(n, ch(A), (0, 8)), inter(n, (0, 8), ch(L5))]
    edges = [(0, 7), ch(L1), ch(B), ch(A), (0, 8), ch(L5)]  # edge i = V_i V_{i+1}
    for e_idx, e in enumerate(edges):
        a, b = sorted(e)
        vals = [f(n, a, b, V[q]) for q in range(6) if q not in (e_idx, (e_idx+1) % 6)]
        if not (all(v > 0 for v in vals) or all(v < 0 for v in vals)): err.append(("convex", e_idx))
    # classification and direct test of all chords
    edgeset = {tuple(sorted(e)) for e in edges}
    for (a, b) in chords:
        vals = [f(n, a, b, v) for v in V]
        tol = mp.mpf(10)**-40
        crosses = any(v > tol for v in vals) and any(v < -tol for v in vals)
        if (a, b) in edgeset:
            if crosses: err.append(("side crosses", a, b))
            continue
        if crosses: err.append(("crosses", a, b))
        if (a, b) in cij:
            i = (-a) % n if a != 0 else None
            # recover (i,j)
            for (p, q) in ((a, b), (b, a)):
                if 1 <= q <= K and 1 <= (-p) % n <= n-K-1: i, j = (-p) % n, q
            near = rho(n, 7, i, j) <= rho(n, 7, *L5) and rho(n, 8, i, j) <= rho(n, 8, *L5)
            far = rho(n, 7, i, j) >= rho(n, 7, *L1) and rho(n, 8, i, j) >= rho(n, 8, *L1)
            pred_near = (j == 1 and i <= 6) or (i, j) == (1, 2)
            if pred_near != near or (not pred_near and not far): err.append(("classification", i, j, near, far))
    return err
if __name__ == "__main__":
    ns = [int(a) for a in sys.argv[1:]] or list(range(48, 121)) + [168, 210, 240, 360, 420]
    bad = 0
    for n in ns:
        e = run(n)
        print(n, "OK" if not e else e[:3]); bad += bool(e)
    print("bad =", bad)
