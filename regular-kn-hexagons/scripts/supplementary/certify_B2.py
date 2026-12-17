"""Supplementary, independent certificate of Theorem B of NOTE.md (not used by the hand proof):
a RIGOROUS check (exact rational arithmetic, no floating point) that the family B2 bounds a
hexagonal face of the regular drawing of K_n for EVERY n >= 48.

Principle:
  * x = pi/n.  Every chord line [a,b] (FIXED integer indices, independent of n) has equation
        X cos((a+b)x) + Y sin((a+b)x) = cos((b-a)x).
  * Each corner V = L1 ∩ L2 is written (Nx/d, Ny/d); the value of an affine form l at V is N/d with
    N, d trigonometric polynomials in x with rational coefficients (fixed integer frequencies).
  * Each "atom" f (N, d, 1-|V|^2, ...) is represented EXACTLY as a Laurent polynomial in z = e^{ix}
    with coefficients in Q(i).  We compute exactly its Taylor coefficients a_m = sum_k c_k (ik)^m/m!,
    its vanishing order m0 at 0 (coefficients a_m = 0 exactly for m < m0), then bound the Lagrange
    remainder: |e^{ikx} - sum_{m<=M} (ikx)^m/m!| <= |kx|^{M+1}/(M+1)!.
    Hence, for 0 < x <= Xb:  s*f(x)/x^m0 >= g(x) := s*sum_{m=m0}^{M} a_m x^{m-m0} - E x^{M+1-m0},
    E = sum_k |c_k| |k|^{M+1}/(M+1)!  (|c_k| bounded by |Re|+|Im|).
  * We prove g > 0 on [0, Xb] by bisection, with the monomial-by-monomial lower bound
        c x^d >= c l^d (c > 0), c u^d (c < 0)   on [l,u] subset [0, inf).
    Everything is in exact fractions. Xb = (355/113)/48 > pi/48.
  * Conclusion: f has constant sign s on (0, pi/48], i.e. for every n >= 48.
Then the combinatorial logic (C1), (C2), (C3), inclusion H ⊂ S0 ∩ S1, is checked on these signs.

Usage: python3 certify_B2.py            (writes the output to stdout)
"""
import sys, time
from fractions import Fraction as Fr
from math import factorial

PI_UP = Fr(355, 113)          # 355/113 > pi  (355/113 - pi = 2.67e-7 > 0)
NMIN = 48
XB = PI_UP / NMIN             # Xb >= pi/48 >= pi/n for all n >= 48

# ---------------------------------------------------------------- Laurent polynomials in z = e^{ix}, coeffs in Q(i)
def L_add(A, B, sB=1):
    C = dict(A)
    for k, (r, i) in B.items():
        r0, i0 = C.get(k, (Fr(0), Fr(0)))
        C[k] = (r0 + sB * r, i0 + sB * i)
    return {k: v for k, v in C.items() if v != (0, 0)}

def L_mul(A, B):
    C = {}
    for k1, (r1, i1) in A.items():
        for k2, (r2, i2) in B.items():
            r0, i0 = C.get(k1 + k2, (Fr(0), Fr(0)))
            C[k1 + k2] = (r0 + r1 * r2 - i1 * i2, i0 + r1 * i2 + i1 * r2)
    return {k: v for k, v in C.items() if v != (0, 0)}

ONE = {0: (Fr(1), Fr(0))}
def cosL(k):
    if k == 0: return dict(ONE)
    return {k: (Fr(1, 2), Fr(0)), -k: (Fr(1, 2), Fr(0))}
def sinL(k):
    if k == 0: return {}
    return {k: (Fr(0), Fr(-1, 2)), -k: (Fr(0), Fr(1, 2))}

def line(a, b):
    """chord [a,b] -> (A,B,C) with A X + B Y = C"""
    return (cosL(a + b), sinL(a + b), cosL(b - a))

def corner(l1, l2):
    a1, b1, c1 = l1; a2, b2, c2 = l2
    Nx = L_add(L_mul(c1, b2), L_mul(c2, b1), -1)
    Ny = L_add(L_mul(a1, c2), L_mul(a2, c1), -1)
    d = L_add(L_mul(a1, b2), L_mul(a2, b1), -1)
    return (Nx, Ny, d)

def vertex(k):
    return (cosL(2 * k), sinL(2 * k), dict(ONE))

def eval_line(l, P):
    a, b, c = l; Nx, Ny, d = P
    return L_add(L_add(L_mul(a, Nx), L_mul(b, Ny)), L_mul(c, d), -1)

# ---------------------------------------------------------------- certification of the sign of one atom on (0, XB]
def taylor_coeff(F, m):
    """exact m-th Taylor coefficient at 0 of f(x) = sum_k c_k e^{ikx}"""
    # (ik)^m = i^m k^m ; c * i^m
    re = Fr(0); im = Fr(0)
    for k, (r, i) in F.items():
        km = Fr(k) ** m
        q = m % 4   # i^m = 1, i, -1, -i
        if q == 0: rr, ii = r, i
        elif q == 1: rr, ii = -i, r
        elif q == 2: rr, ii = -r, -i
        else: rr, ii = i, -r
        re += rr * km; im += ii * km
    f = factorial(m)
    return re / f, im / f

def lower_bound(coeffs, l, u):
    s = Fr(0)
    for d, c in enumerate(coeffs):
        if c > 0: s += c * l ** d
        elif c < 0: s += c * u ** d
    return s

STATS = {"atoms": 0, "zero": 0, "maxdepth": 0, "intervals": 0, "orders": {}}

def certify(F, name=""):
    """returns (sign, m0) with sign constant on (0, XB], or (0, None) if F is identically 0. Raises if fails."""
    STATS["atoms"] += 1
    if not F:
        STATS["zero"] += 1
        return 0, None
    K = max(abs(k) for k in F)
    mag = {k: abs(r) + abs(i) for k, (r, i) in F.items()}
    a = []
    m0 = None
    for m in range(0, 2 * K + 3):
        re, im = taylor_coeff(F, m)
        assert im == 0, "non-real Taylor coefficient: %s" % name
        a.append(re)
        if re != 0:
            m0 = m; break
    assert m0 is not None, "no nonzero Taylor coefficient up to 2K+2 (impossible for nonzero trig poly): %s" % name
    s = 1 if a[m0] > 0 else -1
    M = m0 + 8
    while True:
        while len(a) <= M:
            re, im = taylor_coeff(F, len(a)); assert im == 0; a.append(re)
        E = sum(mag[k] * Fr(abs(k)) ** (M + 1) for k in F) / factorial(M + 1)
        # g(x) = s * sum_{m=m0}^{M} a_m x^{m-m0} - E x^{M+1-m0}
        g = [s * a[m] for m in range(m0, M + 1)] + [-E]
        ok, depth, nint = bisect_positive(g, Fr(0), XB, 40)
        if ok:
            STATS["maxdepth"] = max(STATS["maxdepth"], depth); STATS["intervals"] += nint
            STATS["orders"][m0] = STATS["orders"].get(m0, 0) + 1
            return s, m0
        M += 8
        if M > m0 + 200:
            raise RuntimeError("could not certify atom %s" % name)

def bisect_positive(g, l, u, maxdepth):
    stack = [(l, u, 0)]; depth = 0; nint = 0
    while stack:
        l, u, dd = stack.pop()
        nint += 1
        if lower_bound(g, l, u) > 0:
            depth = max(depth, dd); continue
        if dd >= maxdepth:
            return False, dd, nint
        mid = (l + u) / 2
        stack.append((l, mid, dd + 1)); stack.append((mid, u, dd + 1))
    return True, depth, nint

# ---------------------------------------------------------------- the configuration B2
CH = [(0, 7), (-7, 1), (-2, 2), (-1, 3), (0, 8), (-6, 1)]   # cyclic order; edge i of H lies on CH[i]
NAMES = ["[0,7]", "[1,-7]", "[-2,2]", "[-1,3]", "[0,8]", "[1,-6]"]

def main():
    t0 = time.time()
    out = []
    pr = lambda *s: (print(*s), sys.stdout.flush())
    pr("Certificate B2, x = pi/n in (0, Xb], Xb = (355/113)/48 >= pi/48; exact rational arithmetic")
    Ls = [line(a, b) for a, b in CH]
    V = [corner(Ls[i - 1], Ls[i]) for i in range(6)]          # V[i] = CH[i-1] ∩ CH[i]
    Vname = ["V%d=%s∩%s" % (i, NAMES[i - 1], NAMES[i]) for i in range(6)]
    # 0. denominators d_i (orientation of each corner formula)
    sd = []
    for i in range(6):
        s, m0 = certify(V[i][2], "d%d" % i)
        assert s != 0
        sd.append(s)
    pr("d_i (corner denominators): signs", sd, " -> the 6 corners exist (consecutive lines not parallel)")

    def side(l, P, sP, name):
        s, m0 = certify(eval_line(l, P), name)
        return s * sP, m0

    # 1. (C1) corners strictly inside the unit disk: d^2 - Nx^2 - Ny^2 > 0
    for i in range(6):
        Nx, Ny, d = V[i]
        f = L_add(L_mul(d, d), L_add(L_mul(Nx, Nx), L_mul(Ny, Ny)), -1)
        s, m0 = certify(f, "C1 V%d" % i)
        assert s == 1, "corner %d not inside disk" % i
        pr("(C1) %-22s : 1-|V|^2 > 0 on (0,Xb]  [order x^%d]" % (Vname[i], m0))
    # 2. (C2) strict convexity
    for i in range(6):
        sg = []
        for j in range(6):
            if j in (i, (i + 1) % 6): continue
            s, m0 = side(Ls[i], V[j], sd[j], "C2 e%d V%d" % (i, j))
            assert s != 0
            sg.append((j, s, m0))
        assert len({s for _, s, _ in sg}) == 1, "edge %d not a hull edge: %s" % (i, sg)
        pr("(C2) edge %d on %-7s : corners %s strictly on the same side (sign %+d), orders %s"
           % (i, NAMES[i], [j for j, _, _ in sg], sg[0][1], [m for _, _, m in sg]))
    # 3. H ⊂ S0 ∩ S1  (S0 = P0 P7 P8, S1 = P1 P-6 P-7) : every corner weakly on the side of the opposite vertex
    tri = {"S0": [((0, 7), 8), ((0, 8), 7), ((7, 8), 0)], "S1": [((-6, 1), -7), ((-7, 1), -6), ((-7, -6), 1)]}
    for S, sides in tri.items():
        for (a, b), k in sides:
            l = line(a, b)
            sref, _ = certify(eval_line(l, vertex(k)), "ref")
            assert sref != 0
            res = []
            for j in range(6):
                s, m0 = side(l, V[j], sd[j], "%s [%d,%d] V%d" % (S, a, b, j))
                assert s == 0 or s == sref, "corner %d on the wrong side of [%d,%d]" % (j, a, b)
                res.append("0" if s == 0 else "ok")
            pr("(incl) %s, side [%d,%d] (opposite vertex P_%d) : %s" % (S, a, b, k, " ".join(res)))
    # 4. (C3) the 34 candidate chords [-i,j], 1<=i<=6, 2<=j<=7, other than [-2,2], [-1,3]
    nch = 0; orders = {}
    for i in range(1, 7):
        for j in range(2, 8):
            if (i, j) in ((2, 2), (1, 3)): continue
            l = line(-i, j)
            sg = []; ms = []
            for k in range(6):
                s, m0 = side(l, V[k], sd[k], "C3 [-%d,%d] V%d" % (i, j, k))
                assert s != 0, "chord [-%d,%d] through corner %d" % (i, j, k)
                sg.append(s); ms.append(m0)
            assert len(set(sg)) == 1, "chord [-%d,%d] crosses H: %s" % (i, j, sg)
            nch += 1
            pr("(C3) [-%d,%d] : 6 corners strictly on side %+d  orders %s" % (i, j, sg[0], ms))
    pr("(C3) %d candidate chords excluded" % nch)
    pr("certified atoms: %d (of which %d identically zero = corner on its own line); vanishing orders at 0: %s"
       % (STATS["atoms"], STATS["zero"], dict(sorted(STATS["orders"].items()))))
    pr("bisection: max depth %d, %d intervals in total; time %.1f s" % (STATS["maxdepth"], STATS["intervals"], time.time() - t0))
    pr("CONCLUSION: all conditions (C1), (C2), (C3) restricted to the 34 candidates, and H ⊂ S0∩S1, hold"
       " for all x in (0, pi/48], hence for all n >= 48.")

if __name__ == "__main__":
    main()
