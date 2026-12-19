#!/usr/bin/env python3
"""verify_ld.py CERT.json WEIGHTS theta P_num P_den  --  exact check of an EXPONENTIAL (large-deviation) certificate.

Same certificate format and same checks (G), (S) as ../guillotine/verify_avg.py (code copied; check_gadget copied
verbatim from ../src/verify_certificate.py), except that the "expected potential inequality" is replaced by the
exponential supermartingale inequality, for every state s = (j, r) with move of factor lambda = a e, cost k,
successors s'(tau), tau < lambda (digit condition):
        lambda^(-1-P) * 2^(theta k) * sum_tau w(s'(tau))  <=  w(s)                            (E)
where w(s) = ceil(v(s) 2^K) > 0 are integers built from the floats v(s) of WEIGHTS (any positive numbers would do: the
check is exact), theta is a positive integer and P = P_num/P_den. lambda^(-1-P) is replaced by a rational upper bound
A/B, certified by A^den * lambda^(den+num) >= B^den (integers).
Consequence (RAPPORT.md, Theorem LD): E[2^(theta K_T) Pi_T^(-P) w(s_T)] <= w(s_0) for the ideal digit chain.
Python 3.9+, standard library only."""
import sys, json
from fractions import Fraction as F
from math import gcd, ceil
import math

if not __debug__:
    sys.exit("do not run with -O: the checks are assertions")

def lcm(a, b): return a * b // gcd(a, b)
def log2_lower(f, K=1 << 16):
    P, Qd = f.numerator ** K, f.denominator ** K
    m = P.bit_length() - Qd.bit_length()
    while (Qd << m) > P if m >= 0 else Qd > (P << -m): m -= 1
    while ((Qd << (m + 1)) <= P) if m + 1 >= 0 else (Qd <= (P << -(m + 1))): m += 1
    return F(m, K)

def affine(c, i):
    return (F(c[1]) * i, F(c[0]))

def check_gadget(g, j):
    """copied verbatim from ../src/verify_certificate.py: returns n_g or raises"""
    a, bs = F(g['a']), F(g['bs']); i = a * j
    assert i.denominator == 1 and i > 0, "gap of the hole is not an integer"
    assert bs >= 0 and a > 1, "bs < 0 or a <= 1"
    assert len(g['rooms']) == g['k'] + 1, "number of squares != k"
    rooms = []
    for r in g['rooms']:
        x, y, w, h = (affine(c, i) for c in r); rooms.append((x, y, w, h))
    W = (bs * i, a); H = (bs * i + j, a)
    hole = g['hole']
    thr = 1
    def need(A, B, strict):
        if B < 0: raise AssertionError("inequality false for large n")
        if B == 0:
            if A > 0 or (A == 0 and not strict): return 1
            raise AssertionError("constant inequality false")
        t = -A / B
        n0 = ceil(t) if not strict else (int(t) + 1 if t == int(t) else ceil(t))
        return max(1, n0)
    for k, (x, y, w, h) in enumerate(rooms):
        if k == hole:
            ok = (w == (F(0), F(1)) and h == (i, F(1))) or (h == (F(0), F(1)) and w == (i, F(1)))
            assert ok, "the hole is not n x (n+i)"
        else:
            assert w == h, "piece is not a square"
        thr = max(thr, need(w[0], w[1], True), need(h[0], h[1], True))
        thr = max(thr, need(x[0], x[1], False), need(y[0], y[1], False))
        thr = max(thr, need(W[0] - x[0] - w[0], W[1] - x[1] - w[1], False))
        thr = max(thr, need(H[0] - y[0] - h[0], H[1] - y[1] - h[1], False))
    def mul(p, q): return (p[0] * q[0], p[0] * q[1] + p[1] * q[0], p[1] * q[1])
    tot = [F(0)] * 3
    for (x, y, w, h) in rooms:
        m = mul(w, h); tot = [u + v for u, v in zip(tot, m)]
    assert tuple(tot) == mul(W, H), "area identity false"
    for p in range(len(rooms)):
        for q in range(p + 1, len(rooms)):
            (x1, y1, w1, h1), (x2, y2, w2, h2) = rooms[p], rooms[q]
            cands = [(x2[0] - x1[0] - w1[0], x2[1] - x1[1] - w1[1]), (x1[0] - x2[0] - w2[0], x1[1] - x2[1] - w2[1]),
                     (y2[0] - y1[0] - h1[0], y2[1] - y1[1] - h1[1]), (y1[0] - y2[0] - h2[0], y1[1] - y2[1] - h2[1])]
            best = None
            for A, B in cands:
                try: t = need(A, B, False)
                except AssertionError: continue
                best = t if best is None else min(best, t)
            assert best is not None, "pair not separated"
            thr = max(thr, best)
    return thr

def main():
    cert = json.load(open(sys.argv[1])); theta = int(sys.argv[3]); Pn, Pd = int(sys.argv[4]), int(sys.argv[5])
    assert theta >= 1 and Pn > 0 and Pd > 0
    Q, J = cert['Q'], cert['J']; G = cert['gadgets']
    keys = [(s['j'], s['r']) for s in cert['states']]
    assert len(set(keys)) == len(keys) == J * Q and set(keys) == {(j, r) for j in range(1, J + 1) for r in range(Q)}, "states must be all (j, r)"
    with open(sys.argv[2]) as fh:
        hdr = fh.readline().split(); assert int(hdr[0]) == Q and int(hdr[1]) == J
        v = [float(x) for x in fh]
    assert len(v) == J * Q and all(x > 0 for x in v)
    K = 60 + max(0, math.ceil(-math.log2(min(v))))
    w = {}
    for idx, x in enumerate(v):
        j, r = idx // Q + 1, idx % Q
        fx = F(x) * (1 << K); w[(j, r)] = -((-fx.numerator) // fx.denominator)    # ceil, exact
    ngc = {}; N0 = 1; kmax = 0; lams = {}; checks = []
    for s in cert['states']:
        j, r, e = s['j'], s['r'], s['e']
        if s['g'] < 0:
            assert e > 1 and j % e == 0 and r % e == 0 and Q % e == 0
            sl = Q // e; j2 = j // e; x0 = r // e
            k, f = 0, F(e)
        else:
            g = G[str(s['g'])]; a, bs = F(g['a']), F(g['bs']); i = a * j; k = g['k']
            key = (s['g'], j)
            if key not in ngc: ngc[key] = check_gadget(g, j)
            ng = ngc[key]
            n0, dn = (F(r) - bs * i) / a, F(Q) / a
            coefs = [(n0, dn)]
            for rm in g['rooms']:
                for cc in rm:
                    cn, ci = F(cc[0]), F(cc[1]); coefs.append((cn * n0 + ci * i, cn * dn))
            P = 1
            for A, B in coefs: P = lcm(P, B.denominator)
            for t in range(P):
                for A, B in coefs: assert (A + B * t).denominator == 1, "coordinate is not an integer"
            assert dn.denominator == 1 and n0.denominator == 1
            n0, dn = int(n0), int(dn)
            assert n0 % e == 0 and dn % e == 0, "e does not divide n"
            assert i % e == 0 and 1 <= i // e <= J, "reduced gap outside [1, J]"
            sl = dn // e
            assert sl >= 1 and Q % sl == 0, "digit condition fails"
            j2 = int(i) // e; x0 = n0 // e
            f = a * e
            N0 = max(N0, ceil(a * ng + bs * i))
        # successors: (j2, (x0 + sl tau) mod Q), tau < Q/sl  = the whole class x0 mod sl (sl | Q)
        assert f.denominator == 1 and int(f) == Q // sl, "lambda != number of successors"
        lam = int(f); lams[lam] = 1; kmax = max(kmax, k)
        checks.append(((j, r), j2, sl, x0 % sl, k, lam))
    # coset sums of w over classes mod sl, for each gap
    cs = {}
    for (_, j2, sl, c0, _, _) in checks:
        if (j2, sl) not in cs:
            arr = [0] * sl
            for x in range(Q): arr[x % sl] += w[(j2, x)]
            cs[(j2, sl)] = arr
    # rational upper bounds A/B >= lambda^(-1-P), P = Pn/Pd
    AB = {}
    for lam in lams:
        B = 1 << (100 + math.ceil((1 + Pn / Pd) * math.log2(lam)))
        A = int(F(B) * F(lam ** (-1.0 - Pn / Pd)) * (1 + F(1, 10 ** 12))) + 1
        assert A ** Pd * lam ** (Pd + Pn) >= B ** Pd, "bad rational bound"     # (A/B)^Pd >= lam^-(Pd+Pn)
        while A ** Pd * lam ** (Pd + Pn) < B ** Pd: A += 1      # ensure (A/B)^Pd >= lam^-(Pd+Pn)
        AB[lam] = (A, B)
    worst = None
    for (st, j2, sl, c0, k, lam) in checks:
        A, B = AB[lam]
        lhs = A * (1 << (theta * k)) * cs[(j2, sl)][c0]; rhs = B * w[st]
        assert lhs <= rhs, "exponential inequality (E) violated at %s" % (st,)
        q = F(lhs, rhs); worst = q if worst is None else max(worst, q)
    W = F(max(w.values()), min(w.values()))
    print("OK: %d states, %d gadget-gap pairs checked; theta = %d; P = %d/%d; max ratio lhs/rhs = %.9f" % (len(checks), len(ngc), theta, Pn, Pd, float(worst)))
    print("N0 = %d ; kmax = %d ; lambda in %s ; w_max/w_min = %.6e ; log2 = %.4f" % (N0, kmax, sorted(lams), float(W), math.log2(W.numerator) - math.log2(W.denominator)))
    print("EXPONENTIAL (LARGE-DEVIATION) CERTIFICATE VERIFIED")

main()
