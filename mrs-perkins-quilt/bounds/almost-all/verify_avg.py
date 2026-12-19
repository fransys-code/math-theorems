#!/usr/bin/env python3
"""verify_avg.py CERT.json c_num c_den  --  exact check of an AVERAGE-CASE certificate (density theorem, PREUVE.md).

Certificate format: the one of ../src/verify_certificate.py (Q, J, gadgets, states with j, r, e, g, phi).
A state (j, r) stands for the rectangle N x (N+j) with N = r mod Q (1 <= j <= J, 0 <= r < Q).
Checks, all in exact rational / integer arithmetic:
 (G) each gadget used, for each gap j where it is used: same checks as verify_certificate.py (squares, hole
     exactly n x (n+i), outer W x H with W = a n + bs i, H = W + j, area identity as polynomials in n,
     inclusion, one affine separation per pair), valid for n >= n_g. [function check_gadget copied verbatim]
 (S) each state of the certificate: integer coordinates for every N = r mod Q; e | n; reduced gap in [1, J];
     DIGIT CONDITION: n' = n'_0 + s t (N = r + Q t) with s an integer dividing Q, so that, writing
     t = tau + (Q/s) u, the successor residue depends only on tau and the next digit is t' = u + const(tau);
     every successor state belongs to the certificate;
     EXPECTED inequality  k + (s/Q) * sum_{tau < Q/s} Phi(succ(tau)) - Phi(state) <= c * log2(a e)
     with a rational lower bound for log2 (floor(log2(x^K))/K, K = 2^16).
 (T) the top states needed by f(N) <= 2 + 2 h(n, n+j) are present: (1, r) for all r, (2, r), (4, r) for r odd.
Python 3.9+, standard library only."""
import sys, json
from fractions import Fraction as F
from math import gcd, ceil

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
    cert = json.load(open(sys.argv[1])); c = F(int(sys.argv[2]), int(sys.argv[3]))
    Q, J = cert['Q'], cert['J']; G = cert['gadgets']
    phi = {(s['j'], s['r']): F(s['phi']) for s in cert['states']}
    assert len(phi) == len(cert['states']), "duplicate state"
    for (j, r) in phi: assert 1 <= j <= J and 0 <= r < Q
    for r in range(Q):                                   # (T)
        assert (1, r) in phi, "missing top state"
        if r % 2 == 1 and J >= 4: assert (2, r) in phi and (4, r) in phi, "missing top state"
    logc = {}
    def L(f):
        if f not in logc: logc[f] = log2_lower(f)
        return logc[f]
    ngc = {}; N0 = 1; worst = None; kmax = 0; lmin = None; nmoves = 0
    for s in cert['states']:
        j, r, e = s['j'], s['r'], s['e']; ph = phi[(j, r)]
        if s['g'] < 0:                                   # division of the rectangle by e
            assert e > 1 and j % e == 0 and r % e == 0 and Q % e == 0
            sl = Q // e                                  # n' = r/e + (Q/e) t
            assert Q % sl == 0
            succ = [(j // e, (r // e + sl * tau) % Q) for tau in range(Q // sl)]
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
            sl = dn // e                                 # n' = n0/e + sl t
            assert sl >= 1 and Q % sl == 0, "digit condition fails"
            succ = [(int(i) // e, (n0 // e + sl * tau) % Q) for tau in range(Q // sl)]
            f = a * e
            N0 = max(N0, ceil(a * ng + bs * i))
        for s2 in succ: assert s2 in phi, "successor outside the certificate"
        mean = sum(phi[s2] for s2 in succ) / len(succ)
        lf = L(f)
        lhs = k + mean - ph
        assert lhs <= c * lf, "expected potential inequality violated at %s" % ((j, r),)
        m = c * lf - lhs; worst = m if worst is None else min(worst, m)
        kmax = max(kmax, k); lmin = lf if lmin is None else min(lmin, lf); nmoves += 1
    phimax = max(phi.values()); phimin = min(phi.values())
    print("OK: %d states, %d gadget-gap pairs checked; c = %s; least margin %.6f" % (len(phi), len(ngc), c, float(worst)))
    print("N0 = %d ; max Phi = %s (%.4f) ; min Phi = %s ; kmax = %d ; lmin = %s (%.4f)" % (N0, phimax, float(phimax), phimin, kmax, lmin, float(lmin)))
    print("AVERAGE-CASE CERTIFICATE VERIFIED")

main()
