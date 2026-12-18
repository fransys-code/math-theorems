#!/usr/bin/env python3
"""Checks the certificate of Theorem 2 (PROOF.md, section 5) in exact arithmetic (fractions and integers).

 (G) Each tile used, for each gap j where it is used (hole of gap i = a j): pieces affine in n; squares
     (width = height); hole exactly n x (n+i); rectangle W x H with W = a n + bs i, H = W + j; area identity as
     polynomials in n; inclusion, and one fixed linear separation per pair, for all n >= n_g.
 (S) Each state (j, r): all coordinates are integers for all N = r mod Q; e | n; reduced gap i/e in I; exact set
     of successors; inequality k + Phi(s') - Phi(s) <= c log2(a e), with a rigorous rational lower bound for log2.
 (B) The threshold N0, and the constant C over all N < N0, with upper bounds for h(N, N+j) obtained from Euclid's
     algorithm, division and tiles of the certificate only.

Data format: a coordinate [p, q] means p n + q i; rooms are [x, y, width, height]; rooms[hole] is the hole;
in a state, g is the tile (-1: division by e).
Python 3.9+, standard library only. Usage: python3 verify_certificate.py [certificate.json c_num c_den]"""
import sys, json
from fractions import Fraction as F
from math import gcd, ceil
from pathlib import Path

if not __debug__:
    sys.exit("do not run with -O: the checks are assertions")

def lcm(a, b): return a * b // gcd(a, b)
def log2_lower(f, K=1 << 16):
    """rational lower bound for log2(f), f rational > 0: floor(log2(f^K))/K"""
    P, Qd = f.numerator ** K, f.denominator ** K
    m = P.bit_length() - Qd.bit_length()
    while (Qd << m) > P if m >= 0 else Qd > (P << -m): m -= 1      # 2^m <= P/Qd
    while ((Qd << (m + 1)) <= P) if m + 1 >= 0 else (Qd <= (P << -(m + 1))): m += 1
    return F(m, K)

def euclid(p, q):
    s = 0
    while p and q:
        if p < q: p, q = q, p
        s += p // q; p %= q
    return s

def affine(c, i):  # c = [cn, ci] (strings) -> (A, B), meaning A + B n
    return (F(c[1]) * i, F(c[0]))

def check_gadget(g, j):
    """returns n_g (integer >= 1) or raises an error"""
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
    def need(A, B, strict):   # A + B n >= 0 (or > 0) for all n >= threshold: returns it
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
    # areas: sum of w h = W H as polynomials in n
    def mul(p, q): return (p[0] * q[0], p[0] * q[1] + p[1] * q[0], p[1] * q[1])
    tot = [F(0)] * 3
    for (x, y, w, h) in rooms:
        m = mul(w, h); tot = [u + v for u, v in zip(tot, m)]
    assert tuple(tot) == mul(W, H), "area identity false"
    # disjointness: for each pair, one affine separation valid for all n >= threshold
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
    args = sys.argv[1:] or [Path(__file__).resolve().parent / "data" / "certificate.json", 2189, 1250]
    cert = json.load(open(args[0])); c = F(int(args[1]), int(args[2]))
    Q, J = cert['Q'], cert['J']; G = cert['gadgets']
    phi = {(s['j'], s['r']): F(s['phi']) for s in cert['states']}
    assert set(phi) == {(j, r) for j in range(1, J + 1) for r in range(Q)}, "missing states"
    logcache = {}
    def L(f):
        if f not in logcache: logcache[f] = log2_lower(f)
        return logcache[f]
    ng_cache = {}; N0 = 1; worst = None
    for s in cert['states']:
        j, r, e = s['j'], s['r'], s['e']; ph = phi[(j, r)]
        if s['g'] < 0:   # division
            assert e > 1 and j % e == 0 and r % e == 0 and Q % e == 0
            nxt = {(j // e, ((r + Q * t) // e) % Q) for t in range(e)}
            k, f = 0, F(e)
        else:
            g = G[str(s['g'])]; a, bs = F(g['a']), F(g['bs']); i = a * j; k = g['k']
            key = (s['g'], j)
            if key not in ng_cache: ng_cache[key] = check_gadget(g, j)
            ng = ng_cache[key]
            # n(t) = (r + Q t - bs i)/a ; all coordinates are integers for all t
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
            assert i % e == 0 and 1 <= i // e <= J, "reduced gap outside I"
            nxt = {(int(i) // e, ((n0 + dn * t) // e) % Q) for t in range(Q)}
            f = a * e
            # threshold: n >= n_g >= 1 as soon as N >= N0; N = a n + bs i
            N0 = max(N0, ceil(a * ng + bs * i))
        lf = L(f)
        for s2 in nxt:
            lhs = k + phi[s2] - ph
            assert lhs <= c * lf, "potential inequality violated at %s -> %s" % ((j, r), s2)
            margin = c * lf - lhs
            worst = margin if worst is None else min(worst, margin)
    # base cases N < N0: upper bound B(N, j) for h(N, N+j), from certified moves only:
    #   greedy Euclid; division; tile of the certificate (n >= n_g, and integer coordinates at this N).
    allng = {}
    for gid, g in G.items():
        for j in range(1, J + 1):
            if (F(g['a']) * j).denominator != 1: continue
            try: allng[(gid, j)] = check_gadget(g, j)
            except AssertionError: pass
    B = {}
    def hole_bound(n, i):
        v = euclid(n, n + i); d = gcd(n, i)
        for e in range(1, d + 1):
            if d % e == 0 and i // e <= J and (n // e, i // e) in B: v = min(v, B[(n // e, i // e)])
        return v
    for N in range(1, N0):
        for j in range(1, J + 1):
            v = euclid(N, N + j); d = gcd(N, j)
            for e in range(2, d + 1):
                if d % e == 0: v = min(v, B[(N // e, j // e)])
            for (gid, jj), ng in allng.items():
                if jj != j: continue
                g = G[gid]; a, bs = F(g['a']), F(g['bs']); i = a * j; n = (N - bs * i) / a
                if n.denominator != 1 or n < ng: continue
                if any((F(cc[0]) * n + F(cc[1]) * i).denominator != 1 for rm in g['rooms'] for cc in rm): continue
                v = min(v, g['k'] + hole_bound(int(n), int(i)))
            B[(N, j)] = v
    Cbase = F(0)
    for (N, j), v in B.items():
        lN = L(F(N)) if N > 1 else F(0)
        Cbase = max(Cbase, v - c * lN - phi[(j, N % Q)])
    phimax = max(phi.values())
    print("OK: %d states, %d tiles (%d pairs tile-gap) checked" % (len(phi), len(G), len(ng_cache)))
    print("c = %s; least margin %.6f; N0 = %d; C = %s; max Phi = %s" % (c, float(worst), N0, Cbase, phimax))
    Cp = Cbase + phimax
    print("For all n >= 1 and 1 <= i <= %d: h(n, n+i) <= %s log2 n + %s" % (J, c, Cp))
    print("For all N >= 2: f(N) <= %s log2 N + %s" % (2 * c, 2 + 2 * Cp - 2 * c))
    assert 4 <= 2 * c + 2 + 2 * Cp - 2 * c      # N = 2, where f(2) = 4
    print("CERTIFICATE VERIFIED")

if __name__ == "__main__":
    main()
