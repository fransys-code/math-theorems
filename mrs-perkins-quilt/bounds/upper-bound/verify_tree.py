#!/usr/bin/env python3
"""verify_tree.py DUMP GADGETS.json c_num c_den
Exact check (fractions, integers) of a lazy residue-tree certificate (piste d).
States: leaves (j, r mod m), m | 2^x 3^y, one partition of Z per gap j (checked by merging siblings up to the root).
Phi is rounded to 1e-6 (rational). For each finite leaf, the chosen move is checked for ALL N = r mod m:
 - tile: gadget geometry for gap j (check_gadget, copied from src/verify_certificate.py), integer coordinates
   for all t (period check), e | n, reduced gap in 1..J, successor class n' = x mod d, every leaf meeting it
   is finite and k + Phi(succ) - Phi(leaf) <= c log2(a e) with a rational lower bound of log2;
 - division by e: e | j, e | m, e | r.
Required finite: all leaves with j = 1, and for j = 2 and j = 4 every leaf whose class contains an odd n (i.e. not: m even and r even).
Base cases N < N0 as in src/verify_certificate.py (Euclid, division, tiles of the certificate)."""
import sys, json
from fractions import Fraction as F
from math import gcd, ceil
if not __debug__: sys.exit("no -O")
def lcm(a, b): return a * b // gcd(a, b)
def log2_lower(f, K=1 << 16):
    P, Qd = f.numerator ** K, f.denominator ** K
    m = P.bit_length() - Qd.bit_length()
    while (Qd << m) > P if m >= 0 else Qd > (P << -m): m -= 1
    while ((Qd << (m + 1)) <= P) if m + 1 >= 0 else (Qd <= (P << -(m + 1))): m += 1
    return F(m, K)
def euclid(p, q):
    s = 0
    while p and q:
        if p < q: p, q = q, p
        s += p // q; p %= q
    return s
def affine(c, i): return (F(c[1]) * i, F(c[0]))
def check_gadget(g, j):
    a, bs = F(g['a']), F(g['bs']); i = a * j
    assert i.denominator == 1 and i > 0; assert bs >= 0 and a > 1
    assert len(g['rooms']) == g['k'] + 1
    rooms = [tuple(affine(c, i) for c in r) for r in g['rooms']]
    W = (bs * i, a); H = (bs * i + j, a); hole = g['hole']; thr = 1
    def need(A, B, strict):
        if B < 0: raise AssertionError("inequality false for large n")
        if B == 0:
            if A > 0 or (A == 0 and not strict): return 1
            raise AssertionError("constant inequality false")
        t = -A / B; n0 = ceil(t) if not strict else (int(t) + 1 if t == int(t) else ceil(t)); return max(1, n0)
    for k, (x, y, w, h) in enumerate(rooms):
        if k == hole: assert (w == (F(0), F(1)) and h == (i, F(1))) or (h == (F(0), F(1)) and w == (i, F(1)))
        else: assert w == h
        thr = max(thr, need(w[0], w[1], True), need(h[0], h[1], True), need(x[0], x[1], False), need(y[0], y[1], False))
        thr = max(thr, need(W[0] - x[0] - w[0], W[1] - x[1] - w[1], False), need(H[0] - y[0] - h[0], H[1] - y[1] - h[1], False))
    def mul(p, q): return (p[0] * q[0], p[0] * q[1] + p[1] * q[0], p[1] * q[1])
    tot = [F(0)] * 3
    for (x, y, w, h) in rooms: tot = [u + v for u, v in zip(tot, mul(w, h))]
    assert tuple(tot) == mul(W, H), "area"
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
            assert best is not None, "pair not separated"; thr = max(thr, best)
    return thr
dump, G, c = sys.argv[1], json.load(open(sys.argv[2])), F(int(sys.argv[3]), int(sys.argv[4]))
lines = open(dump).read().split('\n')[1:]
leaves = []
for l in lines:
    if not l.strip(): continue
    v = l.split(); j, m, r = int(v[0]), int(v[1]), int(v[2]); ph = F(round(float(v[3]) * 10**6), 10**6)
    if v[4] == 'X': leaves.append((j, m, r, None, None)); continue
    leaves.append((j, m, r, ph, (int(v[4]), int(v[5]), int(v[6]))))
J = max(l[0] for l in leaves)
# 1. partition per j
for jj in range(1, J + 1):
    S = {(m, r) for (j, m, r, _, _) in leaves if j == jj}
    assert len(S) == sum(1 for l in leaves if l[0] == jj), "duplicate leaf"
    changed = True
    while changed and S != {(1, 0)}:
        changed = False
        for (m, r) in sorted(S, reverse=True):
            if (m, r) not in S: continue
            for p in (6, 2, 3):
                if m % p: continue
                M = m // p; R = r % M; sib = [(m, R + t * M) for t in range(p)]
                if all(s in S for s in sib):
                    for s in sib: S.discard(s)
                    assert (M, R) not in S, "overlapping leaves at gap %d: %d mod %d" % (jj, R, M)
                    S.add((M, R)); changed = True; break
    assert S == {(1, 0)}, "leaves of gap %d are not a partition" % jj
    # covering (merge reached the root) + total density 1  =>  pairwise disjoint (two residue classes that meet share a class of positive density)
    assert sum(F(1, l[1]) for l in leaves if l[0] == jj) == 1, "leaves of gap %d overlap" % jj
print("partition OK for gaps 1..%d" % J)
byj = {}
for (j, m, r, ph, mv) in leaves: byj.setdefault(j, []).append((m, r, ph))
cache = {}
def succ_max(j, x, d):
    """max Phi over leaves of gap j meeting the class x mod d; None if one of them is infinite"""
    best = F(-10**9)
    groups = cache.setdefault(j, {})
    for (m, r, ph) in byj[j]:
        pass
    # index by modulus
    idx = cache.setdefault(('idx', j), None)
    if idx is None:
        idx = {}
        for (m, r, ph) in byj[j]: idx.setdefault(m, []).append((r, ph))
        cache[('idx', j)] = idx
    for m, lst in idx.items():
        g = gcd(m, d); key = (j, m, g); tab = cache.get(key)
        if tab is None:
            tab = {}
            for (r, ph) in lst:
                rr = r % g; cur = tab.get(rr, F(-10**9))
                if ph is None: tab[rr] = None
                elif cur is not None and ph > cur: tab[rr] = ph
            cache[key] = tab
        if (x % g) in tab:
            v = tab[x % g]
            if v is None: return None
            best = max(best, v)
    return best
logc = {}
def L(f):
    if f not in logc: logc[f] = log2_lower(f)
    return logc[f]
ng = {}; N0 = 1; worst = None; used = set()
for (j, m, r, ph, mv) in leaves:
    needed = j == 1 or (j in (2, 4) and not (m % 2 == 0 and r % 2 == 0))   # the class contains an odd n
    if ph is None:
        assert not needed, "needed leaf without a move"; continue
    tid, e, k = mv
    if tid < 0:
        assert e > 1 and j % e == 0 and m % e == 0 and r % e == 0; k = 0
        jp, x, d, f = j // e, r // e, m // e, F(e)
    else:
        g = G[str(tid)]; a, bs = F(g['a']), F(g['bs']); i = a * j; assert k == g['k']
        if (tid, j) not in ng: ng[(tid, j)] = check_gadget(g, j)
        used.add(tid)
        n0, dn = (F(r) - bs * i) / a, F(m) / a
        coefs = [(n0, dn)] + [(F(cc[0]) * n0 + F(cc[1]) * i, F(cc[0]) * dn) for rm in g['rooms'] for cc in rm]
        P = 1
        for A, B in coefs: P = lcm(P, B.denominator)
        for t in range(P):
            for A, B in coefs: assert (A + B * t).denominator == 1, "non integer coordinate"
        assert n0.denominator == 1 and dn.denominator == 1; n0, dn = int(n0), int(dn)
        assert n0 % e == 0 and dn % e == 0 and i % e == 0 and 1 <= i // e <= J
        jp, x, d, f = int(i) // e, (n0 // e), dn // e, a * e
        N0 = max(N0, ceil(a * ng[(tid, j)] + bs * i))
    sm = succ_max(jp, x % d if d else x, d)
    assert sm is not None, "successor class meets an infinite leaf"
    lhs = k + sm - ph; rhs = c * L(f)
    assert lhs <= rhs, "potential inequality violated at j=%d r=%d mod %d" % (j, r, m)
    worst = rhs - lhs if worst is None else min(worst, rhs - lhs)
print("moves OK: %d leaves (%d finite), %d tiles, least margin %.6f, N0 = %d" % (len(leaves), sum(1 for l in leaves if l[3] is not None), len(used), float(worst), N0))
def leaf_of(j, N):
    for (m, r, ph) in byj[j]:
        if N % m == r: return ph
    raise AssertionError
# base cases as in verify_certificate.py
allng = {}
for gid in used:
    g = G[str(gid)]
    for jj in range(1, J + 1):
        if (F(g['a']) * jj).denominator != 1: continue
        try: allng[(gid, jj)] = check_gadget(g, jj)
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
        for (gid, jj), t in allng.items():
            if jj != j: continue
            g = G[str(gid)]; a, bs = F(g['a']), F(g['bs']); i = a * j; n = (N - bs * i) / a
            if n.denominator != 1 or n < t: continue
            if any((F(cc[0]) * n + F(cc[1]) * i).denominator != 1 for rm in g['rooms'] for cc in rm): continue
            v = min(v, g['k'] + hole_bound(int(n), int(i)))
        B[(N, j)] = v
Cbase = F(0)
for (N, j), v in B.items():
    # every finite leaf may be reached by the induction: all pairs (N, j) with a finite leaf count
    ph = leaf_of(j, N)
    if ph is None: continue
    lN = L(F(N)) if N > 1 else F(0)
    Cbase = max(Cbase, v - c * lN - ph)
phimax = max(l[3] for l in leaves if l[3] is not None)
Cp = Cbase + phimax
print("c = %s ; C = %s ; max Phi = %s" % (c, Cbase, phimax))
print("For all n >= 1 with (j = 1) or (n odd and j in {2, 4}): h(n, n+j) <= %s log2 n + %s" % (c, Cp))
print("For all N >= 2: f(N) <= %s log2 N + %s   (same reduction as src/verify_certificate.py)" % (2 * c, 2 + 2 * Cp - 2 * c))
print("TREE CERTIFICATE VERIFIED")
