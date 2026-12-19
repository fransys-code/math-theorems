#!/usr/bin/env python3
"""verif2.py DUMP ROOMS c_num c_den  --  second, independent checker of a residue-tree certificate.

Written without reusing verify_tree.py or src/verify_certificate.py. Exact arithmetic only (int, Fraction).
Methods differ on purpose:
  * partition of Z per gap j: every residue modulo L = lcm(moduli) is covered exactly once (array count);
  * tile geometry: all coordinates are affine in n; beyond T (largest crossing point of two coordinate
    functions) every comparison has a fixed sign, so the tiling checked exactly at n = T holds for all n >= T;
  * integrality on a class N = r + m t: an affine map t -> u + s t is integer-valued iff u and s are integers;
  * log2 lower bound: f = 2^k g, 1 <= g < 2, ln g >= truncated atanh series, ln 2 <= truncated series + tail.
Output: the inequality f(N) <= 2c log2 N + C2 for every N >= 2."""
import sys
from fractions import Fraction as Fr
from math import gcd

def lcm(a, b): return a // gcd(a, b) * b

# ---------- rigorous lower bound of log2 for a rational f >= 1 ----------
def ln_bounds_1_2(g, terms=60):
    """for 1 <= g <= 2: (lower, upper) bounds of ln g; ln g = 2 sum z^(2k+1)/(2k+1), z = (g-1)/(g+1) <= 1/3"""
    z = (g - 1) / (g + 1); s = Fr(0); p = z
    for k in range(terms):
        s += p / (2 * k + 1); p *= z * z
    lower = 2 * s
    upper = lower + 2 * p / (1 - z * z)          # tail <= sum of z^(2k+1) from k = terms, all terms positive
    return lower, upper
LN2_LO, LN2_HI = ln_bounds_1_2(Fr(2))
def log2_lower(f):
    f = Fr(f); assert f >= 1
    k = f.numerator.bit_length() - f.denominator.bit_length()
    if Fr(2) ** k > f: k -= 1
    if Fr(2) ** (k + 1) <= f: k += 1
    g = f / Fr(2) ** k; assert 1 <= g < 2
    lo, _ = ln_bounds_1_2(g)
    return k + lo / LN2_HI      # lo >= 0, so dividing by an upper bound of ln 2 gives a lower bound

def euclid(p, q):
    s = 0
    while p and q:
        if p < q: p, q = q, p
        s += p // q; p %= q
    return s

dump, rooms_file, c = sys.argv[1], sys.argv[2], Fr(int(sys.argv[3]), int(sys.argv[4]))
rows = [l.split() for l in open(dump).read().splitlines()[1:] if l.strip()]
leaves = []          # (j, m, r, phi or None, (tile, e, k) or None)
for v in rows:
    j, m, r = int(v[0]), int(v[1]), int(v[2])
    if v[4] == 'X': leaves.append((j, m, r, None, None))
    else: leaves.append((j, m, r, Fr(v[3]), (int(v[4]), int(v[5]), int(v[6]))))
J = max(l[0] for l in leaves)

# ---------- 1. partition ----------
for j in range(1, J + 1):
    mine = [(m, r) for (jj, m, r, _, _) in leaves if jj == j]
    L = 1
    for (m, _) in mine: L = lcm(L, m)
    assert L <= 2 * 10**9, "modulus too large for the coverage count"
    cov = bytearray(L)                     # cov[x] = 1 once x (mod L) is covered
    for (m, r) in mine:
        assert 0 <= r < m
        seg = cov[r::m]                    # the residues x = r (mod m) in [0, L)
        assert seg.count(0) == len(seg), "gap %d: two leaves overlap (at %d mod %d)" % (j, r, m)
        cov[r::m] = b'\x01' * len(seg)
    assert cov.count(1) == L, "gap %d: leaves do not cover Z" % j
print("1. partition: OK for gaps 1..%d" % J)

# ---------- 2. tiles ----------
used = {mv[0] for (_, _, _, ph, mv) in leaves if mv is not None and mv[0] >= 0}
tiles = {}
with open(rooms_file) as fh:
    for line in fh:
        t = int(line[:line.index(' ')])
        if t not in used: continue
        v = line.split()
        a, bs = Fr(int(v[1]), int(v[2])), Fr(int(v[3]), int(v[4])); k, hole = int(v[5]), int(v[6])
        q = [Fr(int(v[7 + 2*u]), int(v[8 + 2*u])) for u in range((len(v) - 7) // 2)]
        pieces = [[(q[8*p + 2*s], q[8*p + 2*s + 1]) for s in range(4)] for p in range(k + 1)]   # (coef of n, coef of i)
        tiles[t] = (a, bs, k, hole, pieces)
        if len(tiles) == len(used): break
assert len(tiles) == len(used), "tile missing in rooms file"

geo = {}
def geometry(t, j):
    """returns T such that the tile is a valid dissection for every real n >= T (raises otherwise)"""
    if (t, j) in geo: return geo[(t, j)]
    a, bs, k, hole, pieces = tiles[t]
    i = a * j; assert i.denominator == 1 and i > 0 and a > 1 and bs >= 0
    val = lambda pq: (pq[0], pq[1] * i)            # affine in n: (slope, constant)
    W = (a, bs * i); H = (a, bs * i + j)
    xs = [(Fr(0), Fr(0)), W]; ys = [(Fr(0), Fr(0)), H]
    for (x, y, w, h) in pieces:
        X, Y, Wd, Hd = val(x), val(y), val(w), val(h)
        xs += [X, (X[0] + Wd[0], X[1] + Wd[1])]; ys += [Y, (Y[0] + Hd[0], Y[1] + Hd[1])]
    T = Fr(1)
    for fam in (xs, ys):
        for u in range(len(fam)):
            for v_ in range(u + 1, len(fam)):
                (s1, c1), (s2, c2) = fam[u], fam[v_]
                if s1 != s2: T = max(T, (c2 - c1) / (s1 - s2) + 1)
    T = Fr(int(T) + 1)
    # all order relations are constant for n >= T; the uncovered area is a polynomial of degree <= 2 in n,
    # so checking the dissection at three consecutive values n = T, T+1, T+2 proves it for every n >= T
    for n in (T, T + 1, T + 2):
        check_at(n, i, j, a, bs, hole, pieces)
    geo[(t, j)] = T; return T

def check_at(n, i, j, a, bs, hole, pieces):
    ev = lambda pq: pq[0] * n + pq[1] * i
    Wn, Hn = ev((a, bs)), ev((a, bs)) + j
    rect = []
    for p, (x, y, w, h) in enumerate(pieces):
        X, Y, Wd, Hd = ev(x), ev(y), ev(w), ev(h)
        if p == hole:
            assert (w, h) in [((Fr(1), Fr(0)), (Fr(1), Fr(1))), ((Fr(1), Fr(1)), (Fr(1), Fr(0)))], "hole is not n x (n+i)"
        else:
            assert w == h, "piece is not a square (as affine functions)"
        assert Wd > 0 and Hd > 0 and X >= 0 and Y >= 0 and X + Wd <= Wn and Y + Hd <= Hn, "piece outside"
        rect.append((X, Y, Wd, Hd))
    assert sum(r[2] * r[3] for r in rect) == Wn * Hn, "area"
    for p in range(len(rect)):
        for q_ in range(p + 1, len(rect)):
            X1, Y1, W1, H1 = rect[p]; X2, Y2, W2, H2 = rect[q_]
            assert X1 + W1 <= X2 or X2 + W2 <= X1 or Y1 + H1 <= Y2 or Y2 + H2 <= Y1, "overlap"

# ---------- 3. moves ----------
groups = {}
for (j, m, r, ph, mv) in leaves: groups.setdefault(j, {}).setdefault(m, []).append((r, ph))
memo = {}
def worst(j, x, d):
    """max Phi over leaves of gap j meeting the class x mod d; None if one is infinite"""
    best = None
    for m, lst in groups[j].items():
        g = gcd(m, d); key = (j, m, g)
        if key not in memo:
            tab = {}
            for (r, ph) in lst:
                old = tab.get(r % g, 'none')
                tab[r % g] = None if (ph is None or old is None) else (ph if old == 'none' else max(old, ph))
            memo[key] = tab
        tab = memo[key]
        if x % g in tab:
            v = tab[x % g]
            if v is None: return None
            best = v if best is None else max(best, v)
    return best
def integer_affine(u, s): return u.denominator == 1 and s.denominator == 1
logs = {}; N0 = 2; least = None
for (j, m, r, ph, mv) in leaves:
    if ph is None:
        # required: j = 1, or j in {2, 4} and the class r mod m contains an odd n (not: m even and r even)
        assert not (j == 1 or (j in (2, 4) and not (m % 2 == 0 and r % 2 == 0))), "required leaf is infinite"
        continue
    t, e, k = mv
    if t < 0:
        assert k == 0 and e > 1 and j % e == 0 and r % e == 0 and m % e == 0
        jn, u, s, f = j // e, Fr(r, e), Fr(m, e), Fr(e)
    else:
        a, bs, kk, hole, pieces = tiles[t]; assert kk == k, "tile %d has %d squares, not %d" % (t, kk, k)
        i = a * j; Tg = geometry(t, j)
        # n = (N - bs i)/a with N = r + m t'  ->  n = un + sn t'
        un, sn = (r - bs * i) / a, Fr(m) / a
        assert integer_affine(un, sn), "n not integer on the class"
        for piece in pieces:
            for (pn, pi_) in piece:
                assert integer_affine(pn * un + pi_ * i, pn * sn), "coordinate not integer on the class"
        assert integer_affine(un / e, sn / e) and (i / e).denominator == 1 and 1 <= i / e <= J, "division by e"
        jn, u, s, f = int(i / e), un / e, sn / e, a * e
        N0 = max(N0, int(a * Tg + bs * i) + 1)
    u, s = int(u), int(s)
    w = worst(jn, u % s, s)
    assert w is not None, "a successor leaf is infinite"
    if f not in logs: logs[f] = log2_lower(f)
    slack = c * logs[f] - (k + w - ph)
    assert slack >= 0, "potential inequality fails at j=%d, %d mod %d" % (j, r, m)
    least = slack if least is None else min(least, slack)
print("2-3. %d leaves, %d tiles: geometry, integrality, successors and k + Phi' - Phi <= c log2(a e) OK; least slack %.6f; N0 = %d"
      % (len(leaves), len(tiles), float(least), N0))

# ---------- 4. base cases N < N0, own dynamic programme ----------
tj = [(t, j, tiles[t], geometry(t, j)) for t in tiles for j in range(1, J + 1) if (tiles[t][0] * j).denominator == 1]
B = {}
def hole_cost(n, i):
    v = euclid(n, n + i)
    for e in range(1, i + 1):
        if i % e == 0 and n % e == 0 and i // e <= J: v = min(v, B[(n // e, i // e)])
    return v
for N in range(1, N0):
    for j in range(1, J + 1):
        v = euclid(N, N + j)
        for e in range(2, j + 1):
            if j % e == 0 and N % e == 0: v = min(v, B[(N // e, j // e)])
        for (t, jj, (a, bs, k, hole, pieces), Tg) in tj:
            if jj != j: continue
            i = a * j; n = (N - bs * i) / a
            if n.denominator != 1 or n < Tg: continue
            if all((pn * n + pi_ * i).denominator == 1 for piece in pieces for (pn, pi_) in piece):
                v = min(v, k + hole_cost(int(n), int(i)))
        B[(N, j)] = v
lookup = {j: {m: dict(lst) for m, lst in groups[j].items()} for j in groups}
def phi_of(j, N):
    for m, tab in lookup[j].items():
        if N % m in tab: return tab[N % m], True
    return None, False
C = Fr(0)
for (N, j), v in B.items():
    ph, _ = phi_of(j, N)
    if ph is None: continue
    C = max(C, v - c * (log2_lower(N) if N > 1 else 0) - ph)
PM = max(ph for (_, _, _, ph, _) in leaves if ph is not None)
Cp = C + PM
def up(x):                                        # x rounded up to a multiple of 1e-6
    y = x * 10**6
    return Fr(-(-y.numerator // y.denominator), 10**6)
print("4. base cases N < %d: C <= %s; max Phi = %s" % (N0, float(up(C)), float(up(PM))))
print("   h(n, n+j) <= c log2 n + %s for n >= 1 and j = 1, or n odd and j in {2, 4}; c = %s" % (up(Cp), c))
print("   f(N) <= %s log2 N + %s for every N >= 2   (constant rounded up)" % (2 * c, up(2 + 2 * Cp - 2 * c)))
assert Cp >= 1, "N = 2 case needs C' >= 1"
print("VERIF2: CERTIFICATE ACCEPTED")
