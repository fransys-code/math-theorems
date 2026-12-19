"""Contrôle de bout en bout, indépendant des vérificateurs : construit le pavage du carré N×N en suivant l'arbre,
puis le contrôle directement (carrés entiers, dans le carré, disjoints, aire totale, pgcd 1).
Usage : pavages_arbre.py CERT.txt GADGETS.json c(pour h) C(pour f)"""
import sys, json, random
from fractions import Fraction as F
from math import gcd, log2
cert, gad, c, C = sys.argv[1], json.load(open(sys.argv[2])), float(F(sys.argv[3])), float(sys.argv[4])
leaf = {}
for l in open(cert).read().split('\n')[1:]:
    v = l.split()
    if v: leaf.setdefault(int(v[0]), {}).setdefault(int(v[1]), {})[int(v[2])] = None if v[4] == 'X' else (int(v[4]), int(v[5]))
T = {int(t): (F(g['a']), F(g['bs']), g['hole'], [[(F(u), F(w)) for u, w in r] for r in g['rooms']]) for t, g in gad.items()}
def euclid(w, h, X, Y, s, sw, out):
    """pave w×h placé en (X, Y), échelle s ; sw : axes échangés"""
    x = y = 0
    while w and h:
        d = min(w, h); out.append((X + s * (y if sw else x), Y + s * (x if sw else y), s * d))
        if w >= h: x += d; w -= d
        else: y += d; h -= d
def nb(p, q):
    s = 0
    while q: s += p // q; p, q = q, p % q
    return s
def pieces(t, N, j):
    """coordonnées du motif t en ce N, ou None s'il n'est pas un pavage entier valide"""
    a, bs, hole, rooms = T[t]; i = a * j; n = (N - bs * i) / a
    if i.denominator != 1 or n.denominator != 1 or n < 1: return None
    P = []
    for r in rooms:
        v = [u * n + w * i for u, w in r]
        if any(z.denominator != 1 or z < 0 for z in v) or v[2] < 1 or v[3] < 1: return None
        P.append(tuple(map(int, v)))
    return (int(n), int(i), P) if disjoint(P, N, N + j) else None
memo = {}; PETIT = 5000
def best(N, j):
    """petits cas : (coût, motif ou -1 (division) ou None (Euclide), e)"""
    if (N, j) in memo: return memo[N, j]
    b = (nb(N, N + j), None, 1)
    for e in range(2, j + 1):
        if j % e == 0 and N % e == 0: b = min(b, (best(N // e, j // e)[0], -1, e), key=lambda z: z[0])
    for t, (a, bs, hole, rooms) in T.items():
        k = len(rooms) - 1
        if k + 1 >= b[0]: continue
        i = a * j; n = (N - bs * i) / a
        if i.denominator != 1 or n.denominator != 1 or n < 1: continue
        n, i = int(n), int(i); d = gcd(n, i)
        o = [(best(n // e, i // e)[0], e) for e in range(1, d + 1) if d % e == 0 and i // e <= 4]
        if o and k + min(o)[0] < b[0] and pieces(t, N, j): b = (k + min(o)[0], t, min(o)[1])
    memo[N, j] = b; return b
def pave(N, j, X, Y, s, sw, out):
    """pave N×(N+j)"""
    while True:
        if N < PETIT: _, t, e = best(N, j)
        else: t, e = next(tab[N % m] for m, tab in leaf[j].items() if N % m in tab)
        if t is None: return euclid(N, N + j, X, Y, s, sw, out)
        if t < 0: N //= e; j //= e; s *= e; continue
        n, i, P = pieces(t, N, j); hole = T[t][2]
        for q, (x, y, w, h) in enumerate(P):
            px, py = X + s * (y if sw else x), Y + s * (x if sw else y)
            if q == hole: nxt = (px, py, sw if w < h else not sw)
            else: assert w == h; out.append((px, py, s * w))
        X, Y, sw = nxt; assert n % e == 0 and i % e == 0
        N = n // e; j = i // e; s *= e
def disjoint(R, W, H):
    return all(x + w <= W and y + h <= H for x, y, w, h in R) and sum(w * h for _, _, w, h in R) == W * H and \
        all(p[0] + p[2] <= q[0] or q[0] + q[2] <= p[0] or p[1] + p[3] <= q[1] or q[1] + q[3] <= p[1] for k, p in enumerate(R) for q in R[:k])
def carre(N):
    j = 1 if N % 2 else 2 if N % 4 == 0 else 4; n = (N - j) // 2; b = n + j; out = [(0, 0, b), (b, b, n)]
    pave(n, j, b, 0, 1, False, out); pave(n, j, 0, b, 1, True, out)
    return out
random.seed(1); tests = list(range(3, 1500)) + [random.randrange(10**4, 10**7) for _ in range(400)] + [random.randrange(10**p, 10**(p + 1)) for p in (12, 20, 30, 60) for _ in range(150)]
pire = -99; moy = []
for N in tests:
    L = carre(N); g = 0
    for p in L: g = gcd(g, p[2])
    assert g == 1 and disjoint([(x, y, s, s) for x, y, s in L], N, N), N
    e = len(L) - 2 * c * log2(N); pire = max(pire, e); moy.append(len(L) / log2(N))
print(len(tests), 'pavages valides ; écart maximal à %.4f log2 N : %.2f (garanti %.2f) ; carrés par bit, N ~ 10^60 : %.3f' % (2 * c, pire, C, sum(moy[-150:]) / 150))
assert pire <= C
