"""Vérification, écrite indépendamment, du lemme local de la borne 1,82172 (BORNE-182172.md).
Termes rationnels exacts ; logarithmes en Decimal à 50 chiffres, arrondis vers le haut avec 1e-30 de marge."""
from fractions import Fraction as F
from decimal import Decimal, getcontext
from math import lcm
import sys
if not __debug__: sys.exit('à lancer sans -O : les contrôles sont des assert')
getcontext().prec = 50
U = 10**20                                    # unité entière, arrondi vers le haut
E = Decimal(10)**-30
T = """181 363 541 706 854 984 1102 1204 1297
164 371 557 722 866 994 1107 1208
266 466 641 795 930 1049 1155
406 587 747 886 1009 1119
549 713 855 981 1093
687 831 960 1074
813 944 1059
931 1047
1037"""
t = {(p, p): 0 for p in range(3, 13)}
for p, l in enumerate(T.split('\n'), 3):
    for q, v in enumerate(map(int, l.split()), p + 1): t[p, q] = v; t[q, p] = -v
assert len(t) == 100
dec = lambda f: Decimal(f.numerator) / Decimal(f.denominator)
up = lambda x: int((x + E) * U) + 1
lnup = lambda f: dec(f).ln() + E
c = F(4, 13); lam = F(3769, 10000); s = lambda d: F(9 * d, 13)
K = dec(F(36, 13)).ln() + 2 * dec(F(169, 153)).ln() - 2 * dec(c**4)
Kdown = int((K - E) * U)
print('beta =', (K / 2).exp())
M = lcm(*range(1, 13))
def term(d, w, R, b):
    """voisin de classe w ; R/M = somme des 1/w' (classes < 12), b = nombre de classes 12"""
    o = R - (M // w if w < 12 else 0); bo = b - (w == 12)
    x0 = F(M, M * d - o); x1 = F(M, M * d - o - bo * (M // 12))
    assert 0 < x0 <= x1
    g = F(min(d, 12), w); p = g * x1 * x1; assert p < 1
    r = -(x0 / s(w) if w < 12 else 0) + 2 * c**3 * max(F(0), 1 - x0 / c) - F(t[min(d, 12), w], 10000)
    return up(dec(r) - (dec(1 - p).ln()) / 2)
tot = 0
for d in range(3, 15):
    base = up(lnup(s(d)) + dec(F(4, 9) - (2 * c**d if d < 5 else 0) - lam * (d - 4)))
    memo = {}; best = None; cnt = [0] * 13
    def rec(w, left, R):
        """choix des effectifs par classe, de 3 à 12"""
        global tot, best
        if w == 12:
            cnt[12] = left
            if d == 4 and cnt[4] == 4: return
            v = base
            for q in range(3, 13):
                if cnt[q]:
                    k = (q, R, left)
                    if k not in memo: memo[k] = term(d, *k)
                    v += cnt[q] * memo[k]
            tot += 1; m = Kdown - v
            if best is None or m < best[0]: best = (m, tuple(cnt[3:]))
            return
        for n in range(left + 1): cnt[w] = n; rec(w + 1, left - n, R + n * (M // w))
        cnt[w] = 0
    rec(3, d, 0)
    print(d, 'marge %.6f' % (best[0] / U), best[1], flush=True); assert best[0] > 0
print(tot, 'configurations')
for q in range(3, 13):                        # d >= 15
    a = F(t[q, 12], 10000) + 2 * c**3; z = F(12, q) * F(3, 31)**2
    kap = -(F(13, 9 * q) if q < 12 else 0) - 2 * c**2 + 15 * z / (2 * (1 - z))
    f = K - E + dec(lam * 11 - F(4, 9) - 15 * a - kap) - lnup(s(15))
    assert f > 0 and lam - a > F(1, 15)
    print('d>=15, classe', q, 'marge %.4f' % f)
print('LEMME LOCAL VÉRIFIÉ')
