"""Spirale : sommets 0..V-1, arêtes i~i+1 et i~i+n, plus un pôle t relié aux sommets extérieurs 0..n-1 (conductances x_i = u_i/w_i).
Test 1 : pour des petits (n, V), le pgcd des coefficients de det(L + diag x), polynôme en x_0..x_{n-1}, vaut 1.
Test 2 : choix successif des x_j (j != s) : pgcd des coefficients restant 1, jusqu'à pgcd(A, B) = 1.
Test 3 : sans bord ajouté, rectangle entre deux sommets extérieurs, calcul exact ; taux du carré « deux copies » et de sa composition."""
from math import gcd, log2
from itertools import combinations
from functools import reduce
def edges(n, V): return [(i, i + 1) for i in range(V - 1)] + [(i, i + n) for i in range(V - n)]
def lap(n, V):
    L = [[0] * V for _ in range(V)]
    for a, b in edges(n, V): L[a][a] += 1; L[b][b] += 1; L[a][b] -= 1; L[b][a] -= 1
    return L
def det(M):
    M = [r[:] for r in M]; N = len(M); p = 1; sg = 1
    if N == 0: return 1
    for k in range(N - 1):
        if M[k][k] == 0:
            i = next((i for i in range(k + 1, N) if M[i][k]), None)
            if i is None: return 0
            M[k], M[i] = M[i], M[k]; sg = -sg
        for i in range(k + 1, N):
            for j in range(k + 1, N): M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // p
        p = M[k][k]
    return sg * M[-1][-1]
def coefs(n, V):
    L = lap(n, V); C = {}
    for m in range(n + 1):
        for S in combinations(range(n), m):
            K = [i for i in range(V) if i not in S]; C[frozenset(S)] = det([[L[a][b] for b in K] for a in K])
    return C
bad = 0; cnt = 0; nontriv = 0
for n in range(2, 6):
    for V in range(2 * n, 27, 1 if n < 5 else 3):
        C = coefs(n, V); cnt += 1; bad += reduce(gcd, C.values()) != 1
        s = 0; used = []
        nontriv += gcd(C[frozenset()] + sum(C[frozenset([j])] for j in range(1, n)), C[frozenset([0])]) != 1
        for j in range(1, n):
            for u, w in ((u, w) for w in range(1, 40) for u in range(w, 2 * w + 1) if gcd(u, w) == 1):
                D = {S: C[S | {j}] * u + C[S] * w for S in C if j not in S}
                if reduce(gcd, D.values()) == 1: break
            else: raise SystemExit('échec')
            C = D; used.append((u, w))
        assert gcd(C[frozenset()], C[frozenset([0])]) == 1
print('test 1 et 2 :', cnt, 'couples (n, V), contre-exemples :', bad)
def rect(n, V, t, P):
    """potentiels entiers (t à 0, courant unitaire en 0), par Cholesky à bande en virgule fixe de P bits, puis contrôle entier exact."""
    W = n + 1; one = 1 << P; order = [i for i in range(V) if i != t]; order.reverse()
    pos = {v: a for a, v in enumerate(order)}; N = V - 1
    R = [dict() for _ in range(N)]
    for a, b in edges(n, V):
        for x, y in ((a, b), (b, a)):
            if x != t:
                i = pos[x]; R[i][i] = R[i].get(i, 0) + one
                if y != t: R[i][pos[y]] = R[i].get(pos[y], 0) - one
    rhs = [0] * N; rhs[pos[0]] = one; T = one
    for k in range(N):
        pk = R[k][k]; T = T * pk >> P
        for i in [c for c in R[k] if c > k]:
            f = (R[k][i] << P) // pk
            for j, v in R[k].items():
                if j > k: R[i][j] = R[i].get(j, 0) - (f * v >> P)
            rhs[i] -= f * rhs[k] >> P
    x = [0] * N
    for k in reversed(range(N)): x[k] = ((rhs[k] - sum(R[k][c] * x[c] for c in R[k] if c > k) // one) << P) // R[k][k]
    half = one >> 1; T = (T + half) >> P
    v = [0] * V
    for k in range(N): v[order[k]] = (T * x[k] + half) >> P
    cur = [0] * V
    for a, b in edges(n, V): d = v[a] - v[b]; cur[a] += d; cur[b] -= d
    assert cur[0] == T and cur[t] == -T and all(c == 0 for i, c in enumerate(cur) if i not in (0, t)), 'Kirchhoff faux'
    g = reduce(gcd, v); return T // g, v[0] // g, g, [abs(v[a] - v[b]) // g for a, b in edges(n, V)]
import sys
for n, V in ((6, 60), (10, 150), (20, 600), (24, 1500)):
    for t in (n // 2, n // 2 + 1, n // 2 - 1, n // 3, 1, n - 1):
        p, q, g, side = rect(n, V, t, 2 * V + 200)
        k = sum(1 for c in side if c); assert sum(c * c for c in side) == p * q
        N = p + q; K = 2 * k + 2; cop = gcd(p, q)
        print('n %d V %d t %d : pgcd %s, carrés nuls %d, K = %d, log2 N = %.2f, K/log2 N = %.5f ; pgcd(a,b) = %d, composition : %.5f' % (n, V, t, g if g < 10**9 else '2^%.0f' % log2(g), side.count(0), K, log2(N), K / log2(N), cop, (K - 1) / log2(N)), flush=True)
        if g == 1 and cop == 1: break
