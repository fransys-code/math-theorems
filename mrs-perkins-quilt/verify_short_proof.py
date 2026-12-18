#!/usr/bin/env python3
"""Checks the hand proof of Theorem 1 (PROOF.md, sections 1 to 4).

The table of tiles is read from PROOF.md. The induction table and the base cases are transcribed below.

1. The twelve tiles (data/twelve_tiles.json, and the table of PROOF.md, which must agree): squares, hole, areas,
   inclusion and disjointness for all n, j > 0, in exact arithmetic.
2. The arithmetic of the induction table, in exact fractions.
3. The list of fifteen base cases, and their bounds.
4. Complete tilings built by following the proof, for all N <= 3000 and random N up to 10^30, checked by a sweep.

Python 3.9+, standard library only. Usage: python3 verify_short_proof.py"""
import json
import random
import re
import sys
from fractions import Fraction as F
from math import gcd
from pathlib import Path

if not __debug__:
    sys.exit("do not run with -O: the checks are assertions")
sys.setrecursionlimit(10000)
HERE = Path(__file__).resolve().parent
TILES = json.loads((HERE / "data" / "twelve_tiles.json").read_text())
SQUARES = dict(A1=3, A2=3, B=4, C2=5, C3=5, C5=5, C6=5, D5=6, D8=6, D11=6, E9=8, E23=8)

# ------------------------------------------------------------------ 1. tiles
# A pair (u, v) stands for u n + v j. If u, v >= 0 the form is >= 0 for all n, j > 0: the only criterion used.


def nonneg(p):
    return p[0] >= 0 and p[1] >= 0


def sub(p, *qs):
    return p[0] - sum(q[0] for q in qs), p[1] - sum(q[1] for q in qs)


def mul(p, q):
    return p[0] * q[0], p[0] * q[1] + p[1] * q[0], p[1] * q[1]


def form(s):
    """'2n+5j/2' -> (2, 5/2)"""
    n = j = F(0)
    s = s.strip()
    for sign, num, var, den in re.findall(r"([+-]?)(\d*)([nj])(?:/(\d+))?", s):
        v = F(int(num or 1), int(den or 1)) * (-1 if sign == "-" else 1)
        if var == "n":
            n += v
        else:
            j += v
    assert s == "0" or re.fullmatch(r"(?:[+-]?\d*[nj](?:/\d+)?)+", s), s
    return n, j


def table_of_the_proof():
    out = {}
    for line in (HERE / "PROOF.md").read_text(encoding="utf-8").splitlines():
        m = re.match(r"\| (A\d|B|C\d|D\d+|E\d+) \| ([^|]*) \| ([^|]*) \| ([^|]*) \|$", line)
        if m:
            sq = [tuple(map(form, re.split("[,;]", s))) for s in re.findall(r"\[([^\]]*)\]", m[3])]
            x, y, w, h = re.fullmatch(r"\((.*), (.*)\), (.*)×\((.*)\)", m[4].strip()).groups()
            out[m[1]] = form(m[2]), sorted((x, y, s, s) for x, y, s in sq), tuple(map(form, (x, y, w, h)))
    return out


def check_tiles():
    table = table_of_the_proof()
    assert set(table) == set(TILES) == set(SQUARES)
    for name, g in TILES.items():
        R = [tuple((F(u), F(v)) for u, v in r) for r in g["rooms"]]
        a, d, hole = F(g["a"]), F(g["d"]), g["hole"]
        W, H = (a, d), (a, d + 1)
        squares = [r for q, r in enumerate(R) if q != hole]
        assert table[name] == (W, sorted(squares), R[hole]), name
        assert len(squares) == SQUARES[name]
        assert R[hole][2] == (1, 0) and R[hole][3] == (1, a)            # hole n x (n + a j)
        assert all(w == h for _, _, w, h in squares)
        for x, y, w, h in R:
            assert w != (0, 0) and all(map(nonneg, (x, y, w, h, sub(W, x, w), sub(H, y, h)))), name
        assert tuple(sum(mul(r[2], r[3])[z] for r in R) for z in range(3)) == mul(W, H), name
        for p in range(len(R)):
            for q in range(p):
                A, B = R[p], R[q]
                assert any(map(nonneg, (sub(B[0], A[0], A[2]), sub(A[0], B[0], B[2]),
                                        sub(B[1], A[1], A[3]), sub(A[1], B[1], B[3])))), (name, p, q)


# ------------------------------------------------------------------ 2. induction table
H1, H2, H4, H4P = F(13, 2), F(11, 2), F(5), F(7, 2)


def check_table():
    two, nine = F(2), F(13, 2)          # L(2x) >= L(x) + 2, L(9x) = L(x) + 13/2
    assert 3 ** 8 < 2 ** 13
    assert 3 + H2 - two <= H1 and H1 - two <= H2
    assert 5 + H2 - nine <= H2 and 6 + H2 - nine <= H2 and 4 + H4P - two <= H2
    assert H2 - two <= H4P <= H4 and 5 + H4 - nine <= H4P and 6 + H4 - nine <= H4
    assert 8 + H2 - two - nine <= H4


# ------------------------------------------------------------------ 3, 4. tilings built from the proof
GAP2 = {4: "C2", 6: "C3", 1: "C5", 3: "C6", 5: "D5", 8: "D8", 2: "D11", 0: "B", 7: "B"}
GAP4 = {8: "C2", 3: "C3", 2: "C5", 6: "C6", 1: "D5", 7: "D8", 4: "D11", 0: "E9", 5: "E23"}


def below(count, const, N, num, den):
    """count <= (num/den) log_3 N + const, exactly"""
    t = (count - const) * den / num     # need t <= log_3 N
    return t <= 0 or 3 ** t.numerator <= N ** t.denominator


def const(N, j):
    if j == 1:
        return H1
    if j == 2:
        return H2
    return H4P if N % 2 == 0 or N % 9 in (2, 3, 6, 8) else H4


def euclid(p, q):
    x = y = 0
    out = []
    while p and q:
        if p <= q:
            out.append((x, y, p))
            y += p
            q -= p
        else:
            out.append((x, y, q))
            x += q
            p -= q
    return out


memo = {}
base = set()


def tile(N, j):
    """The tiling of N x (N+j) given by the induction, as a list of (x, y, side)."""
    if (N, j) in memo:
        return memo[N, j]
    if j > 1 and N % 2 == 0:
        out = [(2 * x, 2 * y, 2 * s) for x, y, s in tile(N // 2, j // 2)]
    else:
        name = ("A1" if N % 2 else "A2") if j == 1 else (GAP2 if j == 2 else GAP4)[N % 9]
        g = TILES[name]
        a = g["a"]
        n = (N - F(g["d"]) * j) / a
        assert n.denominator == 1
        n = int(n)
        if n < 1:
            base.add((j, N))
            out = euclid(N, N + j)
        else:
            e = {"A": 1, "B": 1, "C": 3, "D": 3, "E": 6}[name[0]]
            assert n % e == 0 == a * j % e
            out = []
            for q, room in enumerate(g["rooms"]):
                v = [F(u) * n + F(w) * j for u, w in room]
                assert all(z.denominator == 1 for z in v)
                X, Y, w, h = map(int, v)
                if q == g["hole"]:
                    out += [(X + e * x, Y + e * y, e * s) for x, y, s in tile(n // e, a * j // e)]
                else:
                    out.append((X, Y, w))
    memo[N, j] = out
    return out


def is_tiling(W, H, T):
    """inclusion, total area, and no overlap: every overlap shows on the left edge of some square"""
    if any(s <= 0 or x < 0 or y < 0 or x + s > W or y + s > H for x, y, s in T):
        return False
    if sum(s * s for _, _, s in T) != W * H:
        return False
    for X in {x for x, _, _ in T}:
        col = sorted((y, y + s) for x, y, s in T if x <= X < x + s)
        if any(p[1] > q[0] for p, q in zip(col, col[1:])):
            return False
    return True


BASE = ({(1, N) for N in (1, 2)} | {(2, N) for N in (1, 3, 5, 11)}
        | {(4, N) for N in (1, 3, 5, 7, 9, 11, 13, 15, 23)})


def main():
    check_tiles()
    print("12 tiles: valid for all n, j > 0, and equal to the table of PROOF.md")
    check_table()
    print("induction table: arithmetic correct")
    rnd = random.Random(1)
    big = [rnd.randrange(3, 10 ** rnd.randrange(4, 31)) for _ in range(1000)]
    cases = [(N, j) for N in range(1, 3001) for j in (1, 2, 4)] + [(N, rnd.choice((1, 2, 4))) for N in big]
    for N, j in cases:
        T = tile(N, j)
        assert is_tiling(N, N + j, T) and below(len(T), const(N, j), N, 13, 4), (N, j)
    print(len(cases), "rectangles: tilings valid and within the bounds")
    assert base == BASE
    print(len(base), "base cases (gap, N, squares):", sorted((j, N, len(memo[N, j])) for j, N in base))
    squares = list(range(3, 3001)) + big[:500]
    for N in squares:
        i = 1 if N % 2 else 2 if N % 4 == 0 else 4
        a = (N - i) // 2
        assert gcd(a, a + i) == 1
        R = tile(a, i)
        T = [(0, 0, a), (a, a, a + i)] + [(x, y + a, s) for x, y, s in R] + [(y + a, x, s) for x, y, s in R]
        assert is_tiling(N, N, T) and gcd(*[s for _, _, s in T]) == 1 and below(len(T), F(11), N, 13, 2), N
    print(len(squares), "squares: tilings valid, gcd 1, within 13/2 log3 N + 11")
    print("SHORT PROOF CHECKED")


main()
