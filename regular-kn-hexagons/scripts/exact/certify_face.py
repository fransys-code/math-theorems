"""Theorem C+ of NOTE.md: certificate of a hexagonal face, in certified arithmetic
(rigorous intervals + exact test), using the face criterion of Lemma 4 (appendix).

Usage:  python3 certify_face.py table          # the 16 hexagons of Theorem C+ (n even, 16..46)
        python3 certify_face.py controls       # positive / negative controls

For n and six chords L_1..L_6 (cyclic order), we check:
 (C0) the six chords are distinct;
 (C1) L_i and L_{i+1} cross at a point interior to the disk (alternating endpoints, exact
      combinatorial test) or share an endpoint (corner = vertex of the polygon);
 (C2) strict convexity: there is σ ∈ {+1,-1} such that for all i and all j ∉ {i, i+1},
      orient(V_i, V_{i+1}, V_j) = σ (certified sign, never 0), where V_i = L_i ∩ L_{i+1};
 (C3) for each of the n(n-1)/2 chords c (sides included), the six signs side_c(V_j) ∈ {-1,0,+1}
      are all >= 0 or all <= 0.
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exactcore import *

TABLE = {
    16: [(0, 4), (1, 7), (2, 13), (1, 6), (2, 12), (3, 15)],
    18: [(0, 7), (1, 9), (4, 15), (6, 17), (2, 12), (3, 14)],
    20: [(0, 4), (1, 7), (2, 15), (1, 8), (2, 16), (3, 19)],
    22: [(0, 5), (1, 9), (2, 17), (1, 8), (2, 16), (3, 20)],
    24: [(0, 4), (1, 8), (2, 20), (1, 7), (2, 19), (3, 23)],
    26: [(0, 4), (1, 8), (2, 22), (1, 7), (2, 21), (3, 25)],
    28: [(0, 4), (1, 8), (2, 24), (1, 7), (2, 23), (3, 27)],
    30: [(0, 5), (1, 10), (2, 24), (1, 9), (2, 23), (3, 28)],
    32: [(0, 4), (1, 8), (2, 26), (1, 9), (2, 27), (3, 31)],
    34: [(0, 4), (1, 8), (2, 28), (1, 9), (2, 29), (3, 33)],
    36: [(0, 4), (1, 8), (2, 30), (1, 9), (2, 31), (3, 35)],
    38: [(0, 4), (1, 8), (2, 32), (1, 9), (2, 33), (3, 37)],
    40: [(0, 4), (1, 8), (2, 34), (1, 9), (2, 35), (3, 39)],
    42: [(0, 5), (2, 16), (3, 37), (4, 41), (2, 15), (3, 36)],
    44: [(0, 5), (1, 11), (2, 37), (1, 10), (2, 36), (3, 42)],
    46: [(0, 5), (1, 11), (2, 39), (1, 10), (2, 38), (3, 44)],
}


def norm(c, n):
    a, b = sorted(x % n for x in c)
    return (a, b)


def certify(n, chords, verbose=False):
    """Returns (ok, message, info)."""
    L = [norm(c, n) for c in chords]
    k = len(L)
    info = {"touch": 0}
    if len(set(L)) != k or any(a == b for a, b in L):
        return False, "C0: chords not distinct / degenerate", info
    S = Signer(n)
    # (C1)
    for i in range(k):
        c, d = L[i], L[(i + 1) % k]
        if not (interleave(c, d, n) or common_endpoint(c, d, n) is not None):
            return False, f"C1: {c} and {d} do not meet in the disk", info
    corner_vertex = [common_endpoint(L[i], L[(i + 1) % k], n) for i in range(k)]
    info["corners_on_boundary"] = sum(v is not None for v in corner_vertex)

    def V(B, i):
        i %= k
        return meet(B, L[i], L[(i + 1) % k])

    sw = [S.sign(lambda B, i=i: V(B, i)[2]) for i in range(k)]   # sign of the homogeneous weight
    if 0 in sw:
        return False, "C1: parallel lines", info
    # (C2)
    sig = None
    for i in range(k):
        for j in range(k):
            if j in (i, (i + 1) % k):
                continue
            s = S.sign(lambda B, i=i, j=j: det3(V(B, i), V(B, i + 1), V(B, j)))
            s *= sw[i] * sw[(i + 1) % k] * sw[j]
            if s == 0:
                return False, f"C2: corners V{i},V{i+1},V{j} collinear (merge/concurrency)", info
            if sig is None:
                sig = s
            elif s != sig:
                return False, f"C2: not convex (i={i}, j={j})", info
    info["orientation"] = sig
    # (C3)
    for a in range(n):
        for b in range(a + 1, n):
            c = (a, b)
            signs = []
            for j in range(k):
                s = S.sign(lambda B, j=j: dot3(line(B, c), V(B, j))) * sw[j]
                signs.append(s)
            if min(signs) < 0 < max(signs):
                return False, f"C3: chord {c} crosses the interior (signs {signs})", info
            if 0 in signs and c not in L:
                info["touch"] += 1
    return True, "face of size %d certified" % k, info


def run_table():
    allok = True
    for n, ch in TABLE.items():
        t0 = time.time()
        STATS.update(iv=0, exact_zero=0, exact_nonzero=0, max_p=0)
        ok, msg, info = certify(n, ch)
        allok &= ok
        print(f"n={n:2d} {ch}  -> {'OK ' if ok else 'FAIL'} {msg} | chords through a corner (non-side): "
              f"{info.get('touch')} | corners on boundary: {info.get('corners_on_boundary')} | signs IV={STATS['iv']} "
              f"exact0={STATS['exact_zero']} exact≠0={STATS['exact_nonzero']} | {time.time()-t0:.1f}s", flush=True)
    print("TABLE (Theorem C+):", "ALL CERTIFIED" if allok else "FAIL")
    return allok


def run_controls():
    """Controls: each line states the expected verdict."""
    m = lambda n: (n - 1) // 2
    # family A of Theorem A, in the correct cyclic order:
    A = lambda n: [(-1, 2), (0, m(n)), (-3, 1), (-1, 3), (0, m(n) + 1), (-2, 1)]
    # same chords with the first two swapped (wrong cyclic order):
    A_plan = lambda n: [(0, m(n)), (-1, 2), (-3, 1), (-1, 3), (0, m(n) + 1), (-2, 1)]
    B2 = [(0, 7), (1, -7), (-2, 2), (-1, 3), (0, 8), (1, -6)]
    cases = [
        # positive
        ("family A, n=9", 9, A(9), True),
        ("family A, n=15", 15, A(15), True),
        ("family A, n=31", 31, A(31), True),
        ("B2, n=48 (threshold)", 48, B2, True),
        ("B2, n=60 (highly composite)", 60, B2, True),
        # negative
        ("B2, n=44 (below threshold)", 44, B2, False),
        ("B2, n=47 (below threshold)", 47, B2, False),
        ("B2, n=30 (exact concurrency of 4 chords)", 30, B2, False),
        ("table n=16, permuted order", 16, [TABLE[16][i] for i in (0, 2, 1, 3, 4, 5)], False),
        ("table n=16, one chord shifted", 16, TABLE[16][:5] + [(3, 14)], False),
        ("table n=20 used for n=22", 22, TABLE[20], False),
        ("A for n=7 (too small)", 7, A(7), False),
        ("A with two chords swapped, n=9", 9, A_plan(9), False),
        ("A with two chords swapped, n=15", 15, A_plan(15), False),
        ("6 random chords n=30", 30, [(0, 11), (4, 19), (7, 25), (2, 16), (9, 28), (5, 21)], False),
        ("triangle P0P1P2 n=6 (crossed by the chords from P1)", 6, [(0, 1), (1, 2), (0, 2)], False),
        ("triangle P0 P1 O, n=4 (corners on boundary, true face)", 4, [(0, 1), (1, 3), (0, 2)], True),
        ("central triangle n=6 (3 short diagonals)", 6, [(0, 2), (2, 4), (0, 4)], False),
    ]
    allok = True
    for name, n, ch, expect in cases:
        ok, msg, info = certify(n, ch)
        good = ok == expect
        allok &= good
        print(f"[{'OK' if good else 'UNEXPECTED'}] {name}: certified={ok} (expected {expect}) — {msg}")
    print("CONTROLS:", "ALL AS EXPECTED" if allok else "FAIL")
    return allok


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "table"
    r = run_table() if what == "table" else run_controls()
    sys.exit(0 if r else 1)
