"""Theorem C- of NOTE.md: COMPLETE, certified enumeration of the faces of the regular drawing of K_n.

Usage: python3 enumerate_faces.py N1 N2 ...      (e.g. 3 4 5 6 7 8 10 12 14)

Method (no floating point):
 1. Incidences: two chords with 4 distinct endpoints cross in the interior iff their
    endpoints alternate (exact combinatorics); with a common endpoint, they only
    meet at that vertex; two distinct chords have at most one common point.
 2. On each chord c = [a,b], the crossing points V = c ∩ d are sorted by
    s(V) = <v - P_a, P_b - P_a> with a comparator whose every sign is certified (exactcore.Signer:
    rigorous intervals, exact test in Z[ζ_M]/Φ_M if 0 lies in the interval).  Exact equality
    => same point (concurrency): merge.  Global vertex = set of chords through it.
    Consistency check: every chord of the set sees exactly the same group.
 3. Planar graph: vertices = P_k and crossing points; edges = segments between consecutive
    points on a chord.  EXACT rotation system: the direction of P_a -> P_b (a<b) has
    argument π/2 + π(a+b)/n, i.e. the integer code (n + 2(a+b)) mod 4n in units of π/(2n).
 4. Face traversal (half-edges, face on the left).  Euler check: #cycles = E − V + 2.
    The outer face is the cycle of the n sides.  Size of a face = number of chord changes
    along its boundary (two distinct chords are never collinear).  Orbits = faces (Lemma 5).
 5. Cross-checks against OEIS A007678 (regions), A067153 (hexagons), A331450 (face sizes),
    using the b-files in ./data/.
"""
import os, sys, time, json
from functools import cmp_to_key
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exactcore import *


def arrangement(n):
    S = Signer(n)
    chords = [(a, b) for a in range(n) for b in range(a + 1, n)]
    groups = {}                       # chord -> ordered list of groups (frozenset of crossing chords)
    for c in chords:
        a, b = c
        cross = [d for d in chords if interleave(c, d, n)]

        def svalue(B, d):
            V = meet(B, c, d)                      # (Vx, Vy, Vw) homogeneous
            A, Bp = B.pt(a), B.pt(b)
            dx, dy = Bp[0] - A[0], Bp[1] - A[1]    # direction (doubled coordinates)
            return V, dx, dy

        wsign = {d: S.sign(lambda B, d=d: meet(B, c, d)[2]) for d in cross}
        assert 0 not in wsign.values()

        def cmp(d1, d2):
            if d1 == d2:
                return 0

            def e(B):
                V1, dx, dy = svalue(B, d1)
                V2, _, _ = svalue(B, d2)
                # s(V1) - s(V2) ∝ (W2 V1 - W1 V2)·dir / (W1 W2); multiply by the sign of W1 W2
                ux = V2[2] * V1[0] - V1[2] * V2[0]
                uy = V2[2] * V1[1] - V1[2] * V2[1]
                return ux * dx + uy * dy
            return S.sign(e) * wsign[d1] * wsign[d2]

        srt = sorted(cross, key=cmp_to_key(cmp))
        gl = []
        for d in srt:
            if gl and cmp(gl[-1][-1], d) == 0:
                gl[-1].append(d)
            else:
                gl.append([d])
        # check: strict order between consecutive groups, equality within a group
        for g in gl:
            for d in g:
                assert cmp(g[0], d) == 0
        for g1, g2 in zip(gl, gl[1:]):
            assert cmp(g1[0], g2[0]) < 0
        groups[c] = [frozenset(g) for g in gl]
    # global consistency of concurrencies
    vertices = {}
    for c, gl in groups.items():
        for g in gl:
            key = frozenset(g | {c})
            vertices.setdefault(key, set()).add(c)
    for key, seen in vertices.items():
        assert seen == set(key), "inconsistent concurrency"
    return chords, groups, vertices


def faces(n):
    chords, groups, X = arrangement(n)
    # vertices
    vid = {}
    for k in range(n):
        vid[("P", k)] = len(vid)
    for key in X:
        vid[("X", key)] = len(vid)
    out = {v: [] for v in vid.values()}         # vertex -> [(angle code, neighbour, chord)]
    E = 0
    for c in chords:
        a, b = c
        seq = [vid[("P", a)]] + [vid[("X", g | {c})] for g in groups[c]] + [vid[("P", b)]]
        fwd = (n + 2 * (a + b)) % (4 * n)       # direction a -> b
        bwd = (fwd + 2 * n) % (4 * n)
        for u, v in zip(seq, seq[1:]):
            out[u].append((fwd, v, c))
            out[v].append((bwd, u, c))
            E += 1
    rot = {}
    for v, lst in out.items():
        lst.sort()
        codes = [x[0] for x in lst]
        assert len(set(codes)) == len(codes), "two edges with the same direction at a vertex"
        rot[v] = lst
    pos = {}
    for v, lst in rot.items():
        for i, (_, w, c) in enumerate(lst):
            pos[(v, w)] = i
    chord_of = {}
    for v, lst in rot.items():
        for (_, w, c) in lst:
            chord_of[(v, w)] = c
    # traversal: arriving at v via u->v, take at v the edge preceding (v->u) in counterclockwise order
    used = set()
    cycles = []
    for h0 in chord_of:
        if h0 in used:
            continue
        cyc = []
        h = h0
        while h not in used:
            used.add(h)
            cyc.append(h)
            u, v = h
            i = pos[(v, u)]
            lst = rot[v]
            w = lst[(i - 1) % len(lst)][1]
            h = (v, w)
        assert h == h0
        cycles.append(cyc)
    V = len(vid)
    euler_ok = len(cycles) == E - V + 2
    side = {(k, (k + 1) % n) for k in range(n)} | {((k + 1) % n, k) for k in range(n)}
    Pset = {vid[("P", k)]: k for k in range(n)}
    outer = []
    sizes = Counter()
    hexes = []
    for cyc in cycles:
        cs = [chord_of[h] for h in cyc]
        is_outer = all(h[0] in Pset and h[1] in Pset and (Pset[h[0]], Pset[h[1]]) in side for h in cyc) \
            and len(cyc) == n and all(Pset[h[1]] == (Pset[h[0]] - 1) % n for h in cyc) if n >= 3 else False
        if is_outer:
            outer.append(cyc)
            continue
        corners = sum(1 for i in range(len(cs)) if cs[i] != cs[i - 1])
        sizes[corners] += 1
        if corners == 6:
            seqc = [cs[i] for i in range(len(cs)) if cs[i] != cs[i - 1]]
            hexes.append(seqc)
    info = dict(n=n, V=V, E=E, cycles=len(cycles), euler_ok=euler_ok, outer=len(outer),
                interior_points=len(X), regions=sum(sizes.values()),
                sizes=dict(sorted(sizes.items())), hexagons=len(hexes),
                max_concurrency=max((len(k) for k in X), default=0))
    return info, hexes


def load_bfile(path):
    d = {}
    for line in open(path):
        line = line.strip()
        if line and not line.startswith("#"):
            p = line.split()
            d.setdefault(int(p[0]), []).append(int(p[1]))
    return d


if __name__ == "__main__":
    ns = [int(x) for x in sys.argv[1:]] or [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    base = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
    A007678 = {k: v[0] for k, v in load_bfile(os.path.join(base, "b007678.txt")).items()}
    A067153 = {k: v[0] for k, v in load_bfile(os.path.join(base, "b067153.txt")).items()}
    # A331450: triangle read by rows (T(n,k), k = 3, 4, ...); the b-file is the flattened sequence.
    # Split it back into rows: row n ends when its sum reaches A007678(n).
    flat = [v[0] for _, v in sorted(load_bfile(os.path.join(base, "b331450.txt")).items())]
    A331450, i, m = {}, 0, 3
    while i < len(flat) and m in A007678:
        row, tot = [], 0
        while i < len(flat) and tot < A007678[m]:
            row.append(flat[i]); tot += flat[i]; i += 1
        if tot == A007678[m]:
            A331450[m] = row
        m += 1
    allok = True
    res = {}
    for n in ns:
        t0 = time.time()
        STATS.update(iv=0, exact_zero=0, exact_nonzero=0, max_p=0)
        info, hexes = faces(n)
        res[n] = dict(info, hexes=hexes[:3])
        chk = []
        chk.append(("Euler", info["euler_ok"]))
        chk.append(("unique outer face", info["outer"] == 1))
        if n in A007678:
            chk.append(("A007678", info["regions"] == A007678[n]))
        if n in A067153:
            chk.append(("A067153", info["hexagons"] == A067153[n]))
        if n in A331450:
            row = A331450[n]
            mine = [info["sizes"].get(k, 0) for k in range(3, 3 + len(row))]
            chk.append(("A331450", mine == row and sum(info["sizes"].values()) == sum(row)))
        ok = all(v for _, v in chk)
        allok &= ok
        print(f"n={n:2d} V={info['V']} E={info['E']} bounded faces={info['regions']} "
              f"interior pts={info['interior_points']} max concurrency={info['max_concurrency']} "
              f"sizes={info['sizes']} HEXAGONS={info['hexagons']} | "
              + " ".join(f"{k}:{'ok' if v else 'FAIL'}" for k, v in chk)
              + f" | signs IV={STATS['iv']} exact0={STATS['exact_zero']} exact≠0={STATS['exact_nonzero']} "
              f"| {time.time()-t0:.1f}s", flush=True)
        if hexes:
            print("     example hexagon (boundary chords, cyclic order):", hexes[0])
    print("ENUMERATION:", "ALL CHECKS OK" if allok else "FAIL")
    sys.exit(0 if allok else 1)
