"""Usage: python3 verify_quilt.py FILE...   Each file: "N n", "pieces k", then one "x y side" per line."""
import sys
from math import gcd
for name in sys.argv[1:]:
    rows = [l.split() for l in open(name) if l.strip()]
    N, k = int(rows[0][1]), int(rows[1][1])
    L = [tuple(map(int, r)) for r in rows[2:]]
    assert len(L) == k
    assert all(s > 0 and 0 <= x <= N - s and 0 <= y <= N - s for x, y, s in L), "outside the square"
    assert sum(s * s for _, _, s in L) == N * N, "area"
    for i, (x, y, s) in enumerate(L):
        for u, v, t in L[:i]:
            assert x + s <= u or u + t <= x or y + s <= v or v + t <= y, "overlap"
    assert gcd(*(s for _, _, s in L)) == 1, "common factor"
    print(f"VALID: {N} x {N}, {k} squares")
