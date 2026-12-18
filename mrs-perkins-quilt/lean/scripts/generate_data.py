"""Generates the Lean data files `Perkins/Data/*.lean` from `data/certificate.json`.

Nothing here has to be trusted: Lean rechecks everything in its kernel (`statesOK`, `excRowOK`).
Needs a C compiler (`cc`) for `exceptions.c`. Usage (from anywhere): python3 -I lean/scripts/generate_data.py
"""
import json, subprocess, tempfile
from fractions import Fraction as F
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT.parent / "data" / "certificate.json"
OUT = ROOT / "Perkins" / "Data"
Q, J, K, D = 576, 4, 4096, 10**6
CN, CD = 2189, 1250                      # c = 2189/1250
CST, CH, CF = 269280, 8722730, 9300000   # constants times D: induction, h, f (see Certificate.lean)
CHUNK = 24                               # states per file

cert = json.loads(CERT.read_text())
assert cert["Q"] == Q and cert["J"] == J and F(cert["c"]) == F(CN, CD)
G = {int(k): dict(a=F(g["a"]), bs=F(g["bs"]), k=g["k"], hole=g["hole"],
                  rooms=[[(F(c[0]), F(c[1])) for c in rm] for rm in g["rooms"]]) for k, g in cert["gadgets"].items()}
ST = {(s["j"], s["r"]): s for s in cert["states"]}
KEYS = [(j, r) for j in range(1, J + 1) for r in range(Q)]
PHI = {}
for key, s in ST.items():
    v = F(s["phi"]) * D
    assert v.denominator == 1 and v >= 0
    PHI[key] = int(v)

def mlog(p, q=1):                         # largest m with 2^m q^K <= p^K
    return (p ** K // q ** K).bit_length() - 1

def ineq(k, p, p2, m):
    return CD * K * (D * k + p2) <= CN * D * m + CD * K * p

def integer(v):
    assert v.denominator == 1 and v >= 0, v
    return int(v)

# ---------------------------------------------------------------- moves
def least_t(A, B):                        # least t >= 0 with A + B t >= 0, or None; needs B >= 0
    return None if B < 0 or (B == 0 and A < 0) else max(0, -(A // B)) if B else 0

def instance(j, r, g):
    """The tile g for N = r + Q t: (t0, rooms affine in t, i), valid for t >= t0, or None."""
    a, bs = g["a"], g["bs"]; i = a * j; n0, dn = (r - bs * i) / a, F(Q) / a
    if any(v.denominator != 1 for v in (i, n0, dn)): return None
    rooms = []
    for rm in g["rooms"]:
        rm = [(c[0] * n0 + c[1] * i, c[0] * dn) for c in rm]
        if any(v.denominator != 1 for p in rm for v in p): return None
        rooms.append([(int(A), int(B)) for A, B in rm])
    W, H = (r, Q), (r + j, Q)
    gap = lambda p, w, q: least_t(q[0] - p[0] - w[0], q[1] - p[1] - w[1])     # p + w <= q
    need = [least_t(int(n0) - 1, int(dn))]
    for x, y, w, h in rooms:
        need += [least_t(*x), least_t(*y), least_t(w[0] - 1, w[1]), least_t(h[0] - 1, h[1]), gap(x, w, W), gap(y, h, H)]
    for k, p in enumerate(rooms):
        for q in rooms[:k]:
            ts = [gap(p[0], p[2], q[0]), gap(q[0], q[2], p[0]), gap(p[1], p[3], q[1]), gap(q[1], q[3], p[1])]
            need.append(min((t for t in ts if t is not None), default=None))
    return None if None in need else (max(need), rooms, int(i))

INST = {}                                 # (j, r, g) -> instance
MOVES = {}                                # (j, r) -> {(g, e): (t0, A, B, i, k)}, leading to (A + B t, i)
for j, r in KEYS:
    mv = MOVES[j, r] = {(-1, e): (0, r // e, Q // e, j // e, 0)
                        for e in range(2, j + 1) if j % e == r % e == Q % e == 0}
    for gid, g in G.items():
        inst = instance(j, r, g)
        if inst is None: continue
        t0, rooms, i = INST[j, r, gid] = inst; n = rooms[g["hole"]][2]
        assert rooms[g["hole"]][3] == (n[0] + i, n[1]), "hole is not n x (n+i)"
        for e in range(1, i + 1):
            if n[0] % e == n[1] % e == i % e == 0 and i // e <= J:
                mv[gid, e] = (t0, n[0] // e, n[1] // e, i // e, g["k"])

def lean_move(j, r):
    s = ST[j, r]; gid, e = s["g"], s["e"]; t0, A, B, i1, k = MOVES[j, r][gid, e]
    A += B * t0; per = Q // gcd(Q, B)
    f = G[gid]["a"] * e if gid >= 0 else F(e)
    m = mlog(f.numerator, f.denominator)
    assert all(ineq(k, PHI[j, r], PHI[i1, (A + B * u) % Q], m) for u in range(per))
    if gid < 0: return ".homot %d %d" % (e, m)
    aff = lambda p: "⟨%d, %d⟩" % (p[0] + p[1] * t0, p[1])
    _, rooms, i = INST[j, r, gid]; h = rooms[G[gid]["hole"]]
    sq = [q for x, q in enumerate(rooms) if x != G[gid]["hole"]]
    assert all(q[2] == q[3] for q in sq)
    return ".gadget ⟨%d, [%s], %s, %s, %s, %d, %d, %d, %d, %d, %d⟩" % (
        t0, ", ".join("⟨%s, %s, %s⟩" % (aff(q[0]), aff(q[1]), aff(q[2])) for q in sq),
        aff(h[0]), aff(h[1]), aff(h[2]), i, f.numerator, f.denominator, e, per, m)

# ---------------------------------------------------------------- explicit cases and exceptions
def euclid_tiles(W, H):
    x0 = y0 = 0; out = []
    while W and H:
        if W <= H:
            out += [(x0, y0 + t * W, W) for t in range(H // W)]; y0 += (H // W) * W; H %= W
        else:
            out += [(x0 + t * H, y0, H) for t in range(W // H)]; x0 += (W // H) * H; W %= H
    return out

def is_tiling(W, H, sq):
    if any(s <= 0 or x < 0 or y < 0 or x + s > W or y + s > H for x, y, s in sq): return False
    return sum(s * s for _, _, s in sq) == W * H and all(
        p[0] + p[2] <= q[0] or q[0] + q[2] <= p[0] or p[1] + p[2] <= q[1] or q[1] + q[2] <= p[1]
        for k, p in enumerate(sq) for q in sq[:k])

def tiling(N, j, chain):
    if chain[0] == "-": return euclid_tiles(N, N + j)
    gid, e = map(int, chain[0].split(":"))
    if gid < 0:
        return [(e * x, e * y, e * s) for x, y, s in tiling(N // e, j // e, chain[1:])]
    _, rooms, _ = INST[j, N % Q, gid]; t = N // Q; hole = G[gid]["hole"]
    rooms = [tuple(A + B * t for A, B in rm) for rm in rooms]; hx, hy, w, h = rooms[hole]
    return [rm[:3] for x, rm in enumerate(rooms) if x != hole] + \
           [(hx + e * x, hy + e * y, e * s) for x, y, s in tiling(w // e, (h - w) // e, chain[1:])]

def encode(N, sq):                        # digits x, y, side, x, y, side, ... in base N + 5
    b = N + 5; c = 0
    for x, y, s in reversed(sq): c = ((c * b + s) * b + y) * b + x
    return c

def explicit_cases():
    """items[j, r]: explicit cases of the state; exc[j]: exceptions. The margin 0.0006 covers the rounding of log2."""
    text = ["%d %d %r\n" % (Q, J, CN / CD)]
    for key in KEYS:
        own = (ST[key]["g"], ST[key]["e"]); mv = MOVES[key]
        text.append("%r %d\n" % (PHI[key] / D, len(mv)))
        text += ["%d %d %d %d %d %d %d\n" % (mv[ge] + ge) for ge in [own] + [ge for ge in mv if ge != own]]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp); (tmp / "moves.txt").write_text("".join(text))
        subprocess.run(["cc", "-O2", "-o", tmp / "exceptions", ROOT / "scripts" / "exceptions.c", "-lm"], check=True)
        lines = subprocess.run([tmp / "exceptions", tmp / "moves.txt", "%f" % (CST / D - 0.0006)],
                               check=True, capture_output=True, text=True).stdout.splitlines()
    items = {key: [] for key in KEYS}; exc = {j: [] for j in range(1, J + 1)}
    for line in lines:
        ty, N, j, k, *chain = line.split(); N, j, k = int(N), int(j), int(k)
        sq = tiling(N, j, chain); m = mlog(N); item = (N, k, m, encode(N, sq))
        assert len(sq) == k and is_tiling(N, N + j, sq)
        if ty == "X":
            assert ineq(k, CH, 0, m) and ineq(2 * k + 2, CF, 0, 2 * (K + m))
            exc[j].append(item); items[j, N % Q].append((N, 0, 0, 0))
        else:
            assert ineq(k, PHI[j, N % Q] + CST, 0, m)
            items[j, N % Q].append(item)
    return items, exc

# ---------------------------------------------------------------- output
HEAD = "/- Generated by `scripts/generate_data.py`: do not edit by hand. -/\nmodule\n\n"
OPEN = "@[expose] public section\n\n"
OPTS = "set_option maxRecDepth 100000\nset_option exponentiation.threshold 100000\n\n"
def write(name, text):
    (OUT / (name + ".lean")).write_text(HEAD + text)

def main():
    items, exc = explicit_cases()
    OUT.mkdir(parents=True, exist_ok=True)
    for old in OUT.glob("*.lean"): old.unlink()
    rows = lambda f: ",\n".join("  [" + ", ".join(map(str, f(j))) + "]" for j in range(1, J + 1))
    write("Tables", OPEN + """namespace Perkins

/-- The potential multiplied by `10 ^ 6`: row `j - 1`, column `N mod 576`. -/
def phiTable : List (List Nat) := [
%s]

/-- `phi j r = 10 ^ 6 · Φ(j, r)`. -/
def phi (j r : Nat) : Nat := (phiTable.getD (j - 1) []).getD r 0

/-- Exceptional cases: row `j - 1`, the `N` for which the bound of the induction is not claimed. -/
def excTable : List (List Nat) := [
%s]

/-- The exceptional `N` for the gap `j`. -/
def exc (j : Nat) : List Nat := excTable.getD (j - 1) []

end Perkins
""" % (rows(lambda j: [PHI[j, r] for r in range(Q)]), rows(lambda j: [it[0] for it in exc[j]])))
    top = "public import Perkins.Certificate\n\n" + OPEN + OPTS + "namespace Perkins\n\n"
    write("Exceptions", top + "".join(
        "def excTilings%d : List Item := [\n%s]\n\ntheorem excTilings%d_ok : excRowOK %d (exc %d) excTilings%d = true := by decide +kernel\n\n"
        % (j, ",\n".join("  ⟨%d, %d, %d, %d⟩" % it for it in exc[j]), j, j, j, j) for j in range(1, J + 1)) + "end Perkins\n")
    names = []
    for j in range(1, J + 1):
        for lo in range(0, Q, CHUNK):
            names.append("States%d_%03d" % (j, lo))
            body = ",\n".join("  ([%s],\n    %s)" % (",\n    ".join("⟨%d, %d, %d, %d⟩" % it for it in items[j, r]), lean_move(j, r))
                              for r in range(lo, min(Q, lo + CHUNK)))
            write(names[-1], top + "def states%d_%d : List (List Item × Move) := [\n%s]\n\n"
                  "theorem states%d_%d_ok : statesOK %d %d states%d_%d = true := by decide +kernel\n\nend Perkins\n"
                  % (j, lo, body, j, lo, j, lo, j, lo))
    # assembly
    out = "".join("public import Perkins.Data.%s\n" % n for n in names) + "\n" + OPEN + "namespace Perkins\n\n"
    for j in range(1, J + 1):
        out += "theorem states%d_exist (r : ℕ) (hr : r < Q) : ∃ it mv, stateOK %d r it mv = true := by\n" \
               "  simp only [Q] at hr\n" % (j, j)
        for lo in range(0, Q, CHUNK):
            out += "  by_cases h_%d : r < %d\n  · exact statesOK_spec states%d_%d_ok r (by omega) " \
                   "(lt_of_lt_of_eq h_%d (by decide +kernel))\n" % (lo, min(Q, lo + CHUNK), j, lo, lo)
        out += "  omega\n\n"
    write("All", out + "end Perkins\n")
    n_exc = sum(map(len, exc.values())); every = [it for v in items.values() for it in v]
    print("max phi = %d; files: %d; explicit tilings: %d, of which exceptions: %d; squares: %d; largest N: %d" % (
        max(PHI.values()), len(names) + 3, len(every), n_exc,
        sum(it[1] for it in every) + sum(it[1] for v in exc.values() for it in v), max(it[0] for it in every)))

main()
