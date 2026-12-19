"""Génère `PerkinsV4/Data/*.lean` à partir d'un certificat en arbre de résidus (cert_X.txt et cert_X.rooms.txt).

Rien ici n'est dans la base de confiance : le noyau de Lean revérifie tout (`motifOK`, `feuilleOK`, `memesCles`…).
Usage : python3 -I scripts/gen_certificat.py CERT.txt ROOMS.txt cn cd [DOSSIER_SORTIE]
        (c = cn/cd est la pente pour h ; celle de f est 2c)
"""
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import lcm, gcd, log2
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT, ROOMS, CN, CD = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
OUT = Path(sys.argv[5]) if len(sys.argv) > 5 else ROOT / "PerkinsV4" / "Data"
D, J = 10**9, 4                          # dénominateur des potentiels, nombre d'écarts
NMOT, NARB = 240, 6000                   # motifs, et feuilles d'arbre, par fichier
NFEU, NLOT = 300, 4                      # feuilles par liste (au-delà, l'élaboration explose), listes par fichier
sys.setrecursionlimit(100000)

# ---------------------------------------------------------------- lecture
LEAF = {}                                # (j, m, r) -> (phi, t, e, k)
for l in Path(CERT).read_text().splitlines()[1:]:
    v = l.split()
    if not v: continue
    assert v[4] != "X", "feuille infinie : non prise en charge"
    phi = F(v[3]) * D
    assert phi.denominator == 1 and phi >= 0
    LEAF[tuple(map(int, v[:3]))] = (int(phi), int(v[4]), int(v[5]), int(v[6]))
USED = {v[1] for v in LEAF.values()} - {-1}
G = {}                                   # t -> (a, bs, k, trou, pièces)
for l in Path(ROOMS).read_text().splitlines():
    v = list(map(int, l.split()))
    if v[0] in USED:
        q = [F(v[7 + 2 * u], v[8 + 2 * u]) for u in range((len(v) - 7) // 2)]
        G[v[0]] = (F(v[1], v[2]), F(v[3], v[4]), v[5], v[6],
                   [[(q[8 * p + 2 * s], q[8 * p + 2 * s + 1]) for s in range(4)] for p in range(v[5] + 1)])
assert set(G) == USED
ceil = lambda x: -(-x.numerator // x.denominator)
def integer(v):
    v = F(v); assert v.denominator == 1 and v >= 0, v
    return int(v)

# ---------------------------------------------------------------- arbres
def arbre(j, m, r, ls):
    """Arbre des feuilles `ls` de l'écart j, toutes incluses dans r mod m."""
    if len(ls) == 1 and ls[0][0] == m:
        assert ls[0][1] == r; return (m, r)
    g = gcd(*[mm // m for mm, _ in ls]); q = next(p for p in range(2, 100) if g % p == 0)
    ch = [[] for _ in range(q)]
    for mm, rr in ls: ch[(rr - r) // m % q].append((mm, rr))
    return [arbre(j, m * q, r + m * x, c) for x, c in enumerate(ch)]
TREE = {j: arbre(j, 1, 0, [(m, r) for (jj, m, r) in LEAF if jj == j]) for j in range(1, J + 1)}
def flat(t): return [t] if isinstance(t, tuple) else [x for c in t for x in flat(c)]
def phimax(j, t): return LEAF[(j,) + t][0] if isinstance(t, tuple) else max(phimax(j, c) for c in t)
SUB = []                                 # sous-arbres nommés : (nom, nombre de feuilles, texte)
def tlean(j, t, top=True):
    """Texte Lean de l'arbre ; les sous-arbres d'au plus NARB feuilles deviennent des constantes `a0, a1, …`."""
    if isinstance(t, tuple): return ".feuille %d" % LEAF[(j,) + t][0]
    n = len(flat(t)); cut = top and n <= NARB; s = ".nil"
    for c in reversed(t): s = ".cons (%s) (%s)" % (tlean(j, c, top and not cut), s)
    s = ".noeud %d %d (%s)" % (len(t), phimax(j, t), s)
    if not cut: return s
    SUB.append(("a%d" % len(SUB), n, s)); return SUB[-1][0]
PARMOD = {j: {} for j in range(1, J + 1)}           # j -> m -> [(r, phi)]
for (j, m, r), v in LEAF.items(): PARMOD[j].setdefault(m, []).append((r, v[0]))
@lru_cache(None)
def table(j, m, g):
    """Plus grand potentiel des feuilles (j, m, r), selon r mod g."""
    t = {}
    for r, phi in PARMOD[j][m]: t[r % g] = max(phi, t.get(r % g, 0))
    return t
def worst(j, x, d):
    return max(t[x % g] for m in PARMOD[j] for g in [gcd(m, d)] for t in [table(j, m, g)] if x % g in t)

# ---------------------------------------------------------------- géométrie des motifs
add = lambda p, q: (p[0] + q[0], p[1] + q[1])
def need(p, q):
    """Plus petit entier T >= 1 tel que p(T+u) <= q(T+u) coefficient par coefficient, ou None. Forme : (cste, pente)."""
    if p[1] > q[1]: return None
    if p[1] == q[1]: return 1 if p[0] <= q[0] else None
    return max(1, ceil((p[0] - q[0]) / (q[1] - p[1])))
@lru_cache(None)
def seuil(t, j):
    a, bs, k, h, rooms = G[t]; i = a * j; assert i.denominator == 1
    R = [[(c[1] * i, c[0]) for c in rm] for rm in rooms]; W, H = (bs * i, a), (bs * i + j, a); T = 1
    for rm in R:
        T = max([T, need(add(rm[0], rm[2]), W), need(add(rm[1], rm[3]), H)] + [need((F(0), F(0)), c) for c in rm])
        while rm[2][0] + rm[2][1] * T <= 0: T += 1
    for x, p in enumerate(R):
        for q in R[:x]:
            T = max(T, min(v for v in (need(add(p[0], p[2]), q[0]), need(add(q[0], q[2]), p[0]),
                                       need(add(p[1], p[3]), q[1]), need(add(q[1], q[3]), p[1])) if v is not None))
    return T

# ---------------------------------------------------------------- pavages explicites des petits cas
def euclide(W, H):
    x0 = y0 = 0; out = []
    while W and H:
        if W <= H: out += [(x0, y0 + t * W, W) for t in range(H // W)]; y0 += (H // W) * W; H %= W
        else: out += [(x0 + t * H, y0, H) for t in range(W // H)]; x0 += (W // H) * H; W %= H
    return out
VALID = {j: [t for t in G if (G[t][0] * j).denominator == 1] for j in range(1, J + 1)}
@lru_cache(None)
def best(N, j):
    """Meilleur pavage connu de N x (N+j) : Euclide, homothétie, ou motif suivi de son trou."""
    b = euclide(N, N + j)
    for e in range(2, j + 1):
        if j % e == 0 and N % e == 0: b = min(b, [(e * x, e * y, e * s) for x, y, s in best(N // e, j // e)], key=len)
    for t in VALID[j]:
        a, bs, k, h, rooms = G[t]; i = int(a * j); n = (N - bs * i) / a
        if n.denominator != 1 or n < seuil(t, j) or k >= len(b): continue
        R = [[p * n + q * i for p, q in rm] for rm in rooms]
        if any(c.denominator != 1 for rm in R for c in rm): continue
        n = int(n); tr = euclide(n, n + i)
        for e in range(1, i + 1):
            if i % e == 0 and n % e == 0 and i // e <= J:
                tr = min(tr, [(e * x, e * y, e * s) for x, y, s in best(n // e, i // e)], key=len)
        if k + len(tr) < len(b):
            hx, hy, w, _ = map(int, R[h])
            if w != n: tr = [(y, x, s) for x, y, s in tr]
            b = [tuple(map(int, rm[:3])) for x, rm in enumerate(R) if x != h] + [(hx + x, hy + y, s) for x, y, s in tr]
    return b
def encode(b, sq):
    c = 0
    for x, y, s in reversed(sq): c = ((c * b + s) * b + y) * b + x
    return c

# ---------------------------------------------------------------- logarithmes : p/q <= log2(a/b), q minimal utile
def mlog(a, b, q):
    p = (a ** q // b ** q).bit_length() - 1
    assert 2 ** p * b ** q <= a ** q
    return p
def approx(a, b, ok):
    q = next(q for q in range(1, 10**6) if ok(mlog(a, b, q), q))
    return mlog(a, b, q), q

# ---------------------------------------------------------------- coups
MOT, MTXT = {}, []                       # (t, j) -> rang ; texte Lean
aff = lambda p: "⟨%d, %d⟩" % p
def motif(t, j):
    if (t, j) in MOT: return MOT[t, j][1:]
    a, bs, k, h, rooms = G[t]; i = integer(a * j); T = seuil(t, j)
    z = lcm(*[x.denominator for rm in rooms for p, q in rm for x in (p, q * i)], a.denominator, (bs * i).denominator)
    sc = lambda p, q: (integer(z * (p * T + q * i)), integer(z * p))
    R = [[sc(*c) for c in rm] for rm in rooms]; W = sc(a, bs)
    sw = rooms[h][2:] == [(1, 1), (1, 0)]
    assert sw or rooms[h][2:] == [(1, 0), (1, 1)]
    sq = [rm for x, rm in enumerate(R) if x != h]; assert all(rm[2] == rm[3] for rm in sq)
    MOT[t, j] = (len(MTXT), z, W, T, i)
    MTXT.append("⟨%d, %d, %d, %s, %d, %s, %s, %s,\n    [%s]⟩" % (z, j, i, "true" if sw else "false", T, aff(W),
        aff(R[h][0]), aff(R[h][1]), ", ".join("⟨%s, %s, %s⟩" % tuple(map(aff, rm[:3])) for rm in sq)))
    return MOT[t, j][1:]

PREP = {}; CMIN = 0.0
for j in TREE:
    for m, r in flat(TREE[j]):
        phi, t, e, k = LEAF[j, m, r]
        if t < 0:
            assert j % e == m % e == r % e == 0; w0 = worst(j // e, r // e, m // e); a, b, s1 = e, 1, 0
        else:
            z, W, T, i = motif(t, j); assert k == G[t][2] and i % e == 0 and i // e <= J
            s1 = max(0, ceil(F(F(W[0], z) - r) / m)); u1 = integer(F(z * (r + m * s1) - W[0], W[1]))
            du = integer(F(z * m, W[1])); assert (T + u1) % e == du % e == 0
            w0 = worst(i // e, (T + u1) // e, du // e); a, b = W[1] * e, z
            for s in range(s1):
                N = r + m * s
                if N: CMIN = max(CMIN, len(best(N, j)) - CN / CD * log2(N) - phi / D)
        ok = lambda p, q: CD * q * (D * k + w0) <= CN * D * p + CD * q * phi
        p, q = approx(a, b, ok); w = (CN * D * p + CD * q * phi) // (CD * q) - D * k
        PREP[j, m, r] = (s1, ".homot %d %d %d %d" % (e, p, q, w) if t < 0 else
                         ".motif m%d %d %d %d %d %d %d" % (MOT[t, j][0], u1, du, e, p, q, w))
M = max(v[0] for v in LEAF.values())
CF = ceil((2 + 2 * (F(M, D) + F(CMIN + 1e-12)) - F(2 * CN, CD)) * 10**6)          # constante de f, x 10^6
CST = int((F(CF, 10**6) - 2 + F(2 * CN, CD)) / 2 * D) - M

def cas(j, phi, N):
    if N == 0: return "⟨0, 0, 0, 0⟩"
    sq = best(N, j); k = len(sq)
    if N == 1: p, q = 0, 1; assert D * k <= phi + CST
    else: p, q = approx(N, 1, lambda p, q: CD * q * D * k <= CN * D * p + CD * q * (phi + CST))
    return "⟨%d, %d, %d, %d⟩" % (k, p, q, encode(N + j + 1, sq))

# ---------------------------------------------------------------- écriture
HEAD = "/- Fichier engendré par `scripts/gen_certificat.py` : ne pas modifier à la main. -/\n"
OPTS = "set_option maxRecDepth 100000\nset_option exponentiation.threshold 1000000\n\nnamespace Perkins.Cert\n\n"
def write(name, text): (OUT / (name + ".lean")).write_text(HEAD + text + "\nend Perkins.Cert\n")
OUT.mkdir(parents=True, exist_ok=True)
for old in OUT.glob("*.lean"): old.unlink()

js = range(1, J + 1)
ATXT = {j: tlean(j, TREE[j]) for j in js}
lots = [[]]
for x in SUB:
    if lots[-1] and sum(y[1] for y in lots[-1]) + x[1] > NARB: lots.append([])
    lots[-1].append(x)
for u, lot in enumerate(lots):
    write("Branches%03d" % u, "import PerkinsV4.Verif\n\n" + OPTS
          + "\n".join("def %s : Arbre := %s\n" % (nm, tx) for nm, _, tx in lot))
write("Arbres", "".join("import PerkinsV4.Data.Branches%03d\n" % u for u in range(len(lots))) + "\n" + OPTS
      + "".join("def arbre%d : Arbre := %s\n\n" % (j, ATXT[j]) for j in js)
      + "/-- Le certificat : pente `%d/%d` pour `h`, potentiels et constante multipliés par `10 ^ 9`. -/\n" % (CN, CD)
      + "def P : Params := ⟨%d, %d, %d, %d, %d, [%s], by decide, by decide⟩\n\n" % (
          CN, CD, D, J, CST, ", ".join("arbre%d" % j for j in js))
      + "/-- Majorant des potentiels. -/\ndef phiMax : ℕ := %d\n\n" % M
      + "".join("theorem wf%d : (P.arbre %d).wf 0 = true := by decide +kernel\n" % (j, j) for j in js)
      + "".join("theorem max%d : (P.arbre %d).maj phiMax 0 1 1 0 0 = true := by decide +kernel\n" % (j, j) for j in js))
mods = []
for x in range(0, len(MTXT), NMOT):
    mods.append("Motifs%03d" % (x // NMOT))
    write(mods[-1], "import PerkinsV4.Verif\n\n" + OPTS + "\n".join(
        "def m%d : MotifV := ⟨%s, by decide +kernel⟩\n" % (y, MTXT[y]) for y in range(x, min(x + NMOT, len(MTXT)))))
ncas = 0; ch = {}; blocs = []            # blocs : (nom, motifs utilisés, texte)
for j in js:
    fl = flat(TREE[j]); ch[j] = []
    for x in range(0, len(fl), NFEU):
        nm = "f%d_%03d" % (j, x // NFEU); ch[j].append(nm); rows = []; used = set()
        for m, r in fl[x:x + NFEU]:
            phi = LEAF[j, m, r][0]; s1, c = PREP[j, m, r]; ncas += s1
            if c.startswith(".motif"): used.add(int(c.split()[1][1:]) // NMOT)
            rows.append("  ⟨%d, %d, %d, [%s], %s⟩" % (m, r, phi, ", ".join(cas(j, phi, r + m * s) for s in range(s1)), c))
        blocs.append((nm, used, "def %s : List Feuille := [\n%s]\n\ntheorem %s_ok : %s.all (feuilleOK P %d) = true := by decide +kernel\n"
                      % (nm, ",\n".join(rows), nm, nm, j)))
fichiers = []
for x in range(0, len(blocs), NLOT):
    lot = blocs[x:x + NLOT]; fichiers.append("Feuilles%03d" % (x // NLOT))
    write(fichiers[-1], "import PerkinsV4.Data.Arbres\n"
          + "".join("import PerkinsV4.Data.Motifs%03d\n" % u for u in sorted(set().union(*[b[1] for b in lot])))
          + "\n" + OPTS + "\n".join(b[2] for b in lot))
txt = "".join("import PerkinsV4.Data.%s\n" % f for f in fichiers) + "\n" + OPTS
txt += """theorem tous_append {l l' : List Feuille} {p : Feuille → Bool} (h : l.all p = true) (h' : l'.all p = true) :
    (l ++ l').all p = true := by rw [List.all_append, h, h']; rfl

"""
for j in js:
    e = ch[j][-1]; pf = e + "_ok"
    for nm in reversed(ch[j][:-1]): e = "%s ++ (%s)" % (nm, e); pf = "tous_append %s_ok (%s)" % (nm, pf)
    txt += "def f%d : List Feuille := %s\n\ntheorem f%d_ok : f%d.all (feuilleOK P %d) = true :=\n  %s\n\n" % (j, e, j, j, j, pf)
    txt += "theorem f%d_cles : memesCles ((P.arbre %d).cles 1 0 0) f%d = true := by decide +kernel\n\n" % (j, j, j)
cases = lambda f: "\n".join("  · exact " + f(j) for j in js)
dis = " ∨ ".join("j = %d" % j for j in js); rf = " | ".join(["rfl"] * J)
txt += """/-- Le certificat est valide. -/
theorem valide : P.Valide := by
  intro j h1 hJ
  have hJ' : j ≤ %d := hJ
  have : %s := by omega
  rcases this with %s
%s

theorem phi_le (j : ℕ) (h1 : 1 ≤ j) (hJ : j ≤ P.J) : (P.arbre j).maj phiMax 0 1 1 0 0 = true := by
  have hJ' : j ≤ %d := hJ
  have : %s := by omega
  rcases this with %s
%s
""" % (J, dis, rf, cases(lambda j: "⟨wf%d, f%d, f%d_cles, List.all_eq_true.1 f%d_ok⟩" % (j, j, j, j)),
       J, dis, rf, cases(lambda j: "max%d" % j))
write("Tout", txt)
print("feuilles : %d ; motifs (t, j) : %d ; cas explicites : %d ; Cst = %d ; Phi max = %d" % (len(LEAF), len(MTXT), ncas, CST, M))
print("h : %s log2 n + %s = %.9f" % (F(CN, CD), F(M + CST, D), (M + CST) / D))
print("f : %s log2 N + %s = %.9f" % (F(2 * CN, CD), F(CF, 10**6), CF / 1e6))
