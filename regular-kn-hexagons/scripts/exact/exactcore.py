"""CERTIFIED sign-decision kernel for the regular drawing of K_n.

Used by certify_face.py (Theorem C+) and enumerate_faces.py (Theorem C-) of NOTE.md.

Representation.  P_k = (cos 2πk/n, sin 2πk/n).  We work in doubled homogeneous
coordinates: P_k ~ (X, Y, W) = (2cos, 2sin, 2).  Line (A,B): l = A x B (cross product).
Intersection point of two lines: l1 x l2.  Every quantity whose sign we need is an
integer-coefficient POLYNOMIAL in the X_k, Y_k (no division).

Two "backends" evaluate the same expression:
  * IVBackend(n, p): fixed-point interval arithmetic (integers, scale 2^-p),
    outward-directed rounding at every product -> rigorous enclosure.
    cos/sin are enclosed by Taylor series with Lagrange remainder, π by Machin's formula
    (alternating series, remainder <= first omitted term).  No floating-point function.
  * ExactBackend(n): the ring Z[x]/(x^M - 1), M = lcm(n, 4), x -> ζ_M = exp(2iπ/M).
    2cos(2πk/n) = ζ^{k'} + ζ^{-k'},  2sin(2πk/n) = ζ^{3M/4}(ζ^{k'} - ζ^{-k'}),  k' = kM/n.
    EXACT zero test: reduction modulo Φ_M (minimal polynomial of ζ_M), exact integers.

sign(expr): interval at p bits; if it excludes 0 -> sign is certain.  Otherwise exact test:
zero -> 0; nonzero -> double p until 0 is excluded (terminates since the value is nonzero).
"""
from math import gcd
from functools import lru_cache

# ---------------------------------------------------------------- fixed-point intervals

class IV:
    """Interval [lo, hi] * 2^-p, lo <= hi integers.  Outward rounding."""
    __slots__ = ("lo", "hi", "p")

    def __init__(self, lo, hi, p):
        assert lo <= hi
        self.lo, self.hi, self.p = lo, hi, p

    @staticmethod
    def const(c, p):
        return IV(c << p, c << p, p)

    def __add__(self, o):
        if isinstance(o, int):
            o = IV.const(o, self.p)
        assert o.p == self.p
        return IV(self.lo + o.lo, self.hi + o.hi, self.p)

    __radd__ = __add__

    def __neg__(self):
        return IV(-self.hi, -self.lo, self.p)

    def __sub__(self, o):
        if isinstance(o, int):
            o = IV.const(o, self.p)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        p = self.p
        if isinstance(o, int):
            a, b = self.lo * o, self.hi * o
            return IV(min(a, b), max(a, b), p)
        assert o.p == p
        c = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        lo, hi = min(c), max(c)
        return IV(lo >> p, -((-hi) >> p), p)          # floor / ceil

    __rmul__ = __mul__

    def div_int(self, d):
        assert d > 0
        return IV(self.lo // d, -((-self.hi) // d), self.p)

    def to_prec(self, q):
        """Rescale to q <= p bits, outward rounding."""
        s = self.p - q
        assert s >= 0
        return IV(self.lo >> s, -((-self.hi) >> s), q)

    def sign(self):
        if self.lo > 0:
            return 1
        if self.hi < 0:
            return -1
        return None

    def mid(self):
        return (self.lo + self.hi) / 2 / 2 ** self.p


def _atan_inv(m, q):
    """atan(1/m) enclosed at q bits (decreasing alternating series)."""
    acc = IV(0, 0, q)
    j = 0
    while True:
        den = (2 * j + 1) * m ** (2 * j + 1)
        num = 1 << q
        t = IV(num // den, -((-num) // den), q)
        if t.hi <= 1:                     # omitted term <= 1 unit: add it as error
            return acc + IV(-1, 1, q)
        acc = acc + t if j % 2 == 0 else acc - t
        j += 1


@lru_cache(maxsize=None)
def pi_iv(q):
    return _atan_inv(5, q) * 16 - _atan_inv(239, q) * 4


def _cos_sin_theta(th):
    """cos, sin of an interval th ⊂ [0, 3.2] (Taylor + Lagrange remainder)."""
    q = th.p
    assert th.lo >= 0
    t2 = th * th
    # cos
    term, c, j = IV.const(1, q), IV(0, 0, q), 0
    while True:
        if term.hi <= 1 and j > 2:
            c = c + IV(-term.hi, term.hi, q)
            break
        c = c + term if j % 2 == 0 else c - term
        j += 1
        term = (term * t2).div_int((2 * j - 1) * (2 * j))
    term, s, j = th, IV(0, 0, q), 0
    while True:
        if term.hi <= 1 and j > 2:
            s = s + IV(-term.hi, term.hi, q)
            break
        s = s + term if j % 2 == 0 else s - term
        j += 1
        term = (term * t2).div_int((2 * j) * (2 * j + 1))
    return c, s


@lru_cache(maxsize=None)
def trig_table(n, p):
    """[(2cos(2πk/n), 2sin(2πk/n)) as IV at p bits] for k = 0..n-1."""
    q = p + 64
    pi = pi_iv(q)
    out = []
    for k in range(n):
        kk = k % n
        neg = False
        if 2 * kk > n:                    # angle in (π, 2π): symmetry
            kk, neg = n - kk, True
        th = (pi * (2 * kk)).div_int(n)   # in [0, π]
        c, s = _cos_sin_theta(th)
        if neg:
            s = -s
        out.append(((c * 2).to_prec(p), (s * 2).to_prec(p)))
    return out


class IVBackend:
    def __init__(self, n, p):
        self.n, self.p = n, p
        self.t = trig_table(n, p)

    def pt(self, k):
        x, y = self.t[k % self.n]
        return (x, y, IV.const(2, self.p))

    def const(self, c):
        return IV.const(c, self.p)


# ---------------------------------------------------------------- exact arithmetic

def _polydivmod_int(a, b):
    """a, b: lists of integer coefficients (increasing degree), b monic. Returns (quotient, remainder)."""
    a = a[:]
    db = len(b) - 1
    assert b[-1] == 1
    qd = [0] * max(0, len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        c = a[i]
        if c:
            qd[i - db] = c
            for j in range(db + 1):
                a[i - db + j] -= c * b[j]
    r = a[:db]
    return qd, r


@lru_cache(maxsize=None)
def cyclotomic(m):
    """Φ_m, integer coefficients, increasing degree (recursive computation x^m - 1 = Π_{d|m} Φ_d)."""
    p = [-1] + [0] * (m - 1) + [1]
    for d in range(1, m):
        if m % d == 0:
            p, r = _polydivmod_int(p, list(cyclotomic(d)))
            assert not any(r)
    return tuple(p)


class GR:
    """Element of Z[x]/(x^M - 1), stored as a dict exponent -> integer."""
    __slots__ = ("c", "M")

    def __init__(self, c, M):
        self.c, self.M = {k: v for k, v in c.items() if v}, M

    def __add__(self, o):
        if isinstance(o, int):
            o = GR({0: o}, self.M)
        d = dict(self.c)
        for k, v in o.c.items():
            d[k] = d.get(k, 0) + v
        return GR(d, self.M)

    __radd__ = __add__

    def __neg__(self):
        return GR({k: -v for k, v in self.c.items()}, self.M)

    def __sub__(self, o):
        if isinstance(o, int):
            o = GR({0: o}, self.M)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        M = self.M
        if isinstance(o, int):
            return GR({k: v * o for k, v in self.c.items()}, M)
        d = {}
        for k1, v1 in self.c.items():
            for k2, v2 in o.c.items():
                k = (k1 + k2) % M
                d[k] = d.get(k, 0) + v1 * v2
        return GR(d, M)

    __rmul__ = __mul__

    def is_zero(self):
        a = [0] * self.M
        for k, v in self.c.items():
            a[k] += v
        phi = list(cyclotomic(self.M))
        if len(a) < len(phi):
            return not any(a)
        _, r = _polydivmod_int(a, phi)
        return not any(r)


class ExactBackend:
    def __init__(self, n):
        self.n = n
        self.M = n * 4 // gcd(n, 4)

    def pt(self, k):
        M, n = self.M, self.n
        kp = (k % n) * (M // n)
        r = 3 * M // 4
        X = GR({kp % M: 1}, M) + GR({(-kp) % M: 1}, M)
        Y = GR({(kp + r) % M: 1}, M) - GR({(-kp + r) % M: 1}, M)
        return (X, Y, GR({0: 2}, M))

    def const(self, c):
        return GR({0: c}, self.M)


# ---------------------------------------------------------------- homogeneous geometry

def cross3(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot3(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def det3(a, b, c):
    return dot3(a, cross3(b, c))


def line(B, ch):
    a, b = ch
    return cross3(B.pt(a), B.pt(b))


def meet(B, c1, c2):
    return cross3(line(B, c1), line(B, c2))


# ---------------------------------------------------------------- certified sign

STATS = {"iv": 0, "exact_zero": 0, "exact_nonzero": 0, "max_p": 0}


class Signer:
    """Decides sign(expr) where expr(B) is a polynomial evaluated in a backend B."""

    def __init__(self, n, p0=160):
        self.n, self.p0 = n, p0
        self.ivb = {}
        self.exb = None

    def iv(self, p):
        if p not in self.ivb:
            self.ivb[p] = IVBackend(self.n, p)
        return self.ivb[p]

    def sign(self, expr):
        p = self.p0
        v = expr(self.iv(p))
        s = v.sign()
        if s is not None:
            STATS["iv"] += 1
            return s
        if self.exb is None:
            self.exb = ExactBackend(self.n)
        if expr(self.exb).is_zero():
            STATS["exact_zero"] += 1
            return 0
        STATS["exact_nonzero"] += 1
        while True:
            p *= 2
            if p > 1 << 16:
                raise RuntimeError("insufficient precision (should not happen)")
            STATS["max_p"] = max(STATS["max_p"], p)
            s = expr(self.iv(p)).sign()
            if s is not None:
                return s


def interleave(c, d, n):
    """Chords c=(a,b), d=(e,f) (distinct endpoints) cross in the interior iff
    their endpoints alternate on the circle."""
    a, b = sorted(x % n for x in c)
    e, f = (x % n for x in d)
    if len({a, b, e, f}) < 4:
        return False
    return (a < e < b) != (a < f < b)


def common_endpoint(c, d, n):
    s = {x % n for x in c} & {x % n for x in d}
    return s.pop() if len(s) == 1 else None
