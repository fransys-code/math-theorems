"""Lemma P of NOTE.md (comparison of sine products): EXACT verification (Fractions) of the margins, and dense
numerical check of the 8 'near/far' inequalities of family B (Theorem B) on (0, pi/48].
Lemma P: 0 < x <= pi/48, integers a_r, b_r <= 15, pairing a_r <-> b_r.
  prod s(a_r) / prod s(b_r) >= (prod a / prod b) * prod_{a_r > b_r} (1 - a_r^2 * pi^2/(6*48^2)),
  and pi^2 < 10.  It suffices that the right-hand side (with 10 in place of pi^2) be > 1."""
from fractions import Fraction as Fr
from math import prod
import mpmath as mp
mp.mp.dps = 40
# (name, larger (LHS), smaller (RHS)): we want prod s(LHS) > prod s(RHS)
INEQ = [
 ("N1 rho(1,2)  <= rho(6,1)",  [5, 8],        [2, 13]),
 ("N2 rho'(1,2) <= rho'(6,1)", [6, 6, 9],     [2, 7, 14]),
 ("F1 rho(1,4)  >= rho(7,1)",  [4, 6, 14],    [3, 7, 8]),
 ("F2 rho(2,3)  >= rho(7,1)",  [2, 3, 6, 14], [1, 4, 7, 9]),
 ("F3 rho'(2,3) >= rho'(7,1)", [2, 3, 15],    [1, 5, 10]),
 ("F4 rho(3,2)  >= rho(7,1)",  [2, 3, 6, 14], [1, 5, 7, 10]),
 ("F5 rho'(3,2) >= rho'(7,1)", [2, 3, 15],    [1, 6, 11]),
 ("F0 rho'(1,4) >= rho'(7,1)", [15],          [9]),
]
allok = True
for name, A, B in INEQ:
    A2, B2 = sorted(A), sorted(B)
    bound = Fr(prod(A2), prod(B2))
    for a, b in zip(A2, B2):
        if a > b:
            bound *= 1 - Fr(10 * a * a, 6 * 48 * 48)
    ok = bound > 1
    # dense numerical check on (0, pi/48]
    mn = min(mp.fprod([mp.sin(a * t) for a in A]) / mp.fprod([mp.sin(b * t) for b in B])
             for t in [mp.pi / 48 * q / 2000 for q in range(1, 2001)])
    allok &= ok and mn > 1
    print(f"{name:28s} pairs={list(zip(A2,B2))} exact bound={float(bound):.4f} {'OK' if ok else 'FAIL'}  numerical min={float(mn):.4f}")
# consistency: each inequality is indeed the reduced form of the ratio comparison
def rho(k, i, j, t):
    s = lambda u: mp.sin(u * t)
    return s(i) * s(j) / (s(k + i) * s(k - j))
t = mp.pi / 61
pairs = {"N1": (7, (1, 2), (6, 1), -1), "N2": (8, (1, 2), (6, 1), -1), "F1": (7, (1, 4), (7, 1), 1),
         "F2": (7, (2, 3), (7, 1), 1), "F3": (8, (2, 3), (7, 1), 1), "F4": (7, (3, 2), (7, 1), 1),
         "F5": (8, (3, 2), (7, 1), 1), "F0": (8, (1, 4), (7, 1), 1)}
for name, A, B in INEQ:
    k, c, e, sg = pairs[name[:2]]
    lhs = sg * (rho(k, *c, t) - rho(k, *e, t))
    red = mp.fprod([mp.sin(a * t) for a in A]) - mp.fprod([mp.sin(b * t) for b in B])
    same = (lhs > 0) == (red > 0)
    allok &= same
    print(f"  {name[:2]} ratio-difference sign={mp.sign(lhs)}  reduced form sign={mp.sign(red)} {'consistent' if same else 'INCONSISTENT'}")
print("ALL OK" if allok else "SOME FAIL")
