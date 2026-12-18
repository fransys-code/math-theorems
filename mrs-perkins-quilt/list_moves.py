#!/usr/bin/env python3
"""Lists, from data/certificate.json, every admissible move of every state, for small_cases.c (PROOF.md, section 5.3).

A move of the state (j, r) is a division by e, or a tile of the certificate followed by a division by e, with all
coordinates integers for every N = r mod Q. The geometry of each tile is checked by verify_certificate.check_gadget.
Output: "Q J number_of_moves", one line "state e k threshold n0 dn i" per move, then one line per state with Phi.
For N = r + Q t the hole is n x (n+i) with n = n0 + dn t; the move is used only for N >= threshold.
Usage: python3 list_moves.py > moves.txt"""
import json
from fractions import Fraction as F
from math import ceil, gcd
from pathlib import Path
from verify_certificate import check_gadget

cert = json.load(open(Path(__file__).resolve().parent / "data" / "certificate.json"))
Q, J = cert["Q"], cert["J"]
tiles = []
for g in cert["gadgets"].values():
    for j in range(1, J + 1):
        if (F(g["a"]) * j).denominator != 1: continue
        try: tiles.append((j, g, check_gadget(g, j)))
        except AssertionError: pass
out = []
for j in range(1, J + 1):
    for r in range(Q):
        s = (j - 1) * Q + r
        for e in range(2, j + 1):
            if j % e == 0 and r % e == 0 and Q % e == 0: out.append((s, e, 0, 1, r, Q, j))
        for jj, g, ng in tiles:
            if jj != j: continue
            a, bs = F(g["a"]), F(g["bs"]); i = a * j
            n0, dn = (r - bs * i) / a, Q / a
            if n0.denominator != 1 or dn.denominator != 1: continue
            if any((F(c[0]) * n0 + F(c[1]) * i).denominator != 1 or (F(c[0]) * dn).denominator != 1
                   for room in g["rooms"] for c in room): continue
            d = gcd(gcd(int(n0), int(dn)), int(i))
            for e in range(1, d + 1):
                if d % e == 0 and i // e <= J:
                    out.append((s, e, g["k"], ceil(a * ng + bs * i), int(n0), int(dn), int(i)))
print(Q, J, len(out))
for m in out: print(*m)
phi = {(s["j"], s["r"]): F(s["phi"]) for s in cert["states"]}
for j in range(1, J + 1):
    for r in range(Q): print("%.10f" % float(phi[j, r]))
