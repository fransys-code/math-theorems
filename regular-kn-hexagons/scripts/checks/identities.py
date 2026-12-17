"""Exact trigonometric identities used in NOTE.md (Lemma 2(c), Proposition S, Theorems A and B).
sympy, exact symbolic verification.  s(t) = sin(t x), c(t) = cos(t x)."""
import sympy as sp
x, k, i, j = sp.symbols('x k i j', real=True)
s = lambda t: sp.sin(t*x)
c = lambda t: sp.cos(t*x)
def z(e):  # exactly zero?
    return sp.simplify(sp.expand_trig(sp.expand(sp.fu(e)))) == 0 or sp.simplify(sp.expand(sp.expand_trig(e).rewrite(sp.exp))) == 0
checks = {
 # monotonicity (Lemma 2(c)): k, i, j symbolic
 "mono_i  s(i+1)s(k+i)-s(i)s(k+i+1) = s1 sk": sp.sin((i+1)*x)*sp.sin((k+i)*x)-sp.sin(i*x)*sp.sin((k+i+1)*x)-sp.sin(x)*sp.sin(k*x),
 "mono_j  s(j+1)s(k-j)-s(j)s(k-j-1) = s1 sk": sp.sin((j+1)*x)*sp.sin((k-j)*x)-sp.sin(j*x)*sp.sin((k-j-1)*x)-sp.sin(x)*sp.sin(k*x),
 # threshold (Proposition S)
 "thresh  s3 s7 s14 - s5 s6 s9 = s1 s3 s8 h": s(3)*s(7)*s(14)-s(5)*s(6)*s(9)-s(1)*s(3)*s(8)*(2*c(12)+2*c(10)-2*c(2)-1),
 # shape step of Theorem B: D3, D4; and E4 (Theorem A)
 "D3      s2^2 s9 s5 - s1 s3 s10 s6 = 4 s1^2 s2 s3 s5 s8": s(2)**2*s(9)*s(5)-s(1)*s(3)*s(10)*s(6)-4*s(1)**2*s(2)*s(3)*s(5)*s(8),
 "D4      s1 s10 s6 - s2^2 s15 = 4 s1 s2 s3 s5 s8": s(1)*s(10)*s(6)-s(2)**2*s(15)-4*s(1)*s(2)*s(3)*s(5)*s(8),
 "E4      s2^2 - s1 s3 = s1^2": s(2)**2-s(1)*s(3)-s(1)**2,
}
ok = True
for name, e in checks.items():
    r = sp.simplify(sp.expand(sp.expand_trig(e).rewrite(sp.exp)))
    print(("OK  " if r == 0 else "FAIL"), name)
    ok &= (r == 0)
# planted negative control: false identity (s9 instead of s8), must be rejected
neg = s(1)*s(10)*s(6)-s(2)**2*s(15)-4*s(1)*s(2)*s(3)*s(5)*s(9)
rneg = sp.simplify(sp.expand(sp.expand_trig(neg).rewrite(sp.exp)))
print("negative control (planted false identity) rejected:", rneg != 0)
ok &= (rneg != 0)
print("ALL OK" if ok else "SOME FAIL")
