# Statement to audit (no proof here)

Tilings use squares with positive integer sides, parallel to the axes. f(N) is the least number of squares that tile the N×N square
when the sides of the squares have greatest common divisor 1. G = 1 − 1/9 + 1/25 − 1/49 + … is Catalan's constant; π ln 2 / G ≈ 2.3774.

**Theorem.**
1. For every ε > 0 there are infinitely many N such that the N×N square has a tiling by integer squares, with no common factor, by at most
   (π ln 2 / G + ε) log₂ N squares.
2. lim inf f(N)/log₂ N ≤ π ln 2 / G as N → ∞, the lower limit being taken in [−∞, +∞].
3. For every n ≥ 2 there is N ≥ 2 such that the N×N square has a tiling by integer squares, with no common factor, by at most
   4n² + 2n(1.5623 log₂(n³+1) + 6.80033) + 2 squares, and ln N ≥ (4G/π)n² − (2 arsinh 1 + ln 2)n − n ln(2¹⁹n³).
