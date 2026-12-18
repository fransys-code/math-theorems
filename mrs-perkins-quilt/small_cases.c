/* Dynamic programme of PROOF.md, section 5.3: upper bounds B_j(N) for h(N, N+j), N < 576 M + 500, M = 40000, from
   Euclid's algorithm (N < 5000), divisions and tiles of the certificate. Prints, rounded up, the constant C of (*) for
   M <= N < 576 M + 500, and the largest values of (bound) - c log2 for f and h in the range computed.
   Usage: python3 list_moves.py > moves.txt; gcc -O2 -fopenmp small_cases.c -o small_cases -lm; ./small_cases moves.txt */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
typedef struct { int e, k, thr, n0, dn, i; } Move;
int main(int argc, char **argv) {
  const double c = 1.7512;
  const ll M = 40000, E = 576 * M + 500;
  FILE *f = argc > 1 ? fopen(argv[1], "r") : NULL;
  int Q, J, m;
  if (!f || fscanf(f, "%d%d%d", &Q, &J, &m) != 3) return 1;
  Move *mv = malloc(m * sizeof *mv);
  int *st = calloc(Q * J + 1, sizeof *st);
  double *phi = malloc(Q * J * sizeof *phi);
  for (int x = 0; x < m; x++) {            /* the moves are sorted by state */
    int s;
    Move *w = mv + x;
    if (fscanf(f, "%d%d%d%d%d%d%d", &s, &w->e, &w->k, &w->thr, &w->n0, &w->dn, &w->i) != 7) return 1;
    st[s + 1]++;
  }
  for (int s = 0; s < Q * J; s++) { st[s + 1] += st[s]; if (fscanf(f, "%lf", phi + s) != 1) return 1; }
  unsigned char *B = malloc(J * E);
  if (!B) return 1;
  /* a move from N leads to m <= N/a with a >= 3/2, so the values for lo <= N < 4 lo/3 are independent */
  for (ll lo = 1, hi; lo < E; lo = hi) {
    hi = lo < 2000 ? lo + 1 : lo * 4 / 3 < E ? lo * 4 / 3 : E;
#pragma omp parallel for schedule(static, 4096)
    for (ll N = lo; N < hi; N++)
      for (int j = 1; j <= J; j++) {
        int b = 255, s = (j - 1) * Q + N % Q;
        if (N < 5000) { ll x = N + j, y = N; b = 0; while (y) { b += x / y; ll t = x % y; x = y; y = t; } }
        for (int q = st[s]; q < st[s + 1]; q++) {
          const Move *w = mv + q;
          if (N < w->thr) continue;
          ll n = w->n0 + w->dn * (N / Q);
          int z = w->k + B[(w->i / w->e - 1) * E + n / w->e];
          if (z < b) b = z;
        }
        B[(j - 1) * E + N] = b > 255 ? 255 : b;
      }
  }
  double C = -1e9, dh = -1e9, df = -1e9; ll wf = 0;
  for (ll N = 1; N < E; N++)
    for (int j = 1; j <= J; j++) {
      double z = B[(j - 1) * E + N] - c * log2(N);
      if (z > dh) dh = z;
      if (N >= M && z - phi[(j - 1) * Q + N % Q] > C) C = z - phi[(j - 1) * Q + N % Q];
    }
  for (ll N = 3; N < 1152 * M; N++) {
    int i = N % 2 ? 1 : N % 4 ? 4 : 2;
    double z = 2 + 2 * B[(i - 1) * E + (N - i) / 2] - 2 * c * log2(N);
    if (z > df) { df = z; wf = N; }
  }
  printf("C = %.6f for %lld <= N < %lld\n", ceil(C * 1e6) / 1e6, M, E);
  printf("h(n, n+i) <= 1.7512 log2 n + %.4f for n < %lld\n", ceil(dh * 1e4) / 1e4, E);
  printf("f(N) <= 3.5024 log2 N + %.4f for 3 <= N < %lld (largest at N = %lld)\n", ceil(df * 1e4) / 1e4, 1152 * M, wf);
}
