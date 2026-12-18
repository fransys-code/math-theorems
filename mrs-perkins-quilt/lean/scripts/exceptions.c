/* exceptions moves.txt C: lists the pairs (N, j) that the moves of the certificate do not settle.
   For N = r + Q t, a move of the state (j, r) is defined for t >= t0 and leads to the pair (A + B t, i).
   The first move of each state is the one of the certificate. It settles (N, j) if t >= t0 and the pair it leads to
   is not exceptional. Otherwise (N, j) is of type E, with an explicit tiling, if the best order found is at most
   c log2 N + Phi + C, and exceptional (type X) if not. The best order is computed by dynamic programming over all the
   moves, and Euclid's algorithm for N < 5000.
   Output, one line per pair: type N j order, then the chain of moves g:e, ended by "-" (Euclid).
   Need not be trusted: generate_data.py and then the Lean kernel check every tiling. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
typedef struct { int t0, A, B, i, k, g, e; } Move;
#define MAXN 60000000LL
static int Q, J, *first;
static Move *mv;
static unsigned char *best, *exceptional;
#define AT(T, N, j) T[((j) - 1) * (MAXN + 1) + (N)]

static int euclid(ll N, int j) {
  ll x = N + j, y = N, s = 0;
  while (y) { s += x / y; ll t = x % y; x = y; y = t; }
  return s < 255 ? s : 255;
}
static int order(ll N, int j, int *arg) {
  int b = N < 5000 ? euclid(N, j) : 255, s = (j - 1) * Q + N % Q;
  ll t = N / Q;
  *arg = -1;
  for (int q = first[s]; q < first[s + 1]; q++) {
    Move *m = mv + q;
    if (t < m->t0) continue;
    int z = m->k + AT(best, m->A + m->B * t, m->i);
    if (z < b) { b = z; *arg = q; }
  }
  return b;
}
static void chain(ll N, int j) {
  for (int q; order(N, j, &q), q >= 0;) {
    printf(" %d:%d", mv[q].g, mv[q].e);
    N = mv[q].A + mv[q].B * (N / Q); j = mv[q].i;
  }
  puts(" -");
}
int main(int argc, char **argv) {
  FILE *f = argc == 3 ? fopen(argv[1], "r") : NULL;
  double c, C;
  if (!f || fscanf(f, "%d%d%lf", &Q, &J, &c) != 3) return 1;
  C = atof(argv[2]);
  double *phi = malloc(Q * J * sizeof *phi);
  first = calloc(Q * J + 1, sizeof *first);
  for (int s = 0; s < Q * J; s++) {            /* potential, number of moves, moves */
    int n;
    if (fscanf(f, "%lf%d", phi + s, &n) != 2 || n < 1) return 1;
    first[s + 1] = first[s] + n;
    mv = realloc(mv, first[s + 1] * sizeof *mv);
    for (Move *m = mv + first[s]; m < mv + first[s + 1]; m++)
      if (fscanf(f, "%d%d%d%d%d%d%d", &m->t0, &m->A, &m->B, &m->i, &m->k, &m->g, &m->e) != 7) return 1;
  }
  best = malloc(J * (MAXN + 1)); exceptional = calloc(J * (MAXN + 1), 1);
  if (!best || !exceptional) return 1;
  /* a move divides N by less than 700, up to a bounded shift: beyond this range no exception is reached */
  ll last = 0;
  for (ll N = 1; N <= 700 * (last + 10); N++) {
    if (N > MAXN) { fprintf(stderr, "range too small\n"); return 1; }
    for (int j = 1; j <= J; j++) {
      int q, s = (j - 1) * Q + N % Q, b = order(N, j, &q);
      AT(best, N, j) = b;
      Move *m = mv + first[s];
      ll t = N / Q;
      if (t >= m->t0 && !AT(exceptional, m->A + m->B * t, m->i)) continue;
      int x = b > c * log2(N) + phi[s] + C;
      if (x) { AT(exceptional, N, j) = 1; last = N; }
      printf("%c %lld %d %d", x ? 'X' : 'E', N, j, b);
      chain(N, j);
    }
  }
  return 0;
}
