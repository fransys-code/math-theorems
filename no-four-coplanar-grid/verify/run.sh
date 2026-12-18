#!/usr/bin/env bash
# Re-runs the computer-assisted part of ../PROOF.md.
#   ./run.sh          quick check: uniform density, T <= 1.6, c = 1.0772 (seconds)
#   ./run.sh full     quick check, then seven-integer density, T <= 2.1, c = 1.2656 (about 20 minutes with 6 threads)
# Environment: THREADS (default 4).  Needs gcc with OpenMP, a CPU with AVX2, python3 (standard library only).
# Exit status 0 if and only if every check passes.
set -euo pipefail
mode=${1:-quick}
case "$mode" in quick|full) ;; *) echo "usage: run.sh [quick|full]" >&2; exit 2;; esac
here=$(dirname -- "$(readlink -f -- "${BASH_SOURCE[0]}")")
threads=${THREADS:-4}
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT

# ver.c recurses inside OpenMP tasks and keeps its rectangle lists on the stack: 8 MB is not enough.
ulimit -s unlimited 2>/dev/null || ulimit -s "$(ulimit -H -s)"
export OMP_STACKSIZE=256M OMP_NUM_THREADS=$threads

gcc -O3 -march=native -fopenmp "$here/certify.c" -o "$tmp/certify" -lm
# -frounding-math is required: ver.c runs with the rounding mode set upward. Do not define NDEBUG, do not use -ffast-math.
gcc -O2 -mavx2 -mno-fma -ffp-contract=off -frounding-math -fopenmp "$here/ver.c" -o "$tmp/ver" -lm

check() {   # table tau
  local table=$here/tables/$1.txt tau=$2
  echo "== $1, tau = $tau: plane masses, exact (planes.py)"
  python3 "$here/planes.py" "$table" "$tau" | tee "$tmp/p1"
  grep -q 'OK (<3)' "$tmp/p1"
  echo "== $1, tau = $tau: plane masses and constant, exact, second program (planes2.py)"
  python3 "$here/planes2.py" "$table" "$tau" | tee "$tmp/p2"
  grep -q 's\*P<3: True' "$tmp/p2"
  echo "== $1, tau = $tau: bound on T, first verifier (certify.c)"
  "$tmp/certify" "$table" "$tau" 100 45 "$threads"
  echo "== $1, tau = $tau: bound on T, second verifier, directed rounding, all cells, no symmetry (ver.c)"
  "$tmp/ver" "$table" "$tau" 0
}

check uniform8 1.6
if [ "$mode" = full ]; then check seven 2.1; fi
echo "ALL CHECKS PASSED ($mode)"
