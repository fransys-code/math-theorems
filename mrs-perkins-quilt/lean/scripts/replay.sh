#!/usr/bin/env bash
# Replays the modules of the project in the Lean kernel, ONE BY ONE and under a memory cap.
# `leanchecker A B C…` starts one task per module and each reloads Mathlib, which can fill the memory.
# Here: one process per module, one thread, and a cgroup that kills the run if it exceeds the cap.
# Linux with systemd only. Usage: scripts/replay.sh [module…]     Cap: MEM=8G (default)
set -euo pipefail
P="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -z "${REPLAY_CAPPED:-}" ]]; then
  exec systemd-run --user --scope --quiet --collect \
    -p MemoryMax="${MEM:-8G}" -p MemorySwapMax=0 -p CPUQuota=400% \
    env REPLAY_CAPPED=1 LEAN_NUM_THREADS=1 nice -n 10 "$(realpath "${BASH_SOURCE[0]}")" "$@"
fi
cd "$P"
export PATH="$HOME/.elan/bin:$PATH"
mods=("$@")
if [[ ${#mods[@]} -eq 0 ]]; then
  mapfile -t mods < <(find Perkins Perkins.lean Solution.lean -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
fi
# leanchecker also reads a module name as a prefix: `Perkins` would replay everything at once.
# The root module only imports the others and is skipped.
n=0
for m in "${mods[@]}"; do
  [[ "$m" == Perkins ]] && continue
  lake env leanchecker "$m" || { echo "FAILED: $m" >&2; exit 1; }
  n=$((n + 1))
done
echo "OK: $n modules replayed in the kernel"
cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)"
[[ -r "$cg/memory.peak" ]] && echo "memory peak (disk cache included): $(( $(cat "$cg/memory.peak") / 1048576 )) MB"
