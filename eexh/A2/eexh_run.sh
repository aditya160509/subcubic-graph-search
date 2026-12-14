#!/usr/bin/env bash
set -euo pipefail
# E-EXH runner: usage  eexh_run.sh <n> <mod> <res_first> <res_last> <maxdeg> <outdir>
# Runs geng shards res_first..res_last of <mod> at order n, pipes into defcensus (MAXD2=3),
# records per-shard exit codes and a COMPLETE marker. Any survivor line = new exception = STOP.
n="$1"; mod="$2"; r0="$3"; r1="$4"; D="$5"; out="$6"
HERE="$(cd "$(dirname "$0")" && pwd)"
GENG="${GENG:-$(command -v nauty-geng || command -v geng)}"
mkdir -p "$out"
BIN="$out/defcensus_d3"
if [ ! -x "$BIN" ]; then
  g++ -O3 -DMAXD2=3 -o "$BIN" "$HERE/../A1/defcensus.cpp"
fi
mine=$(( (3*n - 3 + 1) / 2 ))
for r in $(seq "$r0" "$r1"); do
  tag="n${n}_D${D}_r${r}of${mod}"
  set +e
  "$GENG" -q -c -f -d2 -D"$D" "$n" "${mine}:0" "${r}/${mod}" | "$BIN" > "$out/$tag.out" 2> "$out/$tag.err"
  codes=("${PIPESTATUS[@]}")
  set -e
  echo "$tag geng_exit=${codes[0]} defcensus_exit=${codes[1]} $(cat "$out/$tag.err")" >> "$out/exit_codes.log"
  if [ "${codes[0]}" -ne 0 ] || [ "${codes[1]}" -ne 0 ]; then
    echo "FAIL $tag" >> "$out/exit_codes.log"; exit 1
  fi
  if [ -s "$out/$tag.out" ]; then
    echo "SURVIVOR $tag (stop and report)" >> "$out/exit_codes.log"
  fi
  echo "COMPLETE $tag" >> "$out/exit_codes.log"
done
