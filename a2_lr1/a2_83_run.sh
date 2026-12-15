#!/bin/sh
# a2-83 (A2-1) batch: randomized adversary for uniform APEX-B, pathwidth model.
# Usage: sh a2_83_run.sh /path/to/a2_83_binary  > a2_83_runs.log
# Build: c++ -std=c++17 -O2 -march=native a2_83_adversary.cpp -o a2_83
# Columns of each RESULT block: t emax Dmax hubmin spokeFrac debtCap Nmax apexTarget.
# Two parallel queues (one per core). Expected wall time about 30-40 min on 2 cores.
BIN=${1:-./a2_83}
$BIN selftest || exit 1
run_queue() {
  for t in $1; do
    for emax in 6 8; do
      for sf in 0 0.3; do
        for at in 6 8; do
          for seed in 11 12; do
            $BIN search $t $emax 10 1 $seed 40000 10 $sf 6 60 $at 1.5 | grep -v '^restart'
          done
        done
      done
    done
  done
}
run_queue "4 5" > /tmp/a2_83_q1.log 2>&1 &
P1=$!
run_queue "6" > /tmp/a2_83_q2.log 2>&1 &
P2=$!
wait $P1; wait $P2
cat /tmp/a2_83_q1.log /tmp/a2_83_q2.log
echo "BATCH DONE"
