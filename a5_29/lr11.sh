#!/bin/bash
# LR-A5-11: TOP lemma on all 2-connected cubic graphs of order 18, 4 res/mod slices in parallel
set -e
gcc -O3 -march=native -o top a5_29/a5_25_top.c
for r in 0 1 2 3; do (nauty-geng -C -q -d3 -D3 18 $r/4 | ./top 0 > top_$r.log) & done
wait
cat top_*.log
