#!/bin/bash
set -o pipefail
# usage: run_slice.sh G res mod cases   (cases: V, E or VE)
G=$1; R=$2; M=$3; C=${4:-VE}; V=$((G-1)); EV=$(( (3*V-3)/2 )); EE=$(( (3*G-2)/2 ))
if [[ $C == *V* ]]; then ./geng48 -c -q -d2 -D3 $V $EV:$EV $R/$M | ./filt > out_V_${G}_${R}.txt 2> log_V_${G}_${R}.txt && echo "COMPLETE V $G $R/$M" >> log_V_${G}_${R}.txt; fi
if [[ $C == *E* ]]; then ./geng48 -c -q -d2 -D3 $G $EE:$EE $R/$M | ./filt > out_E_${G}_${R}.txt 2> log_E_${G}_${R}.txt && echo "COMPLETE E $G $R/$M" >> log_E_${G}_${R}.txt; fi
