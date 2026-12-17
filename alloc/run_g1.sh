#!/bin/bash
# run_g1.sh RES MOD "orders" : blocks P (subcubic, C4-free, connected, exactly d degree-2 spoke ends) + hub z
RES=$1; MOD=$2; ORDERS=$3
for p in $ORDERS; do for d in 4 5 6; do
  e2=$((3*p-d)); [ $((e2%2)) -ne 0 ] && continue; e=$((e2/2))
  echo "== p=$p d=$d res=$RES/$MOD" >&2
  geng -cfq -d2 -D3 $p $e:$e $RES/$MOD | ./g1 1000000 x $d >> g1_p${p}_d${d}_r${RES}.out
done; done
