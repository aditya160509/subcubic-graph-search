#!/bin/bash
# usage: mixrun.sh n count seed p4 p5   -> one line per c4ec graph: n, g, circ, stuck lengths in [2g, circ-4]
n=$1; if [ "$2" = ex ]; then GEN="${GENG:-geng} -q -d3 -tf $n"; else GEN="./mixgen $n $2 $3 $4 $5"; fi
$GEN | ./c4ec_filter | \
python3 -c '
import sys,subprocess
L=sys.stdin.read().split("\n"); i=0
while i<len(L):
  if not L[i].strip(): i+=1; continue
  n,m=map(int,L[i].split()); blk="\n".join(L[i:i+m+1])+"\n"; i+=m+1
  o=subprocess.run(["./gz2","5",str(n),"15","14","1"],input=blk,capture_output=True,text=True).stdout.split()
  t=[x for x in o if ":" in x and "/" in x and not x.endswith("/0")]
  if not t: print(n,"no-output"); continue
  g=int(t[0].split(":")[0]); circ=max(int(x.split(":")[0]) for x in t)
  bad=[x for x in t if x.split(":")[1][0]!="0" and 2*g<=int(x.split(":")[0])<=circ-4]
  print(n,"g",g,"circ",circ,"stuck",bad or "none",flush=True)'
