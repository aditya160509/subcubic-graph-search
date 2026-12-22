#!/bin/bash
# usage: build.sh NAUTY_SOURCE_DIR OUT_DIR   (configured nauty 2.8.8 sources)
set -e; H=$(cd "$(dirname "$0")";pwd);mkdir -p "$2";O=$(cd "$2";pwd);cd "$1"
F="-O3 -march=native -DMAXN=32 -DWORDSIZE=32 -I."
g++ $F -c "$H/prune.cpp" -o "$O/prune.o"
gcc $F -DPRUNE=markprune -o "$O/geng_mark.o" -c geng.c
for f in gtools nauty nautil naugraph schreier naurng;do gcc $F -c $f.c -o "$O/$f.o";done
g++ -o "$O/geng_mark" "$O"/geng_mark.o "$O"/prune.o "$O"/{gtools,nauty,nautil,naugraph,schreier,naurng}.o
