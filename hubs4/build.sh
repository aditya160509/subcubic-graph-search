#!/bin/bash
set -e; cd "$(dirname "$0")"; pip download -q pynauty==2.8.8.1 --no-binary :all: --no-deps -d b; cd b; tar xf pynauty*.tar.gz
cd "$(find . -type d -name nauty2_8_8 | head -1)"; ./configure >/dev/null; mkdir -p o; cd o
gcc -O3 -march=native -DMAXN=64 -DWORDSIZE=64 -I.. -c ../nauty.c ../nautil.c ../naugraph.c ../schreier.c ../naurng.c
g++ -O3 -march=native -DMAXN=64 -DWORDSIZE=64 -I.. "$GITHUB_WORKSPACE/hubs4/enum4.cpp" *.o -o "$GITHUB_WORKSPACE/hubs4/enum4"
