#!/bin/bash
# run_any.sh "PROGRAM ARGS" CUT PARTS CORES DIR FIRST STEP : runs PROGRAM ARGS CUT PARTS i for i = FIRST, FIRST+STEP, ... ; finished parts are kept
C=$1;CUT=$2;P=$3;N=$4;D=$5;F=$6;T=$7;mkdir -p $D; seq $F $T $((P-1)) | xargs -P $N -I{} sh -c "grep -qs ^COMPLETE $D/p{}.txt || { nice $C $CUT $P {} > $D/p{}.tmp; mv $D/p{}.tmp $D/p{}.txt; }"
