#!/bin/bash
# Base of Proposition 11: writes rep/r*.txt (complete sets).  About 101 million paths; about 2 hours on 4 cores.
mkdir -p rep
one(){ ./gen_base members.txt ranges.txt $1 48 2> rep/g$1.log | ./check_base members.txt ranges.txt rep/r$1.txt; }
export -f one; seq 0 47 | xargs -P ${JOBS:-4} -I{} bash -c 'one {}'
./gen_base members.txt ranges_extra.txt 0 1 30000 2>/dev/null | ./check_base members.txt ranges_extra.txt rep/rep_extra.txt
xz -dc patch.bin.xz | ./check_base members.txt ranges.txt rep/rep_patch.txt
