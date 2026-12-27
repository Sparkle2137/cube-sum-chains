#!/usr/bin/env bash
# Prints the tables from the compiled Lean constants and compares them, as sorted lists with repetitions, with the text files.
# A missing, an extra and a repeated line are all differences; the script stops at the first difference with exit code 1.
# usage: tools/compare.sh [folder with the text files, default: text]
set -euo pipefail
cd "$(dirname "$0")/.."
X=${1:-text}
export LEAN_PATH=. LC_ALL=C
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cmp_() { local n=$1 p=$2; shift 2; cat "$@" | sort > "$T/y"; sort "$p" > "$T/x"
  if ! diff "$T/x" "$T/y" > "$T/d"; then echo "DIFFERENT: $n (< Lean, > text)"; head -20 "$T/d"; exit 1; fi; echo "same: $n ($(wc -l < "$T/x") lines)"; }
for x in members members_top lines lines_top; do lean --run tools/ExportBase.lean $x > "$T/$x"; done
cmp_ "baseData.members and members.txt" "$T/members" "$X/members.txt"
cmp_ "baseData.membersTop and members_top.txt" "$T/members_top" "$X/members_top.txt"
cmp_ "baseData.lines and rep/" "$T/lines" "$X"/rep/r*.txt
cmp_ "baseData.linesTop and complete_top.txt" "$T/lines_top" "$X/complete_top.txt"
for x in degree search free; do lean --run tools/ExportPairs.lean $x > "$T/$x"; done
cmp_ "degreePairs and none_degree.txt" "$T/degree" "$X/none_degree.txt"
cmp_ "searchPairs and none_open.txt" "$T/search" "$X/none_open.txt"
cat "$T/degree" "$T/search" > "$T/none"
cmp_ "degreePairs with searchPairs and none.txt" "$T/none" "$X/none.txt"
cmp_ "freeRows and the pairs (c, n) of free_rows.txt" "$T/free" "$X/free_pairs.txt"
echo "ALL SAME"
