#!/usr/bin/env bash
# Shows that compare.sh notices one changed, one missing, one extra and one repeated line in the text files of the base and of the pairs without a row.
set -euo pipefail
cd "$(dirname "$0")/.."
tools/compare.sh > /dev/null || { echo "the unchanged files differ"; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
for f in members.txt members_top.txt rep/r17.txt complete_top.txt none_open.txt none.txt; do for how in changed missing extra repeated; do
  rm -rf "$T/text"; cp -r text "$T/text"
  case $how in
    changed)  sed -i '5s/[0-9]*$/9/' "$T/text/$f";;
    missing)  sed -i '5d' "$T/text/$f";;
    extra)    echo "0 0 0 0 0 7 1 1" >> "$T/text/$f";;
    repeated) sed -i '5p' "$T/text/$f";;
  esac
  cmp -s "text/$f" "$T/text/$f" && { echo "the copy was not changed: $f"; exit 1; }
  if tools/compare.sh "$T/text" > "$T/out"; then echo "NOT NOTICED: $f, one line $how"; exit 1; fi
  grep -q "^DIFFERENT" "$T/out" || { echo "stopped for another reason: $f, one line $how"; exit 1; }
  echo "noticed: $f, one line $how: $(grep -A1 "^DIFFERENT" "$T/out" | tr '\n' ' ')"
done; done
