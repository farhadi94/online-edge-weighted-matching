#!/bin/bash
# Full independent replay. No optimizer or third-party package is required.
set -euo pipefail
# Python assertions are part of the checks: refuse to run with them disabled.
unset PYTHONOPTIMIZE
python3 -c "assert False" 2>/dev/null && { echo "Python assertions are disabled" >&2; exit 1; }
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
data=../../algorithm/posterior-opponent.txt
python3 tail-cover.py tail.txt
python3 bridge-cover.py bridge.txt
python3 layers.py bank bank.cells bank.txt
python3 layers.py small small.cells small.txt
python3 ../../algorithm/posterior-opponent.py "$data" --target .60001
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra marked.cpp -o "$work/verify"
verify_part() {
    local table=$1 mode=$2 grid=$3 first=$4 last=$5
    echo "Checking $table rows $first through $last"
    "$work/verify" "$data" "$table.txt" "$first" "$last" "$grid" "$mode"
}
# Each worker checks a disjoint quarter of every file.
tail=(1 76 151 223 270)
bank=(1 3110 6219 9328 12438)
small=(1 1509 3018 4526 6035)
bridge=(1 5 9 13 16)
for name in tail bank small bridge; do
    case "$name" in
        tail) last=269 ;;
        bridge) last=15 ;;
        bank) last=12437 ;;
        small) last=6034 ;;
    esac
    test "$(wc -l < "$name.txt")" -eq "$last"
done
for ((j=0; j<4; j++)); do
    (
        verify_part tail box 80 "${tail[j]}" "$((tail[j+1]-1))"
        verify_part bridge box 80 "${bridge[j]}" "$((bridge[j+1]-1))"
        verify_part bank bank 70 "${bank[j]}" "$((bank[j+1]-1))"
        verify_part small small 0 "${small[j]}" "$((small[j+1]-1))"
    ) > "$work/output$j" &
    ids[j]=$!
done
status=0
for ((j=0; j<4; j++)); do
    wait "${ids[j]}" || status=1
    cat "$work/output$j"
done
if [[ $status == 0 ]]; then
    echo "PASS 0.60001"
fi
exit "$status"
