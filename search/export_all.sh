#!/bin/bash
# Export the full certificate in the root order of Cayley.Checker.rootBox.
# Run CONE=1 ./export_all.sh DIR for the kernel proof. Without CONE the
# original sampled search and its environment options remain available.
# A forced pre-split of depth 4 gives 16 pieces per root for parallel search.
set -euo pipefail
dir=${1:-out}
depth=${2:-4}
mkdir -p "$dir"
roots=()
export_root() {
    local path="$dir/root${#roots[@]}.txt"
    OUT="$path" ./target/release/cayley-search "$1" "$2" 0 1 0 0.5 -1 1 -1 1 "$3" "$4" 50 "$depth"
    if grep -qw F "$path"; then
        echo "Unresolved boxes in $path" >&2
        exit 1
    fi
    roots+=("$path")
}
for chart in 1 2 3; do export_root "$chart" 0 -1 1; done
for face in {0..5}; do export_root 0 "$face" 0 1; done
for face in {0..5}; do export_root 4 "$face" 0 2; done
cat "${roots[@]}" > "$dir/cover.txt"
wc -c "$dir/cover.txt"
