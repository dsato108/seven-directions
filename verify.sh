#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  printf '%s\n' 'Usage: bash verify.sh /path/to/mathlib4-v4.19.0' >&2
  exit 2
fi
source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd -- "$1"
output_dir="$(mktemp -d)"
trap 'rm -rf -- "$output_dir"' EXIT
export LEAN_PATH="$output_dir"

# Record the exact sources and script checked in this run.
printf 'SHA-256 (relative to the archive root):\n'
(
  cd -- "$source_dir"
  LC_ALL=C sha256sum -- *.lean verify.sh
) | tee "$output_dir/source-sha256.txt"

lake env bash -s -- "$source_dir" "$output_dir" <<'LEAN_BUILD' 2>&1 | tee "$output_dir/build.log"
set -euo pipefail
src="$1"
out="$2"
lean --version
printf 'Mathlib commit: %s\n' "$(git rev-parse HEAD)"
for module in \
  SevenDirections_Mod11Rank \
  SevenDirections_RankTransport \
  SevenDirections_Mod11Normalization \
  SevenDirections_Mod11CoefficientLift \
  SevenDirections_UniversalRank \
  SevenDirections_CommonCubic \
  SevenDirections_GeometricSeparator \
  SevenDirections_ConicReflection \
  SevenDirections_Uniqueness \
  SparseViewSeven \
  SevenDirections_SharpThreshold \
  SevenDirections_Proposition3 \
  Audit
do
  printf '\n%s\n' "$module"
  lean --root="$src" -o "$out/$module.olean" "$src/$module.lean"
done
LEAN_BUILD

(
  cd -- "$source_dir"
  sha256sum --check --status "$output_dir/source-sha256.txt"
)
printf '%s\n' 'Source hashes unchanged after build.'

if grep -nE 'sorryAx|ofReduceBool|propextAx|error:' "$output_dir/build.log"; then
  printf '%s\n' 'Lean verification reported an error or an unexpected axiom.' >&2
  exit 1
fi
awk '
  /^Audit$/ { auditing = 1 }
  auditing && /depends on axioms:/ {
    axioms = $0
    while (axioms !~ /\]/ && getline > 0) { axioms = axioms " " $0 }
    sub(/^.*\[/, "", axioms)
    sub(/\].*$/, "", axioms)
    n = split(axioms, names, /[ ,]+/)
    for (i = 1; i <= n; i++)
      if (names[i] != "" && names[i] != "propext" &&
          names[i] != "Classical.choice" && names[i] != "Quot.sound") {
        print "Unexpected axiom: " names[i] > "/dev/stderr"
        failed = 1
      }
    checked++
  }
  auditing && /does not depend on any axioms/ { checked++ }
  END {
    if (failed || checked != 8) {
      print "Expected eight axiom reports, found " checked > "/dev/stderr"
      exit 1
    }
    print "Axiom audit passed for all eight declarations."
  }
' "$output_dir/build.log"
