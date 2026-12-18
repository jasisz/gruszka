#!/bin/bash
# Runs the Arena perf tests: verdict, wall, max RSS, instructions (macOS).
# Usage: run_perf.sh [BIN] [WORKERS]. Fail on a missing case, a decline,
# a wrong verdict, a mismatched exit status or a missing measurement.
CAP=${CAP:-$(cd "$(dirname "$0")" && pwd)/capped}
X=${ARENA_TESTS:?set ARENA_TESTS to the Arena tests directory}
BIN=${1:-$(cd "$(dirname "$0")/.." && pwd)/target/release/gruszka}
W=${2:-1}
case "$BIN" in /*) ;; */*) BIN=$PWD/$BIN;; esac
case "$CAP" in /*) ;; */*) CAP=$PWD/$CAP;; esac
cd "$X" || exit 1
stats=$(mktemp) || exit 1
trap 'rm -f "$stats"' EXIT
# Measure the checker inside the cap, excluding the monitor and its polls.
# Keep timing output separate from both verdicts and diagnostics.
timer=(/usr/bin/time -o "$stats")
case "$OSTYPE" in
  darwin*) timer+=(-l); mib=1048576 ;;
  *) timer+=(-f '%e real\n%M maximum resident'); mib=1024 ;;  # GNU time
esac
bad=0
for group in good bad; do
  for f in "$group"/perf/*.ndjson; do
    if [ ! -f "$f" ] || [ ! -r "$f" ]; then echo "No readable file: $X/$f" >&2; exit 1; fi
    : > "$stats" || exit 1
    out=$("$CAP" 2000 20 "${timer[@]}" "$BIN" "$f" "$W" </dev/null)
    rc=$?
    v=${out##*$'\n'}
    case "$group:$rc:$v" in
      good:0:accepted|bad:1:rejected:*) ;;
      *) bad=1; v="FAIL (exit $rc) $v" ;;
    esac
    printf '%-45s ' "$f"
    awk -v mib="$mib" '
      $2 == "real" { wall=$1 "s" }
      $2 == "maximum" && $3 == "resident" { rss=sprintf("%.0fMiB", $1/mib) }
      $2 == "instructions" && $3 == "retired" { ins=sprintf("%.2fG", $1/1e9) }
      END {
        printf "%7s %9s %9s", wall, rss, (ins ? ins : "n/a")
        if (!wall || !rss) exit 1
      }' "$stats" || { bad=1; v="NO TIMING $v"; }
    printf '  %.90s\n' "$v"
  done
done
exit "$bad"
