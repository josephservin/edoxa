#!/bin/sh
# update_all.sh — bring every generated file of Edoxa up to date at once.
#
#   ./update_all.sh            build edoxac, run every test suite, and rebuild the
#                              PDFs whose Markdown source is newer than the PDF
#   ./update_all.sh --force    the same, but rebuild every PDF
#   ./update_all.sh --docs     only the PDFs (stale ones; add --force for all)
#   ./update_all.sh --tests    only the compiler build and the test suites
#   ./update_all.sh --help     this text
#
# What it updates:
#   1. the compiler          make -C edoxac all
#   2. the tests             edoxac/tests/run.sh, proofs/check.sh (if Lean is installed)
#   3. the PDFs              the manual, the reference and the grammar as make -C edoxac docs
#                            does (pandoc + lualatex); the technical report with xelatex
#
# What it never touches:
#   - any .edoxa program or .md source.
set -u
cd "$(dirname "$0")" || exit 2
ROOT=$(pwd)

do_tests=1; do_docs=1; force=0
for a in "$@"; do
  case "$a" in
    --force) force=1 ;;
    --docs)  do_tests=0 ;;
    --tests) do_docs=0 ;;
    -h|--help) sed -n '2,18p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "unknown option: $a (try --help)"; exit 2 ;;
  esac
done

LOG="$ROOT/build_logs"; mkdir -p "$LOG"
ok=0; failed=0; skipped=0; FAILED_LIST=""
pass() { ok=$((ok + 1)); printf '  ok       %s\n' "$1"; }
fail() { failed=$((failed + 1)); FAILED_LIST="$FAILED_LIST $1"; printf '  FAILED   %s  (log: %s)\n' "$1" "$2"; }
skip() { skipped=$((skipped + 1)); printf '  current  %s\n' "$1"; }

# run NAME LOGFILE COMMAND...: run a command, record pass/fail
run() {
  name=$1; logf="$LOG/$2.log"; shift 2
  if "$@" > "$logf" 2>&1; then pass "$name"; else fail "$name" "$logf"; fi
}

# ---------------------------------------------------------------------------
if [ $do_tests = 1 ]; then
  echo "== 1. Compiler"
  run "edoxac (make -C edoxac all)" kc_build make -C edoxac all
  if [ ! -x edoxac/build/edoxac ]; then echo "edoxac/build/edoxac is missing; stopping."; exit 1; fi

  echo "== 2. Tests"
  # each suite prints "N passed, M failed"; a suite passes only with 0 failed
  suite() {
    name=$1; logf=$2; shift 2
    "$@" > "$LOG/$logf.log" 2>&1
    summary=$(grep -E '[0-9]+ passed, [0-9]+ failed' "$LOG/$logf.log" | tail -1)
    if echo "$summary" | grep -q ' 0 failed'; then pass "$name: $summary"
    else fail "$name: ${summary:-no summary}" "$LOG/$logf.log"; fi
  }
  suite "compiler and library" kc_tests  sh edoxac/tests/run.sh

  if [ -x "$HOME/.elan/bin/lake" ] || command -v lake > /dev/null; then
    logf="$LOG/proofs.log"
    if sh proofs/check.sh > "$logf" 2>&1; then pass "proofs (Lean): $(tail -1 "$logf")"
    else fail "proofs (Lean)" "$logf"; fi
  else
    echo "  skipped  proofs (Lean is not installed)"
  fi
fi

# ---------------------------------------------------------------------------
if [ $do_docs = 1 ]; then
  echo "== 3. PDFs"
  if ! command -v pandoc > /dev/null || ! command -v xelatex > /dev/null || ! command -v lualatex > /dev/null; then
    echo "pandoc, xelatex and lualatex are needed for the PDFs; skipping them."
  else
    # built NAME LOGFILE COMMAND...: run a command that makes the PDF NAME, and report it
    built() {
      name=$1; logf=$2; shift 2
      if "$@" > "$logf" 2>&1; then
        if grep -qi "warning" "$logf"; then
          pass "$name (with warnings, see $logf)"
        else
          pages=$(command -v pdfinfo > /dev/null && pdfinfo "$name" 2>/dev/null | awk '/^Pages/ {print $2}')
          pass "$name${pages:+ ($pages pages)}"
        fi
      else
        fail "$name" "$logf"
      fi
    }
    logof() { echo "$LOG/$(echo "$1" | tr '/' '_').log"; }

    # the documents of make docs: edoxac/Makefile says how, and from what
    for name in dokumentation/edoxalang.pdf edoxac/docs/reference.pdf edoxagrammar.pdf; do
      case $name in edoxac/*) target=${name#edoxac/} ;; *) target=../$name ;; esac
      if [ $force = 0 ] && make -C edoxac -q "$target" > /dev/null 2>&1; then
        skip "$name"
      elif [ $force = 1 ]; then
        built "$name" "$(logof "$name")" make -C edoxac -B "$target"
      else
        built "$name" "$(logof "$name")" make -C edoxac "$target"
      fi
    done

    name=docs/Edoxa-Technical-Report.pdf; src=${name%.pdf}.md
    if [ $force = 0 ] && [ -f "$name" ] && [ ! "$src" -nt "$name" ]; then
      skip "$name"
    else # inside of docs, so that relative links resolve
      built "$name" "$(logof "$name")" sh -c 'cd docs && pandoc "$1.md" --pdf-engine=xelatex -o "$1.pdf"' sh Edoxa-Technical-Report
    fi
  fi
fi

# ---------------------------------------------------------------------------
echo "== Summary: $ok ok, $failed failed, $skipped already current (logs in build_logs/)"
[ $failed = 0 ] || { echo "failed:$FAILED_LIST"; exit 1; }
