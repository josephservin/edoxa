#!/bin/sh
# The compiler of Edoxa written in Edoxa (selfhost/):
#  - edoxac compiles it, and it compiles itself; the result, compiling the same source, must write the same text
#  - the programs of tests and examples, compiled by it, must print what tests/expected says, many of them also when the
#    collector runs at every opportunity, with their checks and their C, C++ and Rust
#  - mistakes must be reported with the words of edoxac
# Needs clang for the LLVM text (CLANG). Takes about a minute.
set -u
cd "$(dirname "$0")/.." || exit 2
OUT=build/tests/selfhost
rm -rf "$OUT"
mkdir -p "$OUT/errors"
CLANG=${CLANG:-/opt/homebrew/opt/llvm/bin/clang++}
command -v "$CLANG" > /dev/null || { echo "skipped: no $CLANG (set CLANG)"; exit 0; }
export OUT CLANG
fails=0
ok() { echo "ok    $1"; }
bad() { echo "FAIL  $1"; fails=$((fails + 1)); }
link() { "$CLANG" -O2 -Wno-override-module "$1.ll" build/libedoxart.a -o "$1"; }

build/edoxac selfhost/edc.edoxa -o "$OUT/edc1" || exit 1
"$OUT/edc1" -I lib selfhost/edc.edoxa "$OUT/edc2.ll" && link "$OUT/edc2" || { bad "edc compiles itself"; exit 1; }
if "$OUT/edc2" -I lib selfhost/edc.edoxa "$OUT/edc3.ll" && cmp "$OUT/edc2.ll" "$OUT/edc3.ll"; then
  ok "edc, compiled by itself, writes the same text again"
else
  bad "edc, compiled by itself, writes another text"
fi

cat > "$OUT/one.sh" <<'END'
# one.sh kind name: a program that runs, one that also runs when the collector works all the time, or one with mistakes
names() { perl -pe 's/\b_(\d+)\b/"_" . ($n{$1} \/\/= ++$k)/ge and s/ +/ /g'; }
k=$1; n=$2
if [ "$k" = errors ]; then
  if perl -e 'alarm 50; exec @ARGV' sh selfhost/edcc.sh "$OUT/edc2" "tests/errors/$n.edoxa" "$OUT/errors/$n" -O1 > "$OUT/errors/$n.err" 2>&1; then
    perl -e 'alarm 20; exec @ARGV' "$OUT/errors/$n" > "$OUT/errors/$n.err" 2>&1 < /dev/null; echo "exit status $?" >> "$OUT/errors/$n.err"
  fi
  sed -e "s|^.*/tests/errors/||" -e "s|^tests/errors/||" "$OUT/errors/$n.err" > "$OUT/errors/$n.err2"
  if cmp -s "$OUT/errors/$n.err2" "tests/expected/$n.err"; then echo "ok    errors/$n"; else echo "FAIL  errors/$n"; fi
  exit
fi
case $n in extern_*) f=tests/extern/${n#extern_}.edoxa ;; rust_*) f=tests/rust/${n#rust_}.edoxa ;; *) f=tests/$n.edoxa; [ -e "$f" ] || f=examples/$n.edoxa ;; esac
[ "$n" = functions_test ] && f=$(sh tests/opened.sh "$OUT" | tail -1)
names < "tests/expected/$n.out" > "$OUT/$n.want"
if perl -e 'alarm 100; exec @ARGV' sh selfhost/edcc.sh "$OUT/edc2" "$f" "$OUT/$n" -O1 > "$OUT/$n.log" 2>&1; then
  for o in "" --gc-stress; do
    [ -n "$o" ] && [ "$k" != stress ] && continue
    perl -e 'alarm 60; exec @ARGV' "$OUT/$n" $o < /dev/null 2>&1 | names > "$OUT/$n.got"
    if cmp -s "$OUT/$n.want" "$OUT/$n.got"; then echo "ok    $n $o"; else echo "FAIL  $n $o"; fi
  done
else
  echo "FAIL  $n: $(grep -v note: "$OUT/$n.log" | head -1)"
fi
END
{
  # with the collector at every opportunity: programs for which that takes no minutes
  stress="ackermann binary_trees clauses determinism evaluator factorial fibonacci miller n_queens sieve word_count asp_test
    bdi_cycle_test comments crypto_test delayed delayed_numbers dest det_excl_test doxalogos_test files fipa_test ground hello ihl_test
    kinds logic mas_helpers_test modes moise_test rational_short_test real_names_test regex_test standard text"
  for n in $stress; do echo stress "$n"; done
  # and all others. tls needs arguments; lrt_macros is a module without main
  for f in tests/*.edoxa examples/*.edoxa; do
    n=$(basename "$f" .edoxa)
    [ -e "tests/expected/$n.out" ] || continue
    case " $(echo $stress) lrt_macros tls " in *" $n "*) ;; *) echo plain "$n" ;; esac
  done
  for n in c cpp sqlite more owned used sqlite_free terms; do echo plain "extern_$n"; done
  ${EDOXA_RUSTC:-rustc} --version > /dev/null 2>&1 && echo plain rust_both
  # mistakes for which the messages are those of edoxac
  for n in bad_kind because_wrong big_buffers_wrong buffers_outside buffers_scope buffers_size buffers_types cases cases_det \
    check_fails check_reaches check_stops check_type check_wrong closed constrain_wrong conversions_wrong creal_wrong \
    deadlock det_open failure foreign_old incomparable incomparable_closure incomparable_table incomparable_wrong \
    instantiation int_literal literals_wrong mode_check mode_syntax nominal_parens number_wrong overflow_stops real_bounds \
    real_goal real_type repeats table_condition table_filter table_pure table_wrong type_error undeclared undeclared_func \
    undefined unwatched; do echo errors "$n"; done
} | xargs -P 8 -n 2 sh "$OUT/one.sh" > "$OUT/programs.log"
sort "$OUT/programs.log"
fails=$((fails + $(grep -c '^FAIL' "$OUT/programs.log")))

echo "$fails failed"
[ "$fails" = 0 ]
