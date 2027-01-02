#!/bin/sh
# extern rust and export rust: programs that call Rust and are called by it, and mistakes
# that must be reported at the declaration in the .edoxa file. Needs rustc 1.85 or later.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT" || exit 2
RUSTC=${EDOXA_RUSTC:-rustc}
if ! $RUSTC --version > /dev/null 2>&1; then
  echo "skipped: no rustc"
  exit 0
fi
EDOXAC="$ROOT/build/edoxac"
OUT="$ROOT/build/tests/rust"
rm -rf "$OUT"
mkdir -p "$OUT"
ok() { echo "ok    $1"; }
bad() { echo "FAIL  $1"; }
run() { # label option-of-edoxac options-of-the-program...
  n=both$1; copt=$2; shift 2
  if $EDOXAC $copt tests/rust/both.edoxa -o "$OUT/$n" > "$OUT/$n.out" 2>&1; then
    "$OUT/$n" "$@" >> "$OUT/$n.out" 2>&1
  fi
  if diff -u tests/expected/rust_both.out "$OUT/$n.out"; then ok "both $copt $*"; else bad "both $copt $*"; fi
}
wrong() { # name line text
  if $EDOXAC "tests/rust/errors/$1.edoxa" -o "$OUT/$1" > "$OUT/$1.err" 2>&1; then
    bad "errors/$1: accepted"
  elif grep -q "$1.$2" "$OUT/$1.err" && grep -q -- "$3" "$OUT/$1.err"; then
    ok "errors/$1"
  else
    bad "errors/$1"; cat "$OUT/$1.err"
  fi
}
{
  run 1 -O2
  run 2 -g
  run 3 -O2 --gc-stress --quantum 50 --workers 4
  run 4 -O0
} > "$OUT/both.log" 2>&1 &
{
  # a number that does not fit stops the program and says where
  $EDOXAC tests/rust/range.edoxa -o "$OUT/range"
  for a in "" x; do
    "$OUT/range" $a > "$OUT/range$a.out" 2>&1 && bad "range $a: no error"
    grep -q "is out of the range of its type" "$OUT/range$a.out" && ok "range $a" || { bad "range $a"; cat "$OUT/range$a.out"; }
  done
} > "$OUT/range.log" 2>&1 &
{
  # rules in a Rust program that has no runtime of Edoxa: only_rt.c has the three functions that this object needs
  $EDOXAC -c tests/rust/only.edoxa -o "$OUT/only" &&
    $RUSTC --edition=2024 -C panic=abort -C opt-level=2 --crate-type=staticlib tests/rust/only.rs -o "$OUT/libonly.a" &&
    ${CC:-cc} tests/rust/only_rt.c "$OUT/only.o" "$OUT/libonly.a" -o "$OUT/only"
  "$OUT/only" > "$OUT/only.out" 2>&1 && [ "$(cat "$OUT/only.out")" = 100010101001100021 ] && ok only || { bad only; cat "$OUT/only.out"; }
  $EDOXAC --emit-llvm tests/rust/only.edoxa -o "$OUT/only2" && grep -q "define .*i32 @edoxa_export_only_decide_3(i64" "$OUT/only2.ll" &&
    cmp "$OUT/only.edoxa.rs" "$OUT/only2.edoxa.rs" && ok "only --emit-llvm" || bad "only --emit-llvm"
} > "$OUT/only.log" 2>&1 &
{
  wrong argument "edoxa:3: error" "takes numbers, not \`&\[i64\]\`"
  wrong missing "edoxa:3: error" "cannot find function \`lost\`"
  wrong hidden "edoxa:3: error" "private"
  wrong result "edoxa:3: error" "expected \`bool\`"
  wrong count "edoxa:3: error" "takes 1 argument"
  wrong broken rs:2:7 "cannot add"
} > "$OUT/errors0.log" 2>&1 &
{
  wrong strings "edoxa:3: error" "gives int and real, not string"
  wrong unused "edoxa:3: error" "does not use \$2"
  wrong output "edoxa:3: error" "is a result"
  wrong name "edoxa:2: error" "must be a file whose name"
  wrong nondet "edoxa:3: error" "it is nondet"
  wrong partial "edoxa:3: error" "not proven to always succeed"
  wrong twice "edoxa:4: error" "exported to Rust twice"
  wrong list "edoxa:3: error" "gives int and real"
  wrong start "edoxa:3: error" "cannot have this name"
  wrong code "edoxa:3: error" "defined by clauses"
  wrong nomain "edoxa:1: error" "compiled with -c or --emit-llvm"
} > "$OUT/errors1.log" 2>&1 &
wait
{ [ -z "$(find "$OUT" -name '*.extern.*')" ] && ok "no files left behind" || bad "files left behind"; } > "$OUT/files.log"
cat "$OUT"/*.log
pass=$(cat "$OUT"/*.log | grep -c '^ok '); fail=$(cat "$OUT"/*.log | grep -c '^FAIL ')
echo "$pass passed, $fail failed"
[ $fail = 0 ]
