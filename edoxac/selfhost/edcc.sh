#!/bin/sh
# edcc.sh Edc File.edoxa Program [option of clang...]: compiles a program with the compiler Edc (selfhost/) and links it,
# with the C++ and the Rust of its extern blocks, and runs its checks first. CLANG and EDOXA_RUSTC name the other
# compilers; EDC_NO_CHECKS=1 leaves the checks out, EDC_CHECK_SECONDS is the time they may take (10).
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
edc=$1; file=$2; out=$3; shift 3
CLANG=${CLANG:-/opt/homebrew/opt/llvm/bin/clang++}
rm -f "$out.checks" "$out.extern.cpp" "$out.edoxa.rs" "$out.extern.rs" "$out.link"
"$edc" -I "$here/lib" "$file" "$out.ll" || exit 1
if [ -f "$out.checks" ] && [ -z "${EDC_NO_CHECKS:-}" ]; then
  secs=${EDC_CHECK_SECONDS:-10}
  "$edc" --checks -I "$here/lib" "$file" "$out.check.ll" || exit 1
  "$CLANG" -O0 -Wno-override-module "$out.check.ll" "$here/build/libedoxart.a" -o "$out.check" || exit 1
  perl -e 'alarm shift; exec @ARGV' "$secs" "$out.check" --heap-mb 2048 > "$out.check.out" 2> "$out.check.err" < /dev/null
  st=$?
  "$edc" --report "$out.checks" "$out.check.out" "$out.check.err" $st "$secs" || exit 1
fi
dirs=; libs=; glue=
if [ -f "$out.link" ]; then
  while IFS= read -r a; do case $a in -I*) dirs="$dirs $a" ;; *.c) libs="$libs -I$here/runtime -x c $a -x none" ;; *) libs="$libs $a" ;; esac; done < "$out.link"
fi
if [ -f "$out.extern.cpp" ]; then
  "$CLANG" -std=c++20 -O1 -c "$out.extern.cpp" -o "$out.extern.o" -I"$here/runtime" $dirs || { echo "edcc: an extern block does not agree with its C or C++ code"; exit 1; }
  glue="$out.extern.o"
fi
grep -q "^define i32 @main(" "$out.ll" || { echo "$file:1: error: a module that only exports to Rust has no main: link $out.ll and $out.edoxa.rs with a program in Rust"; exit 1; }
if [ -f "$out.extern.rs" ]; then
  "${EDOXA_RUSTC:-rustc}" --edition=2024 --crate-type=staticlib --crate-name edoxa_rust -C panic=abort -C opt-level=2 --error-format=short "$out.extern.rs" -o "$out.extern.a" 2> "$out.extern.log" ||
    { # a mistake in the module edoxa comes from the declaration whose function it is in
      awk -v m="$out.edoxa.rs" 'FNR == NR { if ($0 ~ /^    \/\/ .*, .*:[0-9]+$/) { p = $0; sub(/^.*, /, "", p) } at[FNR] = p; next }
        { i = index($0, m ":"); if (i == 1) { r = substr($0, length(m) + 2); n = r + 0; sub(/^[0-9]+:[0-9]+: */, "", r); print at[n] ": " r } else print }' "$out.edoxa.rs" "$out.extern.log"
      echo "edcc: an extern rust block does not agree with its Rust code"; exit 1; }
  glue="$glue $out.extern.a"
fi
[ $# -gt 0 ] || set -- -O2
"$CLANG" "$@" -Wno-override-module "$out.ll" $glue $libs "$here/build/libedoxart.a" -o "$out"
