#!/bin/sh
# functions_test needs the private names of lib/precise_reals.edoxa: makes a copy of the library with these open, and one of the test beside it,
# in the directory $1, and prints the name of the latter. For run.sh and explain.sh
cd "$(dirname "$0")/.." || exit 2
mkdir -p "$1" && cp tests/functions_test.edoxa "$1/" || exit 1
sed -e 's/^module precise_reals/module precise_open/' -e '/^repeats /d' -e 's/^\( *\)private /\1/' lib/precise_reals.edoxa > "$1/precise_open.edoxa" || exit 1
echo "$1/functions_test.edoxa"
