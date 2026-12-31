# The tables of edoxac/runtime/fixed.h, from whole numbers: prints runtime/fixed_tables.h, or with the argument "exp" those of proofs/EdoxaProofs/FixedTables.lean.
import sys
LIMBS = 72
W = 64 * LIMBS
GUARD = 128
one = 1 << (W + GUARD)


def e(i, bits):  # e^(i / 2^bits)
    t = s = one
    n = 1
    while t:
        t = (t * i >> bits) // n
        s += t
        n += 1
    return s


log2 = sum((one << 64 >> k) // k for k in range(1, W + GUARD + 65))
exps = [("Exp%d" % (1 << b), "e^(i/%d) / 2" % (1 << b), [e(i, b) >> (GUARD + 1) for i in range(23 if b == 5 else 32)]) for b in (5, 10, 15)]


def limbs(v, n):
    return ["0x%016x" % (v >> 64 * i & (1 << 64) - 1) for i in range(n)]


if len(sys.argv) > 1:
    for name, what, v in exps:
        print("/-- %s * 2^%d -/\ndef fixed%s : List Nat := [" % (what, W, name[3:]))
        print(",\n".join("  0x%0*x" % (W // 4, x) for x in v) + "]")
    print("/-- log 2 * 2^%d -/\ndef logTwoFixed : Nat :=\n  0x%0*x" % (W + 64, W // 4 + 16, log2 >> GUARD))
    W = 4900
    one = 1 << (W + GUARD)
    print("/-- e^(1/32768) * 2^4900 -/\ndef expStep : Nat :=\n  0x%x" % (e(1, 15) >> GUARD))
else:
    print("""#pragma once
// The numbers of fixed.h with %d bits, cut off after the last digit; the lowest limb first. A shorter number takes the upper limbs. proofs/EdoxaProofs/FixedTables.lean
// has the same and proves that they are right; proofs/check.sh compares the texts. dokumentation/prototypes/quick_functions/genfixed.py makes this file.
#include <cstdint>

namespace fixed {
""" % W)
    for name, what, v in exps:
        print("// %s\ninline constexpr uint64_t %s[%d][%d] = {" % (what, name, len(v), LIMBS))
        print(",\n".join("    {%s}" % ", ".join(limbs(x, LIMBS)) for x in v) + "};")
    print("// log 2, with one limb more\ninline constexpr uint64_t Log2[%d] = {\n    %s};" % (LIMBS + 1, ", ".join(limbs(log2 >> GUARD, LIMBS + 1))))
    print("\n} // namespace fixed")
