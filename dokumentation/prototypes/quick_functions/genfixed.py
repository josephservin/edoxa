# The tables of edoxac/runtime/fixed.h, from whole numbers: prints runtime/fixed_tables.h, or with the argument "exp" or "trig" those of proofs/EdoxaProofs/FixedTables.lean and FixedTrigTables.lean.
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


def cis(i, bits):  # cos and sin of i / 2^bits
    c, s, t, n = 0, 0, one, 0
    while t:
        if n % 2:
            s += t if n % 4 == 1 else -t
        else:
            c += t if n % 4 == 0 else -t
        n += 1
        t = (t * i >> bits) // n
    return c, s


def arccot(n):
    t = one * (1 << 64) // n
    s, k = t, 1
    while t:
        t //= n * n
        s += -(t // (2 * k + 1)) if k % 2 else t // (2 * k + 1)
        k += 1
    return s


quarter = 4 * arccot(5) - arccot(239)
log2 = sum((one << 64 >> k) // k for k in range(1, W + GUARD + 65))
exps = [("Exp%d" % (1 << b), "e^(i/%d) / 2" % (1 << b), [e(i, b) >> (GUARD + 1) for i in range(23 if b == 5 else 32)]) for b in (5, 10, 15)]

trigs = [("%s%d" % (f, 1 << b), "%s(i/%d) / 2" % (f.lower(), 1 << b), [cis(i, b)[f == "Sin"] >> (GUARD + 1) for i in range(26 if b == 5 else 32)]) for b in (5, 10, 15) for f in ("Sin", "Cos")]


def limbs(v, n):
    return ["0x%016x" % (v >> 64 * i & (1 << 64) - 1) for i in range(n)]


def lean(name, what, v):
    print("/-- %s * 2^%d -/\ndef fixed%s : List Nat := [" % (what, W, name))
    print(",\n".join("  0x%0*x" % (W // 4, x) for x in v) + "]")


if sys.argv[1:] == ["exp"]:
    for name, what, v in exps:
        lean(name[3:], what, v)
    print("/-- log 2 * 2^%d -/\ndef logTwoFixed : Nat :=\n  0x%0*x" % (W + 64, W // 4 + 16, log2 >> GUARD))
    W = 4900
    one = 1 << (W + GUARD)
    print("/-- e^(1/32768) * 2^4900 -/\ndef expStep : Nat :=\n  0x%x" % (e(1, 15) >> GUARD))
elif sys.argv[1:] == ["trig"]:
    for name, what, v in trigs:
        lean(name, what, v)
    print("/-- pi/4 * 2^%d -/\ndef quarterFixed : Nat :=\n  0x%0*x" % (W + 64, W // 4 + 16, quarter >> GUARD))
    W = 4900
    one = 1 << (W + GUARD)
    c, s = cis(1, 15)
    print("/-- sin (1/32768) * 2^4900 and cos (1/32768) * 2^4900 -/\ndef sinFirst : Nat :=\n  0x%x\ndef cosFirst : Nat :=\n  0x%x" % (s >> GUARD, c >> GUARD))
else:
    print("""#pragma once
// The numbers of fixed.h with %d bits, cut off after the last digit; the lowest limb first. A shorter number takes the upper limbs. proofs/EdoxaProofs/FixedTables.lean and FixedTrigTables.lean
// have the same and prove that they are right; proofs/check.sh compares the texts. dokumentation/prototypes/quick_functions/genfixed.py makes this file.
#include <cstdint>

namespace fixed {
""" % W)
    def table(name, what, v):
        print("// %s\ninline constexpr uint64_t %s[%d][%d] = {" % (what, name, len(v), LIMBS))
        print(",\n".join("    {%s}" % ", ".join(limbs(x, LIMBS)) for x in v) + "};")
    for t in exps:
        table(*t)
    print("// log 2, with one limb more\ninline constexpr uint64_t Log2[%d] = {\n    %s};" % (LIMBS + 1, ", ".join(limbs(log2 >> GUARD, LIMBS + 1))))
    for t in trigs:
        table(*t)
    print("// pi/4, with one limb more\ninline constexpr uint64_t Quarter[%d] = {\n    %s};" % (LIMBS + 1, ", ".join(limbs(quarter >> GUARD, LIMBS + 1))))
    print("\n} // namespace fixed")
