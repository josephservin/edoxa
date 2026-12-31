# The tables of edoxac/runtime/quick256.h, from whole numbers: prints runtime/quick256_tables.h, or with the argument "exp" or "trig" those of
# proofs/EdoxaProofs/QuickExp256.lean or QuickTrig256.lean. The prototype's own tables (tables256.h) are the same for exp, in another order.
import sys
W = 400
one = 1 << W


def e(num, den):
    t = s = one
    n = 1
    while t:
        t = t * num // (den * n)
        s += t
        n += 1
    return s


def trig(num, den, n):  # the sine from n = 1, the cosine from n = 0
    t = one if n == 0 else one * num // den
    s = 0
    sign = 1
    while t:
        s += sign * t
        sign = -sign
        t = t * num * num // (den * den * (n + 1) * (n + 2))
        n += 2
    return s


def odd(k):  # 1/k + 1/(3 k^3) + ...
    s = 0
    n = 0
    while True:
        t = one // ((2 * n + 1) * k ** (2 * n + 1))
        if not t:
            return s
        s += t
        n += 1


def arc(k):  # arctan (1/k)
    s = 0
    n = 0
    while True:
        t = one // ((2 * n + 1) * k ** (2 * n + 1))
        if not t:
            return s
        s += -t if n & 1 else t
        n += 1


def fact(n):
    return 1 if n < 2 else n * fact(n - 1)


cut = lambda v, n: v >> W - n
exps = [
    ("Exp32", "exps32", "e^(i/32) * 2^255", [cut(e(i, 32), 255) for i in range(23)]),
    ("Exp1024", "exps1024", "e^(i/1024) * 2^255", [cut(e(i, 1024), 255) for i in range(32)]),
    ("Exp32768", "exps32768", "e^(i/32768) * 2^255", [cut(e(i, 32768), 255) for i in range(32)]),
    ("Inverses", "inverses256", "2^256 / q!, from q = 2 on", [(1 << 256) // fact(q) for q in range(2, 15)]),
    ("Log2", "logTwo320", "log 2 * 2^320", cut(2 * odd(3), 320)),
]
trigs = [
    ("Sin32", "sines32", "sin (i/32) * 2^255", [cut(trig(i, 32, 1), 255) for i in range(26)]),
    ("Cos32", "cosines32", "cos (i/32) * 2^255", [cut(trig(i, 32, 0), 255) for i in range(26)]),
    ("Sin1024", "sines1024", "sin (j/1024) * 2^255", [cut(trig(j, 1024, 1), 255) for j in range(32)]),
    ("Cos1024", "cosines1024", "cos (j/1024) * 2^255", [cut(trig(j, 1024, 0), 255) for j in range(32)]),
    ("OddInverses", "oddInverses", "2^256 / q!, for q = 3, 5, ..., 19", [(1 << 256) // fact(q) for q in range(3, 20, 2)]),
    ("Quarter", "quarter320", "pi / 4 * 2^320", cut(4 * arc(5) - arc(239), 320)),
]
limbs = lambda v, n: ["0x%016x" % (v >> 64 * i & (1 << 64) - 1) for i in range(n)]
out = []
if len(sys.argv) > 1:
    for _, name, what, v in exps if sys.argv[1] == "exp" else trigs:
        out.append("/-- %s -/" % what.replace(" * ", " "))
        if isinstance(v, int):
            out.append("def %s : Nat := 0x%080x" % (name, v))
        else:
            out.append("def %s : List Nat := [" % name)
            out += ["  0x%064x" % x + ("," if i < len(v) - 1 else "]") for i, x in enumerate(v)]
else:
    out.append("""#pragma once
// The numbers of quick256.h, cut off after the last digit. proofs/EdoxaProofs/QuickExp256.lean and QuickTrig256.lean have the same and prove that they are
// right; proofs/check.sh compares the texts. dokumentation/prototypes/quick_functions/gen256.py makes this file.
#include <cstdint>

namespace quick256 {

struct Quad { // a number of 256 bits, the lowest limb first
  uint64_t v[4];
};
constexpr Quad Q(uint64_t a, uint64_t b, uint64_t c, uint64_t d) { return {{d, c, b, a}}; } // the highest limb first
""")
    for name, _, what, v in exps + trigs:
        if isinstance(v, int):
            out.append("// %s, the lowest limb first" % what)
            out.append("inline constexpr uint64_t %s[5] = {%s};" % (name, ", ".join(limbs(v, 5))))
        else:
            out.append("// " + what)
            out.append("inline constexpr Quad %s[%d] = {" % (name, len(v)))
            out += ["    Q(%s)" % ", ".join(reversed(limbs(x, 4))) + ("," if i < len(v) - 1 else "};") for i, x in enumerate(v)]
    out.append("\n} // namespace quick256")
print("\n".join(out))
