// Integers of any size (lib/integers.edoxa) and, below, fractions of them
// (lib/rationals.edoxa).
//
// An integer that fits in 64 bits is the cell of an int, and always: termOf makes no
// other. Compiled code computes with two such integers itself (inlineForeign in
// codegen.cc). A longer one is the structure $big with one string, which no program can
// write: the limbs of the magnitude as mag.h has them, the lowest first and the highest
// not 0, and a last byte for the sign (1: negative, 2: not). So equal numbers have equal
// strings, and unification, maps and copies need to know nothing of it; the standard order
// (compareTerms) asks compareBig. Sums, differences and products read the limbs where they
// are (View) and write into the new string (roomOf, finish). The other operations work on
// copies outside the heap (get, termOf).
#include "ball128.h"
#include "box_long.h"
#include "fixed.h"
#include "mag.h"
#include "quick.h"
#include "quick256.h"
#include "rt.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <numeric>
#include <vector>

#define EDOXA_FN extern "C" int32_t

namespace {

using namespace mag;
struct Big {
  bool neg = false; // not of zero
  Mag m;
};
const size_t MaxLimbs = (size_t)1 << 25; // 2^31 bits

Big ofInt(int64_t i) {
  Big b;
  b.neg = i < 0;
  b.m = ofLimb(i < 0 ? 0 - (uint64_t)i : (uint64_t)i);
  return b;
}

Big add(const Big &a, const Big &b, bool minus) {
  bool bneg = b.neg != minus;
  Big r;
  if (a.neg == bneg) {
    r.m = addMag(a.m, b.m);
    r.neg = a.neg;
  } else {
    int c = cmpMag(a.m, b.m);
    r.m = c < 0 ? subMag(b.m, a.m) : subMag(a.m, b.m);
    r.neg = c < 0 ? bneg : a.neg;
  }
  r.neg = r.neg && !r.m.empty();
  return r;
}

Big mul(const Big &a, const Big &b) {
  if (a.m.size() + b.m.size() > MaxLimbs) {
    edoxa_fatal("the integer is too large");
  }
  Big r;
  r.m = mulMag(a.m, b.m);
  r.neg = a.neg != b.neg && !r.m.empty();
  return r;
}

Big power(Big b, uint64_t e) {
  size_t bits = bitsOf(b.m); // 2^(bits - 1) =< b
  if (bits > 1 && (Wide)(bits - 1) * e >= 64 * MaxLimbs) {
    edoxa_fatal("the integer is too large");
  }
  Big r = ofInt(1);
  while (e) {
    if (e & 1) {
      r = mul(r, b);
    }
    if (e >>= 1) {
      b = mul(b, b);
    }
  }
  return r;
}

// The structure behind t; an error if it has no value yet
edoxaTerm *bytesOf(edoxaTerm *t) {
  t = deref(t);
  if (!isBig(t)) {
    edoxa_fatal(t->tag == T_REF ? "instantiation error: an integer is needed, but the argument is an unbound variable"
                                : "expected an integer, found " + showTerm(t));
  }
  return deref(t->args()[0]);
}

// The limbs of an integer where they are. A short one has its limb here
struct View {
  const Limb *p;
  size_t n;
  bool neg;
  Limb own;
  explicit View(edoxaTerm *t) {
    t = deref(t);
    if (t->tag == T_INT) {
      neg = t->i < 0;
      own = neg ? 0 - (Limb)t->i : (Limb)t->i;
      n = own != 0;
      p = &own;
      return;
    }
    std::string_view s = strView(bytesOf(t));
    p = (const Limb *)s.data();
    n = s.size() / 8;
    neg = s.back() == 1;
  }
  View(const View &) = delete;
};
Big get(edoxaTerm *t) {
  View v(t);
  Big b;
  b.neg = v.neg;
  b.m.append(v.p, v.p + v.n);
  return b;
}
// A new string with room for n limbs, at p
edoxaTerm *roomOf(size_t n, Limb *&p) {
  char *c;
  edoxaTerm *t = stringRoom(8 * n + 1, c);
  p = (Limb *)c;
  return t;
}
bool isShort(const Limb *p, size_t n, bool neg) { return !n || (n == 1 && p[0] <= (uint64_t)INT64_MAX + neg); }
edoxaTerm *shortOf(const Limb *p, size_t n, bool neg) { return edoxa_int(!n ? 0 : (int64_t)(neg ? 0 - p[0] : p[0])); }
// The integer whose n limbs were written into t, at p
edoxaTerm *finish(edoxaTerm *t, Limb *p, size_t n, bool neg) {
  const size_t had = n;
  while (n && !p[n - 1]) {
    --n;
  }
  if (isShort(p, n, neg)) {
    return shortOf(p, n, neg);
  }
  if (n < had - had / 4 && had > 8) { // do not keep much more than is needed
    Limb *q;
    edoxaTerm *u = roomOf(n, q);
    memcpy(q, p, 8 * n);
    t = u;
    p = q;
  }
  t->arity = (int32_t)(8 * n + 1);
  ((char *)p)[8 * n] = neg ? 1 : 2;
  edoxaTerm *a[1] = {t};
  return structOf(EDOXA_CTOR("$big", 0), 1, a);
}
edoxaTerm *termOf(const Big &b) {
  if (isShort(b.m.data(), b.m.size(), b.neg)) {
    return shortOf(b.m.data(), b.m.size(), b.neg);
  }
  Limb *p;
  edoxaTerm *t = roomOf(b.m.size(), p);
  memcpy(p, b.m.data(), 8 * b.m.size());
  return finish(t, p, b.m.size(), b.neg);
}
int cmpView(const View &a, const View &b) { return a.n != b.n ? (a.n < b.n ? -1 : 1) : cmpN(a.p, b.p, a.n); }
// a + b, or a - b. own: 1 if nothing else uses s, 2 if nothing else uses t, 3 for both: they came from addTerms or mulTerms,
// and the sum may take their place
edoxaTerm *addTerms(edoxaTerm *s, edoxaTerm *t, bool minus, int own = 0) {
  View x(s), y(t);
  bool yneg = y.neg != minus;
  const bool swap = x.n < y.n || (x.neg != yneg && cmpView(x, y) < 0);
  const View &a = swap ? y : x, &b = swap ? x : y;
  bool neg = swap ? yneg : x.neg;
  const bool inPlace = own & (swap ? 2 : 1) && a.p != &a.own;
  Limb *r;
  edoxaTerm *out;
  if (inPlace) {
    out = bytesOf(swap ? t : s);
    r = const_cast<Limb *>(a.p);
  } else {
    out = roomOf(a.n + 1, r);
  }
  const bool minusMag = x.neg != yneg;
  Limb c = minusMag ? subN(r, a.p, b.p, b.n) : addN(r, a.p, b.p, b.n);
  size_t i = b.n;
  for (; c && i < a.n; ++i) {
    const Limb was = a.p[i];
    r[i] = minusMag ? was - 1 : was + 1;
    c = minusMag ? !was : !r[i];
  }
  if (!inPlace) {
    memcpy(r + i, a.p + i, 8 * (a.n - i));
  }
  if (minusMag || !c) {
    return finish(out, r, a.n, neg);
  }
  if (inPlace) { // it has no room for one more
    Limb *q;
    out = roomOf(a.n + 1, q);
    memcpy(q, r, 8 * a.n);
    r = q;
  }
  r[a.n] = c;
  return finish(out, r, a.n + 1, neg);
}
Limb mulLimb(Limb *r, const Limb *a, size_t n, Limb x) { // r = a * x; the limb above
  if (!(x & (x - 1))) { // a power of 2
    int k = __builtin_ctzll(x);
    if (!k) {
      memcpy(r, a, 8 * n);
      return 0;
    }
    r[0] = a[0] << k;
    for (size_t i = 1; i < n; ++i) {
      r[i] = a[i] << k | a[i - 1] >> (64 - k);
    }
    return a[n - 1] >> (64 - k);
  }
  return mulN(r, a, n, x);
}
edoxaTerm *mulTerms(edoxaTerm *s, edoxaTerm *t) {
  View x(s), y(deref(s) == deref(t) ? s : t);
  if (!x.n || !y.n) {
    return edoxa_int(0);
  }
  if (x.n + y.n > MaxLimbs) {
    edoxa_fatal("the integer is too large");
  }
  Limb *r;
  edoxaTerm *out = roomOf(x.n + y.n, r);
  size_t i = 0, j = 0;
  while (!x.p[i]) {
    ++i;
  }
  while (!y.p[j]) {
    ++j;
  }
  std::fill(r, r + i + j, 0);
  size_t an = x.n - i, bn = y.n - j, n = std::min(an, bn);
  Mag tmp;
  if (n >= KaratsubaFrom) {
    tmp.resize(roomFor(std::min(std::max(an, bn), n + n / 2)));
  }
  if (n == 1) {
    const Limb *p = an == 1 ? y.p + j : x.p + i;
    r[x.n + y.n - 1] = mulLimb(r + i + j, p, std::max(an, bn), an == 1 ? x.p[i] : y.p[j]);
    return finish(out, r, x.n + y.n, x.neg != y.neg);
  }
  mulAny(r + i + j, x.p + i, an, x.p == y.p ? x.p + i : y.p + j, bn, tmp.data());
  return finish(out, r, x.n + y.n, x.neg != y.neg);
}
int32_t ret(edoxaTerm *out, const Big &b) { return edoxa_unify(out, termOf(b)); }

const Limb TenTo18 = 1000000000000000000;

// The number that the digits s write; false if there are none, or something else
bool digits(std::string_view s, Mag &m) {
  if (s.empty()) {
    return false;
  }
  for (size_t i = 0; i < s.size();) {
    Limb part = 0, scale = 1;
    for (; i < s.size() && scale < TenTo18; ++i, scale *= 10) {
      if (s[i] < '0' || s[i] > '9') {
        return false;
      }
      part = part * 10 + (Limb)(s[i] - '0');
    }
    for (auto &x : m) {
      Wide p = (Wide)x * scale + part;
      x = (Limb)p;
      part = (Limb)(p >> 64);
    }
    if (part) {
      m.push_back(part);
    }
  }
  return true;
}
bool signOf(std::string_view &s) { // takes the sign off; is it negative?
  bool neg = !s.empty() && s[0] == '-';
  if (!s.empty() && (s[0] == '-' || s[0] == '+')) {
    s.remove_prefix(1);
  }
  return neg;
}

std::string decimal(Big b) {
  if (b.m.empty()) {
    return "0";
  }
  std::string s; // from the last digit
  while (!b.m.empty()) {
    Limb d = divSmall(b.m, TenTo18);
    for (int i = 0; i < 18 && (d || !b.m.empty()); ++i, d /= 10) {
      s += (char)('0' + d % 10);
    }
  }
  if (b.neg) {
    s += '-';
  }
  std::reverse(s.begin(), s.end());
  return s;
}

} // namespace

int compareBig(edoxaTerm *a, edoxaTerm *b) {
  a = deref(a), b = deref(b);
  if (a->tag == T_INT && b->tag == T_INT) {
    return a->i < b->i ? -1 : a->i > b->i;
  }
  View x(a), y(b);
  return x.neg != y.neg ? (x.neg ? -1 : 1) : x.neg ? cmpView(y, x) : cmpView(x, y);
}

bool isBig(const edoxaTerm *t) {
  return t->tag == T_STRUCT && t->arity == 1 && t->cid == EDOXA_CTOR("$big", 0);
}
bool isNegativeBig(edoxaTerm *t) { return isBig(t) && strView(bytesOf(t)).back() == 1; } // of a long one
std::string showBig(edoxaTerm *t) { return decimal(get(t)); }

// The cell of an int is a short integer. Compiled code makes it itself (inlineInteger in codegen.cc)
EDOXA_FN edoxa_big_of_int_n(int64_t i, edoxaTerm **out) {
  *out = edoxa_int(i);
  return 1;
}
EDOXA_FN edoxa_big_of_int(edoxaTerm **a) {
  edoxaTerm *t = deref(a[0]);
  return ret(a[1], ofInt(edoxa_int_value(t)));
}
// fails if the number has more than 64 bits
EDOXA_FN edoxa_big_to_int(edoxaTerm **a) {
  edoxaTerm *t = deref(a[0]);
  if (t->tag != T_INT) {
    bytesOf(t); // or an error
    return 0;
  }
  return edoxa_unify(a[1], t);
}
EDOXA_FN edoxa_big_to_string(edoxaTerm **a) { return edoxa_unify(a[1], stringTerm(showBig(a[0]))); }
EDOXA_FN edoxa_big_of_string(edoxaTerm **a) {
  edoxaTerm *t = deref(a[0]);
  if (t->tag != T_STR) {
    edoxa_fatal("instantiation error: a string is needed");
  }
  std::string_view s = strView(t);
  Big b;
  bool neg = signOf(s);
  if (!digits(s, b.m)) {
    return 0;
  }
  b.neg = neg && !b.m.empty();
  return ret(a[1], b);
}
// the nearest real
EDOXA_FN edoxa_big_to_float(edoxaTerm **a) {
  Big b = get(a[0]);
  double d = 0;
  if (!b.m.empty()) {
    // the 64 highest bits, and in the lowest whether anything was cut off
    size_t bits = bitsOf(b.m), cut = bits > 64 ? bits - 64 : 0;
    uint64_t u = shiftRight(b.m, cut)[0] | anyBelow(b.m, cut);
    d = cut > 2000 ? INFINITY : ldexp((double)u, (int)cut);
    if (std::isinf(d)) {
      edoxa_fatal("the integer does not fit a real");
    }
  }
  return edoxa_unify(a[1], edoxa_float(b.neg ? -d : d));
}

// f_n gives the result, for compiled code that binds no variable to it (nativeRuntime in front.cc); f unifies it
static bool bothShort(edoxaTerm *&a, edoxaTerm *&b) {
  a = deref(a), b = deref(b);
  return a->tag == T_INT && b->tag == T_INT;
}
#define EDOXA_OPERATION(name)                                                                                          \
  EDOXA_FN name(edoxaTerm **a) {                                                                                       \
    edoxaTerm *r;                                                                                                      \
    name##_n(a[0], a[1], &r);                                                                                          \
    return edoxa_unify(a[2], r);                                                                                       \
  }
EDOXA_FN edoxa_big_add_n(edoxaTerm *a, edoxaTerm *b, edoxaTerm **out) {
  int64_t v;
  *out = bothShort(a, b) && !__builtin_add_overflow(a->i, b->i, &v) ? edoxa_int(v) : addTerms(a, b, false);
  return 1;
}
EDOXA_FN edoxa_big_sub_n(edoxaTerm *a, edoxaTerm *b, edoxaTerm **out) {
  int64_t v;
  *out = bothShort(a, b) && !__builtin_sub_overflow(a->i, b->i, &v) ? edoxa_int(v) : addTerms(a, b, true);
  return 1;
}
EDOXA_FN edoxa_big_mul_n(edoxaTerm *a, edoxaTerm *b, edoxaTerm **out) {
  if (int64_t v; bothShort(a, b) && !__builtin_mul_overflow(a->i, b->i, &v)) {
    *out = edoxa_int(v);
    return 1;
  }
  *out = mulTerms(a, b);
  return 1;
}
// The same for an argument that nothing else uses (own, see addTerms), as R * 2 in R * 2 + 3
EDOXA_FN edoxa_big_add_own(edoxaTerm *a, edoxaTerm *b, edoxaTerm **out, int32_t own) {
  int64_t v;
  *out = bothShort(a, b) && !__builtin_add_overflow(a->i, b->i, &v) ? edoxa_int(v) : addTerms(a, b, false, own);
  return 1;
}
EDOXA_FN edoxa_big_sub_own(edoxaTerm *a, edoxaTerm *b, edoxaTerm **out, int32_t own) {
  int64_t v;
  *out = bothShort(a, b) && !__builtin_sub_overflow(a->i, b->i, &v) ? edoxa_int(v) : addTerms(a, b, true, own);
  return 1;
}
EDOXA_OPERATION(edoxa_big_add)
EDOXA_OPERATION(edoxa_big_sub)
EDOXA_OPERATION(edoxa_big_mul)

// lib/big_buffers.edoxa: the digits to the base 2^k, the lowest first
static int64_t digitBits(edoxaTerm *t, const char *who) {
  int64_t k = edoxa_int_value(t);
  if (k < 1 || k > 63) {
    edoxa_fatal(std::string(who) + ": digits have from 1 to 63 bits, not " + std::to_string(k));
  }
  return k;
}
EDOXA_FN edoxa_buf_of_big(edoxaTerm **a) {
  Big z = get(a[0]);
  size_t k = (size_t)digitBits(a[1], "big_to_buffer"), len = z.m.size();
  int64_t n;
  int64_t *w = bufferWords(a[2], n);
  size_t need = (bitsOf(z.m) + k - 1) / k;
  if (z.neg || need > (size_t)n) {
    edoxa_fatal(z.neg ? "big_to_buffer: the number is negative"
                      : "big_to_buffer: " + std::to_string(need) + " digits do not fit a buffer of " + std::to_string(n));
  }
  const Limb mask = ((Limb)1 << k) - 1;
  for (size_t i = 0; i < need; ++i) {
    size_t at = i * k / 64, by = i * k % 64;
    Limb x = z.m[at] >> by;
    if (by + k > 64 && at + 1 < len) {
      x |= z.m[at + 1] << (64 - by);
    }
    w[i] = (int64_t)(x & mask);
  }
  std::fill(w + need, w + n, 0);
  return 1;
}
// ... and back: the words are numbers from 0 to 2^64 - 1, so that they can hold sums
EDOXA_FN edoxa_buf_to_big(edoxaTerm **a) {
  size_t k = (size_t)digitBits(a[0], "buffer_to_big");
  int64_t n;
  const int64_t *w = bufferWords(a[1], n);
  while (n > 0 && w[n - 1] == 0) {
    --n;
  }
  if ((size_t)n > 64 * MaxLimbs / k) {
    edoxa_fatal("the integer is too large");
  }
  Big z;
  z.m = Mag((size_t)n * k / 64 + 3);
  const Limb mask = ((Limb)1 << k) - 1;
  Wide carry = 0;
  for (size_t bit = 0, i = 0; i < (size_t)n || carry; ++i, bit += k) {
    carry += i < (size_t)n ? (Limb)w[i] : 0;
    Limb x = (Limb)carry & mask;
    carry >>= k;
    size_t at = bit / 64, by = bit % 64;
    z.m[at] |= x << by;
    if (by + k > 64 && x >> (64 - by)) {
      z.m[at + 1] |= x >> (64 - by);
    }
  }
  trim(z.m);
  return ret(a[2], z);
}

static void divide(edoxaTerm *a, edoxaTerm *b, Big &x, Big &d, Big &q, Big &r) {
  x = get(a);
  d = get(b);
  if (d.m.empty()) {
    edoxa_fatal("integer division by zero");
  }
  divMag(x.m, d.m, q.m, r.m);
  q.neg = x.neg != d.neg && !q.m.empty();
  r.neg = x.neg && !r.m.empty();
}
// As for int: div cuts off the fraction, mod has the sign of the divisor
EDOXA_FN edoxa_big_div_n(edoxaTerm *a, edoxaTerm *b, edoxaTerm **out) {
  if (bothShort(a, b) && b->i != 0 && b->i != -1) { // the smallest int by -1 is too large for an int
    *out = edoxa_int(a->i / b->i);
    return 1;
  }
  if (View x(a), y(b); y.n == 1) {
    Limb *q;
    edoxaTerm *t = roomOf(x.n, q);
    divByLimb(q, x.p, x.n, y.p[0]);
    *out = finish(t, q, x.n, x.neg != y.neg);
    return 1;
  }
  Big x, d, q, r;
  divide(a, b, x, d, q, r);
  *out = termOf(q);
  return 1;
}
EDOXA_FN edoxa_big_mod_n(edoxaTerm *a, edoxaTerm *b, edoxaTerm **out) {
  if (bothShort(a, b) && b->i != 0 && b->i != -1) {
    int64_t r = a->i % b->i;
    *out = edoxa_int(r && (r < 0) != (b->i < 0) ? r + b->i : r);
    return 1;
  }
  if (View x(a), y(b); y.n == 1) {
    Limb r = divByLimb(nullptr, x.p, x.n, y.p[0]);
    r = r && x.neg != y.neg ? y.p[0] - r : r;
    if (isShort(&r, 1, y.neg)) {
      *out = shortOf(&r, r != 0, y.neg);
      return 1;
    }
  } else if (y.n > 1 && (x.n == y.n || x.n == y.n + 1)) { // most steps of Euclid's algorithm
    Limb *r, q;
    edoxaTerm *t = roomOf(y.n, r);
    if (divToLimb(r, x.p, x.n, y.p, y.n, q)) {
      if (x.neg != y.neg && std::any_of(r, r + y.n, [](Limb l) { return l != 0; })) {
        subN(r, y.p, r, y.n);
      }
      *out = finish(t, r, y.n, y.neg);
      return 1;
    }
  }
  Big x, d, q, r;
  divide(a, b, x, d, q, r);
  *out = termOf(!r.m.empty() && r.neg != d.neg ? add(r, d, false) : r);
  return 1;
}
EDOXA_OPERATION(edoxa_big_div)
EDOXA_OPERATION(edoxa_big_mod)
EDOXA_FN edoxa_big_gcd(edoxaTerm **a) {
  Big g;
  g.m = gcdMag(get(a[0]).m, get(a[1]).m);
  return ret(a[2], g);
}
EDOXA_FN edoxa_big_neg(edoxaTerm **a) { return ret(a[1], add(Big(), get(a[0]), true)); }
EDOXA_FN edoxa_big_abs(edoxaTerm **a) {
  Big b = get(a[0]);
  b.neg = false;
  return ret(a[1], b);
}
EDOXA_FN edoxa_big_min(edoxaTerm **a) { return edoxa_unify(a[2], compareBig(a[1], a[0]) < 0 ? a[1] : a[0]); }
EDOXA_FN edoxa_big_max(edoxaTerm **a) { return edoxa_unify(a[2], compareBig(a[0], a[1]) < 0 ? a[1] : a[0]); }
EDOXA_FN edoxa_big_pow(edoxaTerm **a) {
  int64_t e = edoxa_int_value(deref(a[1]));
  if (e < 0) {
    edoxa_fatal("the exponent of an integer is negative");
  }
  return ret(a[2], power(get(a[0]), (uint64_t)e));
}
// b * 2^k; for k < 0 rounded down, also below 0
static Big shifted(const Big &b, int64_t k) {
  size_t by = k < 0 ? 0 - (uint64_t)k : (uint64_t)k;
  if (b.m.empty() || !k) {
    return b;
  }
  Big r;
  if (k > 0) {
    if (by / 64 >= MaxLimbs || b.m.size() + by / 64 + 1 > MaxLimbs) {
      edoxa_fatal("the integer is too large");
    }
    r.m = shiftLeft(b.m, by);
  } else {
    r.m = shiftRight(b.m, by);
    if (b.neg && anyBelow(b.m, by)) {
      r.m = addMag(r.m, {1});
    }
  }
  r.neg = b.neg && !r.m.empty();
  return r;
}
EDOXA_FN edoxa_big_shift(edoxaTerm **a) { return ret(a[2], shifted(get(a[0]), edoxa_int_value(deref(a[1])))); }
EDOXA_FN edoxa_big_isqrt(edoxaTerm **a) {
  Big b = get(a[0]), s;
  if (b.neg) {
    edoxa_fatal("isqrt: the number is negative");
  }
  Mag rest;
  s.m = sqrtMag(b.m, rest);
  return ret(a[1], s);
}
EDOXA_FN edoxa_big_bits(edoxaTerm **a) {
  return edoxa_unify(a[1], edoxa_int((int64_t)bitsOf(get(a[0]).m)));
}
EDOXA_FN edoxa_big_lt_n(edoxaTerm *a, edoxaTerm *b) { return compareBig(a, b) < 0; }
EDOXA_FN edoxa_big_gt_n(edoxaTerm *a, edoxaTerm *b) { return compareBig(a, b) > 0; }
EDOXA_FN edoxa_big_le_n(edoxaTerm *a, edoxaTerm *b) { return compareBig(a, b) <= 0; }
EDOXA_FN edoxa_big_ge_n(edoxaTerm *a, edoxaTerm *b) { return compareBig(a, b) >= 0; }
EDOXA_FN edoxa_big_lt(edoxaTerm **a) { return compareBig(a[0], a[1]) < 0; }
EDOXA_FN edoxa_big_gt(edoxaTerm **a) { return compareBig(a[0], a[1]) > 0; }
EDOXA_FN edoxa_big_le(edoxaTerm **a) { return compareBig(a[0], a[1]) <= 0; }
EDOXA_FN edoxa_big_ge(edoxaTerm **a) { return compareBig(a[0], a[1]) >= 0; }

// ---------------------------------------------------------------------------
// Balls (lib/precise_reals.edoxa): the structure ball M R E is the numbers in [M - R, M + R] * 2^E. The operations take the
// number of bits that M may keep. Everything is rounded outwards. tests/ball_test.edoxa has the same operations in Edoxa, line
// by line, and compares: the results are the same to the last bit. That the result holds the right number is proved in
// proofs/EdoxaProofs/Ball.lean, for a model which proofs/check.sh compares with this code: change both together.

namespace {

struct Ball {
  Big m;
  Mag r;
  int64_t e = 0;
  bool isZero() const { return m.m.empty() && r.empty(); }
};

// approximate and limit know this text, and run again with more bits
[[noreturn]] void tooFew() { edoxa_fatal("precise: more bits are needed"); }

int64_t plus(int64_t a, int64_t b) {
  int64_t r;
  if (__builtin_add_overflow(a, b, &r)) {
    edoxa_fatal("integer overflow");
  }
  return r;
}
int64_t lengthOf(const Mag &m) { return (int64_t)bitsOf(m); }
Mag magnitudeShifted(Mag m, int64_t k) {
  Big b;
  b.m = std::move(m);
  return shifted(b, k).m;
}
Mag shiftedUp(const Mag &m, size_t by) { // m / 2^by, rounded up
  Mag r = shiftRight(m, by);
  return anyBelow(m, by) ? addMag(r, {1}) : r;
}

edoxaTerm *ballOf(edoxaTerm *t) {
  t = deref(t);
  if (t->tag != T_STRUCT || t->arity != 3) {
    edoxa_fatal(t->tag == T_REF ? "instantiation error: a precise is needed, but the argument is an unbound variable"
                                : "expected a precise, found " + showTerm(t));
  }
  return t;
}
// No ball has a larger exponent. So the sum or difference of two, with some lengths of numbers and of bits added, is an int64_t
// (proofs/EdoxaProofs/Ball.lean, "Exponents"). An overflow would give a wrong number, and nobody would notice
const int64_t MaxExponent = ((int64_t)1 << 62) - ((int64_t)1 << 40);
int64_t checkedExponent(int64_t e) {
  if (e > MaxExponent || e < -MaxExponent) {
    edoxa_fatal("precise: the number is too large or too close to 0");
  }
  return e;
}
Ball getBall(edoxaTerm *t) {
  t = ballOf(t);
  return {get(t->args()[0]), get(t->args()[1]).m, checkedExponent(edoxa_int_value(deref(t->args()[2])))};
}

// With a negative number of bits the operations only estimate how the error grows (trial in the library): it may be larger
// than the number, products of two errors are left out, and nothing is proven. 32 bits of the error count
void roundTrial(Ball &b, int64_t bits) {
  if (int64_t k = lengthOf(b.m.m) - bits; k > 0) {
    b.m = shifted(b.m, -k);
    b.r = addMag(shiftedUp(b.r, (size_t)k), {1});
    b.e = plus(b.e, k);
  }
  if (int64_t k = lengthOf(b.r) - 32; k > 0) {
    b.r = magnitudeShifted(addMag(shiftRight(b.r, (size_t)k), {1}), k);
  }
  const int64_t Most = 1 << 21; // more bits are not tried anyway
  if (b.e > Most || b.e < -Most || lengthOf(b.r) > Most) {
    tooFew();
  }
}

// b with at most so many bits, and 32 for the error. One that says next to nothing, wider than 1 and than half of its
// number, stops the run: its exponent could grow beyond all bounds
void roundTo(Ball &b, int64_t bits) {
  if (bits < 0) {
    return roundTrial(b, -bits);
  }
  int64_t k = std::max(lengthOf(b.m.m) - bits, lengthOf(b.r) - 32);
  if (k > 0) {
    bool exact = b.r.empty() && !anyBelow(b.m.m, (size_t)k);
    b.m = shifted(b.m, -k);
    b.r = exact ? Mag() : addMag(shiftedUp(b.r, (size_t)k), {1});
    b.e = plus(b.e, k);
  }
  if (!b.r.empty() && lengthOf(b.r) + b.e > 0 && cmpMag(addMag(b.r, b.r), b.m.m) >= 0) {
    tooFew();
  }
}

// Another ball gives its constructor; without one it is that of lib/precise_reals.edoxa
edoxaTerm *termOf(Ball b, edoxaTerm *like) {
  Big r;
  r.m = std::move(b.r);
  edoxaTerm *x[3];
  x[0] = termOf(b.m);
  x[1] = termOf(r);
  x[2] = edoxa_int(checkedExponent(b.e));
  return structOf(like ? ballOf(like)->cid : EDOXA_CTOR("ball", IncomparableIndex), 3, x);
}
edoxaTerm *roundedTerm(Ball b, int64_t bits, edoxaTerm *like) {
  roundTo(b, bits);
  return termOf(std::move(b), like);
}

void moveTo(Ball &b, int64_t e) { // the same with the exponent e, or a little wider
  if (!b.isZero()) {
    int64_t k = b.e - e;
    b.m = shifted(b.m, k);
    b.r = k >= 0 ? magnitudeShifted(std::move(b.r), k) : addMag(shiftedUp(b.r, (size_t)-k), {1});
  }
  b.e = e;
}

Ball addBalls(Ball x, Ball y, int64_t bits, bool minus) {
  y.m.neg = y.m.neg != minus && !y.m.m.empty();
  // Digits far below the last one of the result are cut off
  int64_t e = x.isZero()   ? y.e
              : y.isZero() ? x.e
                           : std::max(std::min(x.e, y.e), std::max(x.e + lengthOf(x.m.m), y.e + lengthOf(y.m.m)) - std::abs(bits) - 2);
  moveTo(x, e);
  moveTo(y, e);
  Ball z{add(x.m, y.m, false), addMag(x.r, y.r), e};
  roundTo(z, bits);
  return z;
}
edoxaTerm *addBalls(edoxaTerm *a, edoxaTerm *b, int64_t bits, bool minus) { return termOf(addBalls(getBall(a), getBall(b), bits, minus), a); }
Ball mulBalls(const Ball &x, const Ball &y, int64_t bits) {
  Ball z;
  z.m = mul(x.m, y.m);
  z.r = addMag(mulMag(x.m.m, y.r), mulMag(y.m.m, x.r));
  z.r = bits < 0 ? z.r : addMag(z.r, mulMag(x.r, y.r));
  z.e = plus(x.e, y.e);
  roundTo(z, bits);
  return z;
}
Ball squareBall(const Ball &x, int64_t bits) { // the same as mulBalls(x, x, bits), in less time
  Ball z;
  z.m = mul(x.m, x.m);
  z.r = mulMag(addMag(x.m.m, x.m.m), x.r);
  z.r = bits < 0 ? z.r : addMag(z.r, mulMag(x.r, x.r));
  z.e = plus(x.e, x.e);
  roundTo(z, bits);
  return z;
}
edoxaTerm *mulBalls(edoxaTerm *a, edoxaTerm *b, int64_t bits) {
  return termOf(deref(a) == deref(b) ? squareBall(getBall(a), bits) : mulBalls(getBall(a), getBall(b), bits), a);
}
// A positive number, about f * 2^e
struct Rough {
  double f;
  int64_t e;
};
Rough roughly(const Mag &m) { // cut off after 53 bits or more: too small by less than 2^-52 of it
  size_t n = m.size();
  double f = (double)(m[n - 1] >> 11) * 0x1p-53;
  int64_t e = 64 * (int64_t)n;
  if (f < 0x1p-11) { // few bits in the first limb
    f = (double)m[n - 1] * 0x1p-64 + (n > 1 ? (double)(m[n - 2] >> 11) * 0x1p-117 : 0);
  }
  return {f, e};
}
// The error of the quotient in divBalls, (|M| S + |N| R) 2^k / (|N| (|N| - S)) rounded up; or 0 if it is not plain from the first
// digits, which is rare. Exactly, it takes a product and a division with all digits, as much work as the quotient itself
uint64_t errorOfQuotient(const Ball &x, const Ball &y, int64_t k) {
  constexpr double Sure = 0x1p-44; // all errors here together are below 2^-46 of the result
  if (x.m.m.empty() || lengthOf(y.m.m) < 192 || y.r.size() > 1 || x.r.size() > 1 || (y.r.empty() && x.r.empty())) {
    return 0; // |N| - S is N, but for less than 2^-120 of it
  }
  const Rough n = roughly(y.m.m), m = roughly(x.m.m);
  const double r = x.r.empty() ? 0 : (double)x.r[0], s = y.r.empty() ? 0 : (double)y.r[0];
  // m s / n^2 and r / n, with their exponents made small again
  const int64_t e1 = m.e - 2 * n.e + k, e2 = k - n.e;
  if (std::abs(e1) > 900 || std::abs(e2) > 900) {
    return 0;
  }
  const double v = std::ldexp(m.f * s / (n.f * n.f), (int)e1) + std::ldexp(r / n.f, (int)e2);
  if (!(v > 0x1p-40 && v < 0x1p40)) {
    return 0;
  }
  const double low = std::ceil(v * (1 - Sure)), high = std::ceil(v * (1 + Sure));
  return low == high ? (uint64_t)low : 0;
}

// How many bits of a quotient mean something, if b is an operand: more of them would be work for nothing. The error of the quotient
// still has about 35 bits, more than roundTo leaves of it
int64_t goodBits(const Ball &b, int64_t bits) { return b.r.empty() ? bits : std::min(bits, lengthOf(b.m.m) - lengthOf(b.r) + 34); }

// The distance of (M +- R) / (N +- S) to M / N is at most (|M| S + |N| R) / (|N| (|N| - S))
Ball divBalls(const Ball &x, const Ball &y, int64_t bits) {
  Ball z;
  if (y.isZero() && bits > 0) {
    edoxa_fatal("division by zero");
  }
  if (bits < 0 ? y.m.m.empty() : cmpMag(y.m.m, y.r) <= 0) {
    tooFew();
  }
  int64_t k = std::max<int64_t>(0, (bits < 0 ? -bits : std::min(goodBits(x, bits), goodBits(y, bits))) + lengthOf(y.m.m) - lengthOf(x.m.m) + 2);
  Mag rest;
  divMag(magnitudeShifted(x.m.m, k), y.m.m, z.m.m, rest);
  z.m.neg = x.m.neg != y.m.neg && !z.m.m.empty();
  const uint64_t near = bits > 0 ? errorOfQuotient(x, y, k) : 0;
  Mag t = near ? Mag() : magnitudeShifted(addMag(mulMag(x.m.m, y.r), mulMag(y.m.m, x.r)), k);
  if (near) {
    z.r = {near};
  } else if (!t.empty()) { // divided, and rounded up
    Mag d = mulMag(y.m.m, bits < 0 ? y.m.m : subMag(y.m.m, y.r)), over;
    divMag(t, d, z.r, over);
    if (!over.empty()) {
      z.r = addMag(z.r, {1});
    }
  }
  if (!rest.empty()) { // the quotient was cut off by less than 1
    z.r = addMag(z.r, {1});
  }
  z.e = plus(plus(x.e, -y.e), -k);
  roundTo(z, bits);
  return z;
}
edoxaTerm *divBalls(const Ball &x, const Ball &y, int64_t bits, edoxaTerm *like) { return termOf(divBalls(x, y, bits), like); }

} // namespace

EDOXA_FN edoxa_ball_round(edoxaTerm **a) { return edoxa_unify(a[2], roundedTerm(getBall(a[0]), edoxa_int_value(deref(a[1])), a[0])); }
EDOXA_FN edoxa_ball_add(edoxaTerm **a) { return edoxa_unify(a[3], addBalls(a[0], a[1], edoxa_int_value(deref(a[2])), false)); }
EDOXA_FN edoxa_ball_sub(edoxaTerm **a) { return edoxa_unify(a[3], addBalls(a[0], a[1], edoxa_int_value(deref(a[2])), true)); }
EDOXA_FN edoxa_ball_mul(edoxaTerm **a) { return edoxa_unify(a[3], mulBalls(a[0], a[1], edoxa_int_value(deref(a[2])))); }
EDOXA_FN edoxa_ball_div(edoxaTerm **a) { return edoxa_unify(a[3], divBalls(getBall(a[0]), getBall(a[1]), edoxa_int_value(deref(a[2])), a[0])); }

namespace {
#include "functions.h"
} // namespace
#define FUNCTION(name, f) \
  EDOXA_FN name(edoxaTerm **a) { return edoxa_unify(a[2], termOf(functions::compute(f, getBall(a[0]), edoxa_int_value(deref(a[1]))), a[0])); }
FUNCTION(edoxa_ball_sqrt, 'v')
FUNCTION(edoxa_ball_exp, 'e')
FUNCTION(edoxa_ball_exp_long, 'E')
FUNCTION(edoxa_ball_log, 'l')
FUNCTION(edoxa_ball_log_long, 'L')
FUNCTION(edoxa_ball_sin, 's')
FUNCTION(edoxa_ball_cos, 'c')
FUNCTION(edoxa_ball_sin_near, 'x')
FUNCTION(edoxa_ball_cos_near, 'y')
FUNCTION(edoxa_ball_arctan, 'a')
FUNCTION(edoxa_ball_arctan_long, 'A')
FUNCTION(edoxa_ball_exp_pieces, 'P')
FUNCTION(edoxa_ball_exp_part, 'T')
FUNCTION(edoxa_ball_exp_part_256, 'W')
FUNCTION(edoxa_ball_exp_part_fixed, 'F')
FUNCTION(edoxa_ball_sin_part_fixed, 'G')
FUNCTION(edoxa_ball_cos_part_fixed, 'H')
FUNCTION(edoxa_ball_log_part_256, 'O')
FUNCTION(edoxa_ball_arctan_part_256, 'Q')
FUNCTION(edoxa_ball_sin_part_256, 'M')
FUNCTION(edoxa_ball_cos_part_256, 'N')
FUNCTION(edoxa_ball_sin_part, 'U')
FUNCTION(edoxa_ball_cos_part, 'V')
FUNCTION(edoxa_ball_sin_long, 'X')
FUNCTION(edoxa_ball_cos_long, 'Y')
FUNCTION(edoxa_ball_sin_pieces, 'S')
FUNCTION(edoxa_ball_cos_pieces, 'C')
#undef FUNCTION
EDOXA_FN edoxa_ball_pi(edoxaTerm **a) { return edoxa_unify(a[1], termOf(functions::pi(edoxa_int_value(deref(a[0]))), nullptr)); }

// The same for runtime/nodes.cc: the operation op (see rt.h) with bits
edoxaTerm *ballOperation(char op, edoxaTerm *x, edoxaTerm *y, int64_t bits, edoxaTerm *like) {
  switch (op) {
  case '+': return addBalls(x, y, bits, false);
  case '-': return addBalls(x, y, bits, true);
  case '*': return mulBalls(x, y, bits);
  case '/': return divBalls(getBall(x), getBall(y), bits, like);
  case 'q': { // the fraction x
    x = deref(x);
    return divBalls({get(x->args()[0]), {}, 0}, {get(x->args()[1]), {}, 0}, bits, like);
  }
  case 'i': return termOf(Ball{ofInt(edoxa_int_value(deref(x))), {}, 0}, like); // the int x
  case '~': case '|': {
    Ball b = getBall(x);
    b.m.neg = op == '~' && !b.m.neg && !b.m.m.empty();
    return termOf(std::move(b), like);
  }
  }
  edoxa_fatal("no operation of balls");
}
// The rational t as a ball: a point if the denominator is a power of 2, but for what does not go into the bits
static Ball ballOfRat(edoxaTerm *t, int64_t bits) {
  t = deref(t);
  Ball n{get(t->args()[0]), {}, 0}, d{get(t->args()[1]), {}, 0};
  if (int64_t k = lengthOf(d.m.m) - 1; !anyBelow(d.m.m, (size_t)k)) {
    n.e = -k;
    roundTo(n, bits);
    return n;
  }
  return divBalls(n, d, bits);
}
Ball64 shortBallOf(edoxaTerm *t) {
  t = deref(t);
  Ball b;
  if (isRat(t)) {
    b = ballOfRat(t, 60);
  } else {
    b = {get(t->args()[0]), get(t->args()[1]).m, edoxa_int_value(deref(t->args()[2]))};
    roundTo(b, 60);
  }
  if (b.e != (int32_t)b.e) {
    edoxa_fatal("a number is too large or too close to 0");
  }
  return {b.m.m.empty() ? 0 : b.m.m[0], b.r.empty() ? 0 : (uint32_t)b.r[0], (int32_t)b.e, b.m.neg};
}
edoxaTerm *ballOfFraction(int64_t n, int64_t d, int64_t bits, edoxaTerm *like) {
  return d == 1 ? termOf(Ball{ofInt(n), {}, 0}, like) : divBalls({ofInt(n), {}, 0}, {ofInt(d), {}, 0}, bits, like);
}

// The balls of a run (nodes.cc), as words in the heap (RawHead in rt.h). An operation overwrites the ball that its place had, so a long run leaves no garbage. The terms stay out of it
namespace {
#include "trial.h"
#include "raw.h"
Ball unpack(const BallArg &a) {
  if (!a.words) {
    return {ofInt(a.whole), {}, 0};
  }
  if (a.words[4] == trial::Float) {
    return trial::whole(trial::load(a));
  }
  const uint64_t *w = a.words, *m = w + RawHead, *r = m + w[3];
  Ball b;
  b.m.m = Mag(m, m + w[3]);
  b.m.neg = w[2];
  b.r = Mag(r, r + w[4]);
  b.e = (int64_t)w[1];
  return b;
}
uint64_t *pack(const Ball &b, uint64_t *room) {
  checkedExponent(b.e);
  const size_t need = b.m.m.size() + b.r.size();
  if (!room || room[0] < need) {
    room = (uint64_t *)heapAlloc(H_DATA, (RawHead + need) * sizeof(uint64_t));
    room[0] = need;
  }
  room[1] = (uint64_t)b.e;
  room[2] = b.m.neg;
  room[3] = b.m.m.size();
  room[4] = b.r.size();
  std::copy(b.r.begin(), b.r.end(), std::copy(b.m.m.begin(), b.m.m.end(), room + RawHead));
  return room;
}
} // namespace
uint64_t *rawOperation(char op, const BallArg &x, const BallArg &y, int64_t bits, uint64_t *room) {
  if (bits < 0) {
    Trial a = trial::load(x);
    switch (op) {
    case '+': case '-': return trial::store(trial::add(a, trial::load(y), op == '-'), room);
    case '*': return trial::store(trial::multiply(a, trial::load(y)), room);
    case '/': return trial::store(trial::divide(a, trial::load(y)), room);
    case '~': case '|': a.neg = op == '~' && !a.neg && a.m; return trial::store(a, room);
    }
  }
  // The words of an operand are read before the result is written, so it may take their place
  if (uint64_t *z = op == '*' ? raw::multiply(x, y, bits, room) : op == '+' || op == '-' ? raw::add(x, y, op == '-', bits, room) : nullptr) {
    return z;
  }
  switch (op) {
  case '+': return pack(addBalls(unpack(x), unpack(y), bits, false), room);
  case '-': return pack(addBalls(unpack(x), unpack(y), bits, true), room);
  case '*': return pack(x.words && x.words == y.words ? squareBall(unpack(x), bits) : mulBalls(unpack(x), unpack(y), bits), room);
  case '/': return pack(divBalls(unpack(x), unpack(y), bits), room);
  case '~': case '|': {
    Ball b = unpack(x);
    b.m.neg = op == '~' && !b.m.neg && !b.m.m.empty();
    return pack(b, room);
  }
  }
  edoxa_fatal("no operation of balls");
}
uint64_t *rawFunction(char f, const BallArg &x, int64_t bits, uint64_t *room) { return pack(functions::compute(f, unpack(x), bits), room); }
bool shortFunction(char f, const Ball128 &x, int64_t bits, Ball128 &z) { return functions::shortCase(f, x, bits, z); }
bool firstFunction(char f, const Ball64 &x, Ball64 &z) { return functions::firstCase(f, x, z); }
uint64_t *rawFraction(int64_t n, int64_t d, int64_t bits, uint64_t *room) { return pack(divBalls({ofInt(n), {}, 0}, {ofInt(d), {}, 0}, bits), room); }
uint64_t *rawOfBall(edoxaTerm *ball, uint64_t *room) { return pack(getBall(ball), room); }
edoxaTerm *ballOfRaw(const uint64_t *words) { return termOf(unpack({words, 0}), nullptr); }

edoxaTerm *ballImage(edoxaTerm *h, edoxaTerm *m, edoxaTerm *x, int64_t bits, bool cut) {
  Ball z = addBalls(mulBalls(ballOfRat(h, bits), getBall(x), bits), ballOfRat(m, bits), bits, false);
  if (cut && lengthOf(addMag(z.m.m, z.r)) + z.e > 0) {
    return nullptr;
  }
  return termOf(std::move(z), x);
}
int64_t ballErrorBits(edoxaTerm *t) { // the error is below 2^this; INT64_MIN for a point
  Ball b = getBall(t);
  return b.r.empty() ? INT64_MIN : lengthOf(b.r) + b.e;
}

// ---------------------------------------------------------------------------
// Fractions: the structure $rat with two integers in lowest terms, the second one
// positive. So equal numbers are equal terms; only the order needs compareRat.

namespace {

struct Rat {
  Big n, d;
};

edoxaTerm *ratOf(edoxaTerm *t) {
  t = deref(t);
  if (!isRat(t)) {
    edoxa_fatal(t->tag == T_REF ? "instantiation error: a rational is needed, but the argument is an unbound variable"
                                : "expected a rational, found " + showTerm(t));
  }
  return t;
}
Rat getRat(edoxaTerm *t) {
  t = ratOf(t);
  return {get(t->args()[0]), get(t->args()[1])};
}
bool isOne(const Big &b) { return !b.neg && b.m.size() == 1 && b.m[0] == 1; }

int32_t retLowest(edoxaTerm *out, const Rat &r) { // already in lowest terms
  edoxaTerm *a[2];
  a[0] = termOf(r.n);
  a[1] = termOf(r.d);
  return edoxa_unify(out, structOf(EDOXA_CTOR("$rat", 0), 2, a));
}
int32_t ret(edoxaTerm *out, Rat r) {
  if (r.d.m.empty()) {
    edoxa_fatal("rational division by zero");
  }
  if (size_t k = bitsOf(r.d.m) - 1; !anyBelow(r.d.m, k)) { // d = 2^k
    size_t z = 0; // zeros at the end of n, but no more than k
    while (z < k && z / 64 < r.n.m.size() && !(r.n.m[z / 64] >> (z % 64) & 1)) {
      z = r.n.m[z / 64] >> (z % 64) ? z + (size_t)__builtin_ctzll(r.n.m[z / 64] >> (z % 64)) : (z / 64 + 1) * 64;
    }
    z = r.n.m.empty() ? k : std::min(z, k);
    if (z) {
      r.n.m = shiftRight(r.n.m, z);
      r.d.m = shiftRight(r.d.m, z);
    }
  } else {
    Mag g = gcdMag(r.n.m, r.d.m), rest;
    if (g.size() > 1 || g[0] != 1) {
      Mag q;
      divMag(r.n.m, g, q, rest);
      r.n.m = q;
      divMag(r.d.m, g, q, rest);
      r.d.m = q;
    }
  }
  r.n.neg = r.n.neg != r.d.neg && !r.n.m.empty();
  r.d.neg = false;
  return retLowest(out, r);
}

edoxaTerm *termOfLowest(const Rat &r) {
  edoxaTerm *a[2];
  a[0] = termOf(r.n);
  a[1] = termOf(r.d);
  return structOf(EDOXA_CTOR("$rat", 0), 2, a);
}
// The ends of a ball (box_long.h)
box::LongBox longBox(const Ball &b) {
  auto end = [&](bool up) {
    const Big x = add(b.m, {false, b.r}, !up);
    return box::rounded(x.m, false, x.neg, b.e, up);
  };
  return {end(false), end(true)};
}
} // namespace
namespace box {
bool at(char f, const LongEnd &a, LongBox &z) {
  if (!fits(a) || (f == 'e' && top(a) > 20)) {
    return false;
  }
  z = a.m.empty() && f == 'v' ? LongBox{} : longBox(functions::compute(f, {{a.neg, a.m}, {}, a.e}, LongBits + 8));
  return true;
}
LongBox pi(const LongEnd &) {
  thread_local int64_t bits = 0;
  thread_local LongBox known;
  if (bits != LongBits) {
    known = longBox(functions::pi(LongBits + 8));
    bits = LongBits;
  }
  return known;
}
LongBox longBoxOf(edoxaTerm *t) { return longBox(isRat(deref(t)) ? ballOfRat(t, LongBits + 8) : getBall(t)); }
LongBox longFraction(int64_t n, int64_t d) { return longBox(d == 1 ? Ball{ofInt(n), {}, 0} : divBalls({ofInt(n), {}, 0}, {ofInt(d), {}, 0}, LongBits + 8)); }
edoxaTerm *rationalOf(const LongEnd &a) {
  size_t z = 0; // a whole number, or an odd one over a power of 2
  while (!a.m.empty() && !mag::anyBelow(a.m, z + 1)) {
    ++z;
  }
  const int64_t e = a.e + (int64_t)z;
  const Mag m = shiftRight(a.m, z);
  return termOfLowest(e >= 0 ? Rat{{a.neg, shiftLeft(m, (size_t)e)}, ofInt(1)} : Rat{{a.neg, m}, {false, shiftLeft({1}, (size_t)-e)}});
}
} // namespace box
namespace {

// ---- Most fractions are short, and most of those that LRT uses have a power of 2 below: those need no gcd and no Mag ----
struct Short {
  int64_t n, d; // each of less than 57 bits, so a product of two and the sum of two products fit 128
};
bool shortBig(edoxaTerm *t, int64_t &v) {
  t = deref(t);
  if (t->tag != T_INT) {
    bytesOf(t); // or an error
    return false;
  }
  v = t->i;
  return v < ShortEnd && v > -ShortEnd;
}
bool shortRat(edoxaTerm *t, Short &r) {
  t = ratOf(t);
  return shortBig(t->args()[0], r.n) && shortBig(t->args()[1], r.d);
}
Big bigOfWide(bool neg, Wide x) {
  Big b;
  b.neg = neg && x;
  if (x) {
    b.m.push_back((Limb)x);
    if (x >> 64) {
      b.m.push_back((Limb)(x >> 64));
    }
  }
  return b;
}
edoxaTerm *termOfWide(bool neg, Wide x) {
  return x <= (Wide)INT64_MAX ? edoxa_int(neg ? -(int64_t)x : (int64_t)x) : termOf(bigOfWide(neg, x));
}
int zerosBelow(Wide x) { return (uint64_t)x ? __builtin_ctzll((uint64_t)x) : 64 + __builtin_ctzll((uint64_t)(x >> 64)); } // x > 0
// n / d, for d != 0
int32_t retWide(edoxaTerm *out, __int128 n, __int128 d) {
  bool neg = (n < 0) != (d < 0);
  Wide a = n < 0 ? -(Wide)n : (Wide)n, b = d < 0 ? -(Wide)d : (Wide)d;
  if (!a) {
    b = 1;
  } else {
    int k = std::min(zerosBelow(a), zerosBelow(b));
    a >>= k;
    b >>= k;
    if (b & (b - 1)) { // no power of 2
      if (a >> 64 || b >> 64) {
        return ret(out, Rat{bigOfWide(neg, a), bigOfWide(false, b)});
      }
      uint64_t g = std::gcd((uint64_t)a, (uint64_t)b);
      a = (uint64_t)a / g;
      b = (uint64_t)b / g;
    }
  }
  edoxaTerm *x[2];
  x[0] = termOfWide(neg && a, a);
  x[1] = termOfWide(false, b);
  return edoxa_unify(out, structOf(EDOXA_CTOR("$rat", 0), 2, x));
}
int cmpBig(const Big &a, const Big &b) {
  return a.neg != b.neg ? (a.neg ? -1 : 1) : a.neg ? cmpMag(b.m, a.m) : cmpMag(a.m, b.m);
}

// |r| as an integer: the fraction cut off, or rounded with halves away from zero
enum Rounding { CUT, NEAREST };
Big whole(const Rat &r, Rounding how) {
  Big q;
  Mag rest;
  divMag(r.n.m, r.d.m, q.m, rest);
  if (how == NEAREST && cmpMag(addMag(rest, rest), r.d.m) >= 0) {
    q.m = addMag(q.m, {1});
  }
  q.neg = r.n.neg && !q.m.empty();
  return q;
}
Big floorOf(const Rat &r) {
  Big q = whole(r, CUT);
  return r.n.neg && !isOne(r.d) ? add(q, ofInt(1), true) : q; // in lowest terms: there is a rest
}

} // namespace

bool shortFraction(edoxaTerm *t, int64_t &n, int64_t &d) {
  Short r;
  if (!isRat(t) || !shortRat(t, r)) {
    return false;
  }
  n = r.n;
  d = r.d;
  return true;
}
edoxaTerm *fractionTerm(int64_t n, int64_t d) {
  edoxaTerm *x[2];
  x[0] = termOfWide(n < 0, (Wide)(n < 0 ? -n : n));
  x[1] = termOfWide(false, (Wide)d);
  return structOf(EDOXA_CTOR("$rat", 0), 2, x);
}
edoxaTerm *ballOfWords(bool neg, uint64_t m, uint32_t r, int64_t e) {
  edoxaTerm *x[3] = {termOfWide(neg, m), termOfWide(false, r), edoxa_int(e)};
  return structOf(EDOXA_CTOR("ball", IncomparableIndex), 3, x);
}
int compareRat(edoxaTerm *a, edoxaTerm *b) {
  if (Short s, t; shortRat(a, s) && shortRat(b, t)) {
    __int128 l = (__int128)s.n * t.d, r = (__int128)t.n * s.d;
    return l < r ? -1 : l > r;
  }
  Rat x = getRat(a), y = getRat(b);
  return x.n.neg != y.n.neg ? (x.n.neg ? -1 : 1) : cmpBig(mul(x.n, y.d), mul(y.n, x.d));
}
std::string showRat(edoxaTerm *t) { // 3/4, and 5 for a whole number
  Rat r = getRat(t);
  return isOne(r.d) ? decimal(r.n) : decimal(r.n) + "/" + decimal(r.d);
}

// q * 10^-d
static std::string scaled(const Big &q, int64_t d) {
  Big a = d < 0 ? mul(q, power(ofInt(10), (uint64_t)-d)) : q;
  a.neg = false;
  std::string s = decimal(a);
  if (d > 0) {
    if (s.size() <= (size_t)d) {
      s.insert(0, (size_t)d + 1 - s.size(), '0');
    }
    s.insert(s.size() - (size_t)d, ".");
  }
  return q.neg ? "-" + s : s;
}
// between Lo Hi, for rationals Lo =< Hi (kind enclosure, lib/exact_reals.edoxa): the middle in decimals, and an error of one
// digit at its last place, as in 1.41421 +- 0.00003, 1.41421356 +- 5e-9. The error is rounded up, so that what is shown
// holds the whole interval. An interval of one number is this number. Else ""
std::string showInterval(edoxaTerm *t) {
  if (t->tag != T_STRUCT || t->arity != 2 || t->cid != EDOXA_CTOR("between", 0)) {
    return "";
  }
  edoxaTerm *a = deref(t->args()[0]), *b = deref(t->args()[1]);
  if (!isRat(a) || !isRat(b)) {
    return "";
  }
  Rat lo = getRat(a), hi = getRat(b);
  Big l = mul(lo.n, hi.d), h = mul(hi.n, lo.d), den = mul(ofInt(2), mul(lo.d, hi.d));
  Big sum = add(l, h, false), width = add(h, l, true); // the middle is sum / den, the error width / den
  if (width.neg) {
    return "";
  }
  if (width.m.empty()) {
    return showRat(a);
  }
  // the most places d for which the error, with that of rounding the middle, is at most 9 units of the last one
  int64_t d = (int64_t)floor(((double)bitsOf(den.m) - (double)bitsOf(width.m) + 1) * 0.30102999566398120) + 1;
  for (;; --d) {
    Big up = power(ofInt(10), (uint64_t)std::max<int64_t>(d, 0)), down = power(ofInt(10), (uint64_t)std::max<int64_t>(-d, 0));
    Rat mid{mul(sum, up), mul(den, down)};
    Big q = whole(mid, NEAREST), off = add(mid.n, mul(q, mid.d), true);
    off.neg = false;
    Rat err{add(off, mul(width, up), false), mid.d};
    Big e = whole(err, CUT);
    if (cmpBig(mul(e, err.d), err.n) < 0) {
      e = add(e, ofInt(1), false);
    }
    if (cmpBig(e, ofInt(9)) <= 0) {
      return scaled(q, d) + " +- " + (d > 5 || d < -5 ? decimal(e) + "e" + std::to_string(-d) : scaled(e, d));
    }
  }
}

EDOXA_FN edoxa_rat_of_ints(edoxaTerm **a) {
  int64_t n = edoxa_int_value(deref(a[0])), d = edoxa_int_value(deref(a[1]));
  return d ? retWide(a[2], n, d) : ret(a[2], Rat{ofInt(n), ofInt(d)});
}
EDOXA_FN edoxa_rat_of_bigs(edoxaTerm **a) { return ret(a[2], Rat{get(a[0]), get(a[1])}); }
EDOXA_FN edoxa_rat_numerator(edoxaTerm **a) { return edoxa_unify(a[1], ratOf(a[0])->args()[0]); }
EDOXA_FN edoxa_rat_denominator(edoxaTerm **a) { return edoxa_unify(a[1], ratOf(a[0])->args()[1]); }

static int32_t addRat(edoxaTerm **a, bool minus) {
  if (Short s, t; shortRat(a[0], s) && shortRat(a[1], t)) {
    __int128 l = (__int128)s.n * t.d, r = (__int128)t.n * s.d;
    return retWide(a[2], minus ? l - r : l + r, (__int128)s.d * t.d);
  }
  Rat x = getRat(a[0]), y = getRat(a[1]);
  return ret(a[2], Rat{add(mul(x.n, y.d), mul(y.n, x.d), minus), mul(x.d, y.d)});
}
EDOXA_FN edoxa_rat_add(edoxaTerm **a) { return addRat(a, false); }
EDOXA_FN edoxa_rat_sub(edoxaTerm **a) { return addRat(a, true); }
EDOXA_FN edoxa_rat_mul(edoxaTerm **a) {
  if (Short s, t; shortRat(a[0], s) && shortRat(a[1], t)) {
    return retWide(a[2], (__int128)s.n * t.n, (__int128)s.d * t.d);
  }
  Rat x = getRat(a[0]), y = getRat(a[1]);
  return ret(a[2], Rat{mul(x.n, y.n), mul(x.d, y.d)});
}
EDOXA_FN edoxa_rat_div(edoxaTerm **a) {
  if (Short s, t; shortRat(a[0], s) && shortRat(a[1], t) && t.n) {
    return retWide(a[2], (__int128)s.n * t.d, (__int128)s.d * t.n);
  }
  Rat x = getRat(a[0]), y = getRat(a[1]);
  return ret(a[2], Rat{mul(x.n, y.d), mul(x.d, y.n)});
}
EDOXA_FN edoxa_rat_neg(edoxaTerm **a) {
  Rat r = getRat(a[0]);
  r.n.neg = !r.n.neg && !r.n.m.empty();
  return retLowest(a[1], r);
}
EDOXA_FN edoxa_rat_abs(edoxaTerm **a) {
  Rat r = getRat(a[0]);
  r.n.neg = false;
  return retLowest(a[1], r);
}
EDOXA_FN edoxa_rat_min(edoxaTerm **a) { return edoxa_unify(a[2], compareRat(a[1], a[0]) < 0 ? a[1] : a[0]); }
EDOXA_FN edoxa_rat_max(edoxaTerm **a) { return edoxa_unify(a[2], compareRat(a[0], a[1]) < 0 ? a[1] : a[0]); }
EDOXA_FN edoxa_rat_pow(edoxaTerm **a) {
  Rat r = getRat(a[0]);
  int64_t e = edoxa_int_value(deref(a[1]));
  uint64_t u = e < 0 ? 0 - (uint64_t)e : (uint64_t)e;
  if (e < 0) {
    std::swap(r.n, r.d); // ret puts the sign right, and finds a zero
  }
  return ret(a[2], Rat{power(r.n, u), power(r.d, u)});
}
EDOXA_FN edoxa_rat_lt(edoxaTerm **a) { return compareRat(a[0], a[1]) < 0; }
EDOXA_FN edoxa_rat_gt(edoxaTerm **a) { return compareRat(a[0], a[1]) > 0; }
EDOXA_FN edoxa_rat_le(edoxaTerm **a) { return compareRat(a[0], a[1]) <= 0; }
EDOXA_FN edoxa_rat_ge(edoxaTerm **a) { return compareRat(a[0], a[1]) >= 0; }

EDOXA_FN edoxa_rat_truncate(edoxaTerm **a) { return ret(a[1], whole(getRat(a[0]), CUT)); }
EDOXA_FN edoxa_rat_round(edoxaTerm **a) { return ret(a[1], whole(getRat(a[0]), NEAREST)); }
EDOXA_FN edoxa_rat_floor(edoxaTerm **a) { return ret(a[1], floorOf(getRat(a[0]))); }
EDOXA_FN edoxa_rat_ceiling(edoxaTerm **a) {
  Rat r = getRat(a[0]);
  Big f = floorOf(r);
  return ret(a[1], isOne(r.d) ? f : add(f, ofInt(1), false));
}

// exactly: every real is a whole number times a power of 2
EDOXA_FN edoxa_rat_of_float(edoxaTerm **a) {
  double x = edoxa_float_value(deref(a[0]));
  if (!std::isfinite(x)) {
    edoxa_fatal("real_to_rational: the real is not a finite number");
  }
  int e;
  Rat r{ofInt((int64_t)ldexp(frexp(x, &e), 53)), ofInt(1)};
  e -= 53;
  Mag &m = e < 0 ? r.d.m : r.n.m;
  m = shiftLeft(m, (size_t)abs(e));
  return ret(a[1], r);
}
// the nearest real; of two as near, the even one
EDOXA_FN edoxa_rat_to_float(edoxaTerm **a) {
  Rat r = getRat(a[0]);
  double x = 0;
  if (!r.n.m.empty()) {
    // a quotient of 65 or 66 bits, whose unit is 2^-shift
    int64_t shift = 66 - ((int64_t)bitsOf(r.n.m) - (int64_t)bitsOf(r.d.m));
    Mag q, rest;
    divMag(shift > 0 ? shiftLeft(r.n.m, (size_t)shift) : r.n.m, shift < 0 ? shiftLeft(r.d.m, (size_t)-shift) : r.d.m, q, rest);
    unsigned __int128 v = 0;
    for (size_t i = q.size(); i--;) {
      v = v << 64 | q[i];
    }
    // keep 53 bits, or fewer if the last of them would be below 2^-1074
    int64_t unit = std::max((int64_t)bitsOf(q) - 53 - shift, (int64_t)-1074), drop = unit + shift;
    uint64_t kept = 0;
    if (drop < 100) {
      unsigned __int128 low = v & (((unsigned __int128)1 << drop) - 1), half = (unsigned __int128)1 << (drop - 1);
      kept = (uint64_t)(v >> drop);
      kept += low > half || (low == half && (!rest.empty() || kept & 1));
    }
    x = unit > 2000 ? INFINITY : ldexp((double)kept, (int)unit);
    if (std::isinf(x)) {
      edoxa_fatal("the rational does not fit a real");
    }
  }
  return edoxa_unify(a[1], edoxa_float(r.n.neg ? -x : x));
}

EDOXA_FN edoxa_rat_to_string(edoxaTerm **a) { return edoxa_unify(a[1], stringTerm(showRat(a[0]))); }
// 3/4, 5, 1.25, perhaps after - or +
EDOXA_FN edoxa_rat_of_string(edoxaTerm **a) {
  edoxaTerm *t = deref(a[0]);
  if (t->tag != T_STR) {
    edoxa_fatal("instantiation error: a string is needed");
  }
  std::string_view s = strView(t);
  Rat r;
  r.d = ofInt(1);
  bool neg = signOf(s);
  size_t slash = s.find('/'), dot = s.find('.');
  if (slash != s.npos) {
    r.d.m.clear();
    if (!digits(s.substr(0, slash), r.n.m) || !digits(s.substr(slash + 1), r.d.m) || r.d.m.empty()) {
      return 0;
    }
  } else if (dot != s.npos) {
    std::string_view f = s.substr(dot + 1);
    if (!dot || f.empty() || !digits(std::string(s.substr(0, dot)) + std::string(f), r.n.m)) {
      return 0;
    }
    r.d = power(ofInt(10), f.size());
  } else if (!digits(s, r.n.m)) {
    return 0;
  }
  r.n.neg = neg && !r.n.m.empty();
  return ret(a[1], r);
}
EDOXA_FN edoxa_rat_to_decimal(edoxaTerm **a) {
  Rat r = getRat(a[0]);
  int64_t places = edoxa_int_value(deref(a[1]));
  if (places < 0) {
    edoxa_fatal("rational_to_decimal: the number of places is negative");
  }
  r.n = mul(r.n, power(ofInt(10), (uint64_t)places));
  Big q = whole(r, NEAREST);
  bool neg = q.neg;
  q.neg = false;
  std::string s = decimal(q);
  if (places) {
    if (s.size() <= (size_t)places) {
      s.insert(0, (size_t)places + 1 - s.size(), '0');
    }
    s.insert(s.size() - (size_t)places, ".");
  }
  return edoxa_unify(a[2], stringTerm(neg ? "-" + s : s));
}

// The terms of the continued fraction; the last one is not 1, but for the number 1
EDOXA_FN edoxa_rat_terms(edoxaTerm **a) {
  Rat r = getRat(a[0]);
  edoxaVec out;
  Big f = floorOf(r);
  out.push_back(termOf(f));
  Mag x = add(r.n, mul(f, r.d), true).m, d = r.d.m;
  while (!x.empty()) {
    Big q;
    Mag rest;
    divMag(d, x, q.m, rest);
    out.push_back(termOf(q));
    d = std::move(x);
    x = std::move(rest);
  }
  return edoxa_unify(a[1], edoxa_list(out));
}
// fails if there are no terms, or one after the first is not positive
EDOXA_FN edoxa_rat_of_terms(edoxaTerm **a) {
  Big p = ofInt(1), p0, q, q0 = ofInt(1); // the convergent p/q, and the one before
  edoxaTerm *l = deref(a[0]);
  bool first = true;
  for (; l->tag == T_STRUCT && l->arity == 2; l = deref(l->args()[1]), first = false) {
    Big t = get(l->args()[0]);
    if (!first && (t.neg || t.m.empty())) {
      return 0;
    }
    Big p1 = add(mul(t, p), p0, false), q1 = add(mul(t, q), q0, false);
    p0 = std::move(p);
    q0 = std::move(q);
    p = std::move(p1);
    q = std::move(q1);
  }
  if (l->tag != T_STRUCT) {
    edoxa_fatal("from_continued_fraction: the list of terms has no end");
  }
  return !first && retLowest(a[1], Rat{p, q}); // convergents are in lowest terms
}
