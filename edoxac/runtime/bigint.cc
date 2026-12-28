// Integers of any size (lib/bigints.edoxa) and, below, fractions of them
// (lib/rationals.edoxa).
//
// A bigint is the structure $big with one string, which no program can write. Its
// bytes are chosen so that the order of the strings is the order of the numbers and
// equal numbers have equal strings:
//   the sign (1: negative, 2: not), the number of bytes of the magnitude (4 bytes, the
//   highest first), the magnitude (the highest first, no zero in front);
//   all after the sign is complemented if the number is negative.
// So unification, the standard order, maps, copies and messages need to know nothing
// of it. Arithmetic is done on vectors outside the heap.
#include "rt.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>

#define EDOXA_FN extern "C" int32_t

namespace {

using Mag = std::vector<uint32_t>; // the lowest first, no zero at the end
struct Big {
  bool neg = false; // not of zero
  Mag m;
};
const size_t MaxLimbs = (size_t)1 << 26; // 2^31 bits

void trim(Mag &a) {
  while (!a.empty() && !a.back()) {
    a.pop_back();
  }
}

size_t bitsOf(const Mag &a) { return a.empty() ? 0 : a.size() * 32 - (size_t)__builtin_clz(a.back()); }

Mag shiftLeft(const Mag &a, size_t by) {
  Mag r(a.empty() ? 0 : by / 32);
  uint64_t c = 0;
  for (uint32_t x : a) {
    c |= (uint64_t)x << by % 32;
    r.push_back((uint32_t)c);
    c >>= 32;
  }
  r.push_back((uint32_t)c);
  trim(r);
  return r;
}

int cmpMag(const Mag &a, const Mag &b) {
  if (a.size() != b.size()) {
    return a.size() < b.size() ? -1 : 1;
  }
  for (size_t i = a.size(); i--;) {
    if (a[i] != b[i]) {
      return a[i] < b[i] ? -1 : 1;
    }
  }
  return 0;
}

Mag addMag(const Mag &a, const Mag &b) {
  const Mag &x = a.size() < b.size() ? b : a, &y = a.size() < b.size() ? a : b;
  Mag r(x);
  uint64_t c = 0;
  for (size_t i = 0; i < r.size() && (i < y.size() || c); ++i) {
    c += (uint64_t)r[i] + (i < y.size() ? y[i] : 0);
    r[i] = (uint32_t)c;
    c >>= 32;
  }
  if (c) {
    r.push_back((uint32_t)c);
  }
  return r;
}

Mag subMag(const Mag &a, const Mag &b) { // a >= b
  Mag r(a);
  uint64_t borrow = 0;
  for (size_t i = 0; i < r.size() && (i < b.size() || borrow); ++i) {
    uint64_t s = (i < b.size() ? (uint64_t)b[i] : 0) + borrow;
    borrow = r[i] < s;
    r[i] = (uint32_t)(r[i] - s);
  }
  trim(r);
  return r;
}

void addAt(Mag &r, const Mag &a, size_t at) { // r += a * 2^(32 at); r has room
  uint64_t c = 0;
  for (size_t i = 0; i < a.size() || c; ++i) {
    c += (uint64_t)r[at + i] + (i < a.size() ? a[i] : 0);
    r[at + i] = (uint32_t)c;
    c >>= 32;
  }
}

Mag mulMag(const Mag &a, const Mag &b) {
  if (a.empty() || b.empty()) {
    return {};
  }
  Mag r(a.size() + b.size());
  size_t n = std::min(a.size(), b.size());
  if (n < 40) {
    for (size_t i = 0; i < a.size(); ++i) {
      uint64_t c = 0;
      for (size_t j = 0; j < b.size(); ++j) {
        c += (uint64_t)a[i] * b[j] + r[i + j];
        r[i + j] = (uint32_t)c;
        c >>= 32;
      }
      r[i + b.size()] = (uint32_t)c;
    }
  } else if (std::max(a.size(), b.size()) >= 2 * n) { // the longer one in pieces
    const Mag &x = a.size() < b.size() ? b : a, &y = a.size() < b.size() ? a : b;
    for (size_t i = 0; i < x.size(); i += n) {
      Mag p(x.begin() + (ptrdiff_t)i, x.begin() + (ptrdiff_t)std::min(i + n, x.size()));
      trim(p);
      addAt(r, mulMag(p, y), i);
    }
  } else { // Karatsuba
    size_t h = (std::max(a.size(), b.size()) + 1) / 2;
    auto low = [&](const Mag &x) {
      Mag l(x.begin(), x.begin() + (ptrdiff_t)h);
      trim(l);
      return l;
    };
    Mag a0 = low(a), a1(a.begin() + (ptrdiff_t)h, a.end()), b0 = low(b), b1(b.begin() + (ptrdiff_t)h, b.end());
    Mag lo = mulMag(a0, b0), hi = mulMag(a1, b1);
    Mag mid = subMag(subMag(mulMag(addMag(a0, a1), addMag(b0, b1)), lo), hi);
    addAt(r, lo, 0);
    addAt(r, mid, h);
    addAt(r, hi, 2 * h);
  }
  trim(r);
  return r;
}

uint32_t divSmall(Mag &a, uint32_t d) { // a /= d; the remainder
  uint64_t r = 0;
  for (size_t i = a.size(); i--;) {
    r = r << 32 | a[i];
    a[i] = (uint32_t)(r / d);
    r %= d;
  }
  trim(a);
  return (uint32_t)r;
}

// a = q * b + r, r < b (Knuth, volume 2, algorithm D)
void divMag(const Mag &a, const Mag &b, Mag &q, Mag &r) {
  if (cmpMag(a, b) < 0) {
    q.clear();
    r = a;
    return;
  }
  if (b.size() == 1) {
    q = a;
    uint32_t x = divSmall(q, b[0]);
    r.clear();
    if (x) {
      r.push_back(x);
    }
    return;
  }
  size_t n = b.size(), m = a.size() - n;
  int s = __builtin_clz(b.back());
  auto shifted = [&](const Mag &x, size_t len) {
    Mag y(len);
    uint64_t c = 0;
    for (size_t i = 0; i < len; ++i) {
      c |= (uint64_t)(i < x.size() ? x[i] : 0) << s;
      y[i] = (uint32_t)c;
      c >>= 32;
    }
    return y;
  };
  Mag u = shifted(a, a.size() + 1), v = shifted(b, n);
  q.assign(m + 1, 0);
  for (size_t j = m + 1; j--;) {
    uint64_t top = (uint64_t)u[j + n] << 32 | u[j + n - 1];
    uint64_t qh = top / v[n - 1], rh = top % v[n - 1];
    while (qh >> 32 || qh * v[n - 2] > (rh << 32 | u[j + n - 2])) {
      --qh;
      rh += v[n - 1];
      if (rh >> 32) {
        break;
      }
    }
    uint64_t c = 0, borrow = 0;
    for (size_t i = 0; i < n; ++i) {
      c += qh * v[i];
      uint64_t x = (c & 0xffffffff) + borrow;
      c >>= 32;
      borrow = u[i + j] < x;
      u[i + j] = (uint32_t)(u[i + j] - x);
    }
    uint64_t x = c + borrow;
    borrow = u[j + n] < x;
    u[j + n] = (uint32_t)(u[j + n] - x);
    if (borrow) { // qh was one too large
      --qh;
      c = 0;
      for (size_t i = 0; i < n; ++i) {
        c += (uint64_t)u[i + j] + v[i];
        u[i + j] = (uint32_t)c;
        c >>= 32;
      }
      u[j + n] += (uint32_t)c;
    }
    q[j] = (uint32_t)qh;
  }
  trim(q);
  r.assign(n, 0);
  for (size_t i = 0; i < n; ++i) {
    r[i] = (uint32_t)(((uint64_t)u[i + 1] << 32 | u[i]) >> s);
  }
  trim(r);
}

Big ofInt(int64_t i) {
  Big b;
  b.neg = i < 0;
  for (uint64_t u = i < 0 ? 0 - (uint64_t)i : (uint64_t)i; u; u >>= 32) {
    b.m.push_back((uint32_t)u);
  }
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
    edoxa_fatal("the bigint is too large");
  }
  Big r;
  r.m = mulMag(a.m, b.m);
  r.neg = a.neg != b.neg && !r.m.empty();
  return r;
}

Big power(Big b, uint64_t e) {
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
    edoxa_fatal(t->tag == T_REF ? "instantiation error: a bigint is needed, but the argument is an unbound variable"
                                : "expected a bigint, found " + showTerm(t));
  }
  return deref(t->args()[0]);
}

Big get(edoxaTerm *t) {
  std::string_view s = strView(bytesOf(t));
  Big b;
  b.neg = s[0] == 1;
  uint8_t flip = b.neg ? 0xff : 0;
  size_t n = s.size() - 5;
  b.m.assign((n + 3) / 4, 0);
  for (size_t i = 0; i < n; ++i) {
    b.m[i / 4] |= (uint32_t)(uint8_t)(s[s.size() - 1 - i] ^ flip) << (i % 4 * 8);
  }
  return b;
}

edoxaTerm *termOf(const Big &b) {
  size_t n = b.m.size() * 4;
  while (n && !(b.m[(n - 1) / 4] >> ((n - 1) % 4 * 8) & 0xff)) {
    --n;
  }
  uint8_t flip = b.neg ? 0xff : 0;
  std::string s(1, b.neg ? 1 : 2);
  s.reserve(n + 5);
  for (int k = 3; k >= 0; --k) {
    s += (char)((uint8_t)(n >> (k * 8)) ^ flip);
  }
  for (size_t i = n; i--;) {
    s += (char)((uint8_t)(b.m[i / 4] >> (i % 4 * 8)) ^ flip);
  }
  edoxaTerm *a[1] = {stringTerm(s)};
  return structOf(EDOXA_CTOR("$big", 0), 1, a);
}
int32_t ret(edoxaTerm *out, const Big &b) { return edoxa_unify(out, termOf(b)); }

// The number that the digits s write; false if there are none, or something else
bool digits(std::string_view s, Mag &m) {
  if (s.empty()) {
    return false;
  }
  for (size_t i = 0; i < s.size();) {
    uint32_t part = 0, scale = 1;
    for (; i < s.size() && scale < 1000000000; ++i, scale *= 10) {
      if (s[i] < '0' || s[i] > '9') {
        return false;
      }
      part = part * 10 + (uint32_t)(s[i] - '0');
    }
    uint64_t c = part;
    for (auto &x : m) {
      c += (uint64_t)x * scale;
      x = (uint32_t)c;
      c >>= 32;
    }
    if (c) {
      m.push_back((uint32_t)c);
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
    uint32_t d = divSmall(b.m, 1000000000);
    for (int i = 0; i < 9 && (d || !b.m.empty()); ++i, d /= 10) {
      s += (char)('0' + d % 10);
    }
  }
  if (b.neg) {
    s += '-';
  }
  std::reverse(s.begin(), s.end());
  return s;
}

int compareBig(edoxaTerm *a, edoxaTerm *b) {
  return strView(bytesOf(a)).compare(strView(bytesOf(b)));
}

} // namespace

bool isBig(const edoxaTerm *t) {
  return t->tag == T_STRUCT && t->arity == 1 && t->cid == EDOXA_CTOR("$big", 0);
}
bool isNegativeBig(edoxaTerm *t) { return isBig(t) && strView(bytesOf(t))[0] == 1; }
std::string showBig(edoxaTerm *t) { return decimal(get(t)); }

EDOXA_FN edoxa_big_of_int(edoxaTerm **a) {
  edoxaTerm *t = deref(a[0]);
  return ret(a[1], ofInt(edoxa_int_value(t)));
}
// fails if the number has more than 64 bits
EDOXA_FN edoxa_big_to_int(edoxaTerm **a) {
  Big b = get(a[0]);
  if (b.m.size() > 2) {
    return 0;
  }
  uint64_t u = 0;
  for (size_t i = b.m.size(); i--;) {
    u = u << 32 | b.m[i];
  }
  if (u > (uint64_t)INT64_MAX + b.neg) {
    return 0;
  }
  return edoxa_unify(a[1], edoxa_int((int64_t)(b.neg ? 0 - u : u)));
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
    size_t bits = b.m.size() * 32 - (size_t)__builtin_clz(b.m.back()), cut = bits > 64 ? bits - 64 : 0;
    uint64_t u = 0;
    for (size_t i = std::min<size_t>(bits, 64); i--;) {
      u = u << 1 | (b.m[(cut + i) / 32] >> ((cut + i) % 32) & 1);
    }
    for (size_t i = 0; i < cut; ++i) {
      if (b.m[i / 32] >> (i % 32) & 1) {
        u |= 1;
        break;
      }
    }
    d = cut > 2000 ? INFINITY : ldexp((double)u, (int)cut);
    if (std::isinf(d)) {
      edoxa_fatal("the bigint does not fit a real");
    }
  }
  return edoxa_unify(a[1], edoxa_float(b.neg ? -d : d));
}

EDOXA_FN edoxa_big_add(edoxaTerm **a) { return ret(a[2], add(get(a[0]), get(a[1]), false)); }
EDOXA_FN edoxa_big_sub(edoxaTerm **a) { return ret(a[2], add(get(a[0]), get(a[1]), true)); }
EDOXA_FN edoxa_big_mul(edoxaTerm **a) { return ret(a[2], mul(get(a[0]), get(a[1]))); }

static void divide(edoxaTerm **a, Big &x, Big &d, Big &q, Big &r) {
  x = get(a[0]);
  d = get(a[1]);
  if (d.m.empty()) {
    edoxa_fatal("integer division by zero");
  }
  divMag(x.m, d.m, q.m, r.m);
  q.neg = x.neg != d.neg && !q.m.empty();
  r.neg = x.neg && !r.m.empty();
}
// As for int: div cuts off the fraction, mod has the sign of the divisor
EDOXA_FN edoxa_big_div(edoxaTerm **a) {
  Big x, d, q, r;
  divide(a, x, d, q, r);
  return ret(a[2], q);
}
EDOXA_FN edoxa_big_mod(edoxaTerm **a) {
  Big x, d, q, r;
  divide(a, x, d, q, r);
  return ret(a[2], !r.m.empty() && r.neg != d.neg ? add(r, d, false) : r);
}
static Mag gcdMag(Mag x, Mag y) {
  Mag q, r;
  while (!y.empty()) {
    divMag(x, y, q, r);
    x = std::move(y);
    y = std::move(r);
    r.clear();
  }
  return x;
}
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
    edoxa_fatal("the exponent of a bigint is negative");
  }
  return ret(a[2], power(get(a[0]), (uint64_t)e));
}
// a * 2^k; for k < 0 rounded down, also below 0
EDOXA_FN edoxa_big_shift(edoxaTerm **a) {
  Big b = get(a[0]), r;
  int64_t k = edoxa_int_value(deref(a[1]));
  uint64_t by = k < 0 ? 0 - (uint64_t)k : (uint64_t)k, limbs = by / 32;
  unsigned bits = by % 32;
  if (b.m.empty() || !k) {
    return ret(a[2], b);
  }
  if (k > 0) {
    if (limbs >= MaxLimbs || b.m.size() + limbs + 1 > MaxLimbs) {
      edoxa_fatal("the bigint is too large");
    }
    r.m = shiftLeft(b.m, by);
  } else {
    bool lost = false;
    for (size_t i = 0; i < b.m.size() && i < limbs; ++i) {
      lost = lost || b.m[i];
    }
    for (size_t i = limbs; i < b.m.size(); ++i) {
      uint64_t x = b.m[i] | (i + 1 < b.m.size() ? (uint64_t)b.m[i + 1] << 32 : 0);
      r.m.push_back((uint32_t)(x >> bits));
    }
    lost = lost || (limbs < b.m.size() && (b.m[limbs] & ((1u << bits) - 1)));
    trim(r.m);
    if (b.neg && lost) {
      r.m = addMag(r.m, Mag{1});
    }
  }
  r.neg = b.neg && !r.m.empty();
  return ret(a[2], r);
}
EDOXA_FN edoxa_big_bits(edoxaTerm **a) {
  return edoxa_unify(a[1], edoxa_int((int64_t)bitsOf(get(a[0]).m)));
}
EDOXA_FN edoxa_big_lt(edoxaTerm **a) { return compareBig(a[0], a[1]) < 0; }
EDOXA_FN edoxa_big_gt(edoxaTerm **a) { return compareBig(a[0], a[1]) > 0; }
EDOXA_FN edoxa_big_le(edoxaTerm **a) { return compareBig(a[0], a[1]) <= 0; }
EDOXA_FN edoxa_big_ge(edoxaTerm **a) { return compareBig(a[0], a[1]) >= 0; }

// ---------------------------------------------------------------------------
// Fractions: the structure $rat with two bigints in lowest terms, the second one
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
  if (!isOne(r.d)) {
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

bool isRat(const edoxaTerm *t) {
  return t->tag == T_STRUCT && t->arity == 2 && t->cid == EDOXA_CTOR("$rat", 0);
}
int compareRat(edoxaTerm *a, edoxaTerm *b) {
  Rat x = getRat(a), y = getRat(b);
  return x.n.neg != y.n.neg ? (x.n.neg ? -1 : 1) : cmpBig(mul(x.n, y.d), mul(y.n, x.d));
}
std::string showRat(edoxaTerm *t) { // 3/4, and 5 for a whole number
  Rat r = getRat(t);
  return isOne(r.d) ? decimal(r.n) : decimal(r.n) + "/" + decimal(r.d);
}

EDOXA_FN edoxa_rat_of_ints(edoxaTerm **a) {
  int64_t n = edoxa_int_value(deref(a[0])), d = edoxa_int_value(deref(a[1]));
  return ret(a[2], Rat{ofInt(n), ofInt(d)});
}
EDOXA_FN edoxa_rat_of_bigs(edoxaTerm **a) { return ret(a[2], Rat{get(a[0]), get(a[1])}); }
EDOXA_FN edoxa_rat_numerator(edoxaTerm **a) { return edoxa_unify(a[1], ratOf(a[0])->args()[0]); }
EDOXA_FN edoxa_rat_denominator(edoxaTerm **a) { return edoxa_unify(a[1], ratOf(a[0])->args()[1]); }

static int32_t addRat(edoxaTerm **a, bool minus) {
  Rat x = getRat(a[0]), y = getRat(a[1]);
  return ret(a[2], Rat{add(mul(x.n, y.d), mul(y.n, x.d), minus), mul(x.d, y.d)});
}
EDOXA_FN edoxa_rat_add(edoxaTerm **a) { return addRat(a, false); }
EDOXA_FN edoxa_rat_sub(edoxaTerm **a) { return addRat(a, true); }
EDOXA_FN edoxa_rat_mul(edoxaTerm **a) {
  Rat x = getRat(a[0]), y = getRat(a[1]);
  return ret(a[2], Rat{mul(x.n, y.n), mul(x.d, y.d)});
}
EDOXA_FN edoxa_rat_div(edoxaTerm **a) {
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
      v = v << 32 | q[i];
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
