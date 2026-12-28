// Integers of any size (lib/bigints.edoxa).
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

int32_t ret(edoxaTerm *out, const Big &b) {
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
  return edoxa_unify(out, structOf(EDOXA_CTOR("$big", 0), 1, a));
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
  bool neg = !s.empty() && s[0] == '-';
  if (!s.empty() && (s[0] == '-' || s[0] == '+')) {
    s.remove_prefix(1);
  }
  if (s.empty()) {
    return 0;
  }
  for (size_t i = 0; i < s.size();) {
    uint32_t part = 0, scale = 1;
    for (; i < s.size() && scale < 1000000000; ++i, scale *= 10) {
      if (s[i] < '0' || s[i] > '9') {
        return 0;
      }
      part = part * 10 + (uint32_t)(s[i] - '0');
    }
    uint64_t c = part;
    for (auto &x : b.m) {
      c += (uint64_t)x * scale;
      x = (uint32_t)c;
      c >>= 32;
    }
    if (c) {
      b.m.push_back((uint32_t)c);
    }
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
EDOXA_FN edoxa_big_gcd(edoxaTerm **a) {
  Mag x = get(a[0]).m, y = get(a[1]).m, q, r;
  while (!y.empty()) {
    divMag(x, y, q, r);
    x = std::move(y);
    y = std::move(r);
    r.clear();
  }
  Big g;
  g.m = std::move(x);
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
  Big b = get(a[0]), r = ofInt(1);
  int64_t e = edoxa_int_value(deref(a[1]));
  if (e < 0) {
    edoxa_fatal("the exponent of a bigint is negative");
  }
  while (e > 0) {
    if (e & 1) {
      r = mul(r, b);
    }
    if (e >>= 1) {
      b = mul(b, b);
    }
  }
  return ret(a[2], r);
}
EDOXA_FN edoxa_big_lt(edoxaTerm **a) { return compareBig(a[0], a[1]) < 0; }
EDOXA_FN edoxa_big_gt(edoxaTerm **a) { return compareBig(a[0], a[1]) > 0; }
EDOXA_FN edoxa_big_le(edoxaTerm **a) { return compareBig(a[0], a[1]) <= 0; }
EDOXA_FN edoxa_big_ge(edoxaTerm **a) { return compareBig(a[0], a[1]) >= 0; }
