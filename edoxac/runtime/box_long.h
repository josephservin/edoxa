// The ends of boxes with any number of bits, for box.h: m * 2^e, or -m * 2^e if neg, rounded to LongBits bits after each operation. The
// functions and what has to do with terms are in bigint.cc
#pragma once

#include "box.h"
#include "mag.h"

struct edoxaTerm;

namespace box {

using mag::Mag;

inline thread_local int64_t LongBits = 128; // a walk sets it, and does not stop before its end

struct LongEnd {
  Mag m; // 0: then e is 0
  int64_t e = 0;
  bool neg = false;
};
using LongBox = BoxOf<LongEnd>;

inline int64_t top(const LongEnd &a) { return a.e + (int64_t)mag::bitsOf(a.m); }
inline bool fits(const LongEnd &a) { return a.m.empty() || (top(a) < MostExponent && a.e > -MostExponent); }

// The magnitude m, and a part of a unit more if rest, times 2^e
inline LongEnd rounded(Mag m, bool rest, bool neg, int64_t e, bool up) {
  if (const int64_t k = (int64_t)mag::bitsOf(m) - LongBits; k > 0) {
    rest |= mag::anyBelow(m, (size_t)k);
    m = mag::shiftRight(m, (size_t)k);
    e += k;
  }
  if (rest && up != neg) {
    m = mag::addMag(m, {1});
  }
  return m.empty() ? LongEnd{} : LongEnd{std::move(m), e, neg};
}
inline LongEnd minus(LongEnd a) {
  a.neg = !a.neg && !a.m.empty();
  return a;
}
inline int sign(const LongEnd &a) { return a.m.empty() ? 0 : a.neg ? -1 : 1; }
inline int compareMagnitudes(const LongEnd &a, const LongEnd &b) {
  if (a.m.empty() || b.m.empty()) {
    return !a.m.empty() - !b.m.empty();
  }
  if (const int64_t s = top(a), t = top(b); s != t) {
    return s < t ? -1 : 1;
  }
  return a.e == b.e  ? mag::cmpMag(a.m, b.m)
         : a.e > b.e ? mag::cmpMag(mag::shiftLeft(a.m, (size_t)(a.e - b.e)), b.m) // no longer than b, for the tops are the same
                     : mag::cmpMag(a.m, mag::shiftLeft(b.m, (size_t)(b.e - a.e)));
}
inline int compare(const LongEnd &a, const LongEnd &b) {
  const int s = sign(a), t = sign(b);
  return s != t ? (s < t ? -1 : 1) : s < 0 ? compareMagnitudes(b, a) : compareMagnitudes(a, b);
}
inline LongEnd add(const LongEnd &a, const LongEnd &b, bool up) {
  if (a.m.empty() || b.m.empty()) {
    const LongEnd &x = a.m.empty() ? b : a;
    return rounded(x.m, false, x.neg, x.e, up);
  }
  if (compareMagnitudes(a, b) < 0) {
    return add(b, a, up);
  }
  if (const int64_t e = top(b); e < a.e && e < top(a) - LongBits - 2) { // b is only a part of a unit, if a gets a few places more
    const int64_t k = std::max<int64_t>(0, LongBits + 2 - (int64_t)mag::bitsOf(a.m));
    const Mag m = mag::shiftLeft(a.m, (size_t)k); // its unit is above the top of b
    return rounded(a.neg == b.neg ? m : mag::subMag(m, {1}), true, a.neg, a.e - k, up);
  }
  const int64_t e = std::min(a.e, b.e);
  const Mag x = mag::shiftLeft(a.m, (size_t)(a.e - e)), y = mag::shiftLeft(b.m, (size_t)(b.e - e));
  return rounded(a.neg == b.neg ? mag::addMag(x, y) : mag::subMag(x, y), false, a.neg, e, up);
}
inline LongEnd multiply(const LongEnd &a, const LongEnd &b, bool up) {
  return a.m.empty() || b.m.empty() ? LongEnd{} : rounded(mag::mulMag(a.m, b.m), false, a.neg != b.neg, a.e + b.e, up);
}
inline LongEnd divide(const LongEnd &a, const LongEnd &b, bool up) { // b is not 0
  if (a.m.empty()) {
    return {};
  }
  const int64_t k = std::max<int64_t>(0, LongBits + 1 + (int64_t)mag::bitsOf(b.m) - (int64_t)mag::bitsOf(a.m));
  Mag q, rest;
  mag::divMag(mag::shiftLeft(a.m, (size_t)k), b.m, q, rest);
  return rounded(std::move(q), !rest.empty(), a.neg != b.neg, a.e - k - b.e, up);
}
inline LongEnd power(int64_t e, const LongEnd &) { return {{1}, e, false}; }
inline bool tiny(const LongEnd &a, const LongEnd &b) { return sign(a) == 0 || top(a) <= top(b) - LongBits + 14; }
inline bool floorOf(const LongEnd &a, int64_t &n) {
  if (a.m.empty()) {
    n = 0;
    return true;
  }
  if (top(a) > 62) {
    return false;
  }
  const Mag w = a.e >= 0 ? mag::shiftLeft(a.m, (size_t)a.e) : mag::shiftRight(a.m, (size_t)-a.e);
  const int64_t v = w.empty() ? 0 : (int64_t)w[0];
  n = a.neg ? -v - (a.e < 0 && mag::anyBelow(a.m, (size_t)-a.e)) : v;
  return true;
}

// bigint.cc
bool at(char f, const LongEnd &a, LongBox &z); // f as in box.h
LongBox pi(const LongEnd &);
LongBox longBoxOf(edoxaTerm *t); // of a rational, or of a ball
LongBox longFraction(int64_t n, int64_t d);
edoxaTerm *rationalOf(const LongEnd &a);

} // namespace box
