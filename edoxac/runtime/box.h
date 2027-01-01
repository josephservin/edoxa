// Boxes: intervals [lo, hi] that hold the values of an expression for all numbers of a piece at once (PLAN.md, "Whole intervals"). A ball
// (ball64.h) stands for one number that is not known better; a box is as wide as it is. Its ends have 64 bits, the lower one rounded
// down and the upper one up. So a square does not go below 0, as it would with a middle and a radius.
// An operation is false where it says nothing: the divisor may be 0, or a number is too large.
#pragma once

#include "ball64.h"

#include <utility>

bool firstFunction(char f, const Ball64 &x, Ball64 &z); // bigint.cc

namespace box {

using ball64::Wide;

// m * 2^e, or -m * 2^e if neg. m is 0, and then e is 0, or has its highest bit
struct End {
  uint64_t m = 0;
  int64_t e = 0;
  bool neg = false;
};
struct Box {
  End lo, hi;
};

constexpr int64_t MostExponent = (int64_t)1 << 30;
inline bool fits(const End &a) { return a.e < MostExponent && a.e > -MostExponent; }
inline bool fits(const Box &b) { return fits(b.lo) && fits(b.hi); }

// The magnitude m, and a part of a unit more if rest, times 2^e
inline End rounded(Wide m, bool rest, bool neg, int64_t e, bool up) {
  if (!m) { // only a part of a unit
    return rest && up != neg ? End{(uint64_t)1 << 63, e - 63, neg} : End{};
  }
  const int k = ball64::length(m) - 64;
  uint64_t a;
  if (k > 0) {
    rest |= ball64::anyBelow(m, k);
    a = (uint64_t)(m >> k);
  } else {
    a = (uint64_t)m << -k;
    if (rest && k < 0) { // the rest lies below the last bit of m, and so below one of a
      if (up != neg) {
        a += (uint64_t)1 << -k; // m + 1
        if (!(a >> 63)) {
          return {(uint64_t)1 << 63, e + k + 1, neg};
        }
      }
      return {a, e + k, neg};
    }
  }
  e += k;
  if (rest && up != neg && !++a) {
    a = (uint64_t)1 << 63;
    ++e;
  }
  return {a, e, neg};
}
inline End minus(End a) {
  a.neg = !a.neg && a.m;
  return a;
}
inline int compareMagnitudes(const End &a, const End &b) {
  return !a.m || !b.m ? (a.m != 0) - (b.m != 0) : a.e != b.e ? (a.e < b.e ? -1 : 1) : a.m != b.m ? (a.m < b.m ? -1 : 1) : 0;
}
inline int sign(const End &a) { return !a.m ? 0 : a.neg ? -1 : 1; }
inline int compare(const End &a, const End &b) {
  const int s = sign(a), t = sign(b);
  return s != t ? (s < t ? -1 : 1) : s < 0 ? compareMagnitudes(b, a) : compareMagnitudes(a, b);
}
inline const End &least(const End &a, const End &b) { return compare(a, b) <= 0 ? a : b; }
inline const End &greatest(const End &a, const End &b) { return compare(a, b) >= 0 ? a : b; }

inline End add(End a, End b, bool up) {
  if (!a.m || !b.m) {
    return a.m ? a : b;
  }
  if (compareMagnitudes(a, b) < 0) {
    std::swap(a, b);
  }
  const int64_t k = a.e - b.e; // >= 0. a gets 62 places more
  const Wide x = (Wide)a.m << 62, y = k <= 62 ? (Wide)b.m << (62 - k) : ball64::shiftRight(b.m, k - 62);
  const bool rest = k > 62 && ball64::anyBelow(b.m, k - 62);
  if (a.neg == b.neg) {
    return rounded(x + y, rest, a.neg, a.e - 62, up);
  }
  return rounded(x - y - rest, rest, a.neg, a.e - 62, up); // x - (y + part) = (x - y - 1) + (1 - part)
}
inline End multiply(const End &a, const End &b, bool up) { return !a.m || !b.m ? End{} : rounded((Wide)a.m * b.m, false, a.neg != b.neg, a.e + b.e, up); }
inline End divide(const End &a, const End &b, bool up) { // b is not 0
  if (!a.m) {
    return {};
  }
  Wide q = 0;
  bool rest = false;
  ball64::divide((Wide)a.m, 64, b.m, q, rest); // at most 65 bits
  return rounded(q, rest, a.neg != b.neg, a.e - 64 - b.e, up);
}

inline Box add(const Box &x, const Box &y) { return {add(x.lo, y.lo, false), add(x.hi, y.hi, true)}; }
inline Box minus(const Box &x) { return {minus(x.hi), minus(x.lo)}; }
inline Box smaller(const Box &x, const Box &y) { return {least(x.lo, y.lo), least(x.hi, y.hi)}; }
inline Box larger(const Box &x, const Box &y) { return {greatest(x.lo, y.lo), greatest(x.hi, y.hi)}; }
inline Box absolute(const Box &x) { return sign(x.lo) >= 0 ? x : sign(x.hi) <= 0 ? minus(x) : Box{{}, greatest(minus(x.lo), x.hi)}; }
inline Box multiply(const Box &x, const Box &y) {
  const End *p[4][2] = {{&x.lo, &y.lo}, {&x.lo, &y.hi}, {&x.hi, &y.lo}, {&x.hi, &y.hi}};
  Box z{multiply(x.lo, y.lo, false), multiply(x.lo, y.lo, true)};
  for (int i = 1; i < 4; ++i) {
    z.lo = least(z.lo, multiply(*p[i][0], *p[i][1], false));
    z.hi = greatest(z.hi, multiply(*p[i][0], *p[i][1], true));
  }
  return z;
}
inline Box square(const Box &x) { // the same number twice: never below 0
  const Box a = absolute(x);
  return {multiply(a.lo, a.lo, false), multiply(a.hi, a.hi, true)};
}
inline bool divide(const Box &x, const Box &y, Box &z) {
  if (sign(y.lo) <= 0 && sign(y.hi) >= 0) {
    return false;
  }
  const End *p[4][2] = {{&x.lo, &y.lo}, {&x.lo, &y.hi}, {&x.hi, &y.lo}, {&x.hi, &y.hi}};
  z = {divide(x.lo, y.lo, false), divide(x.lo, y.lo, true)};
  for (int i = 1; i < 4; ++i) {
    z.lo = least(z.lo, divide(*p[i][0], *p[i][1], false));
    z.hi = greatest(z.hi, divide(*p[i][0], *p[i][1], true));
  }
  return true;
}

inline Box ofBall(const Ball64 &b) {
  const Wide m = b.m;
  if (b.r > m) { // on both sides of 0
    const End below = rounded((Wide)b.r - m, false, true, b.e, false), above = rounded((Wide)b.r + m, false, false, b.e, true);
    return b.neg ? Box{minus(above), minus(below)} : Box{below, above};
  }
  return b.neg ? Box{rounded(m + b.r, false, true, b.e, false), rounded(m - b.r, false, true, b.e, true)}
               : Box{rounded(m - b.r, false, false, b.e, false), rounded(m + b.r, false, false, b.e, true)};
}
// A function of one number. v is the square root, the others are those of firstFunction
inline bool at(char f, const End &a, Box &z) {
  const Ball64 x{a.m, 0, (int32_t)a.e, a.neg};
  Ball64 y;
  if (!fits(a) || !(f == 'v' ? ball64::root(x, y) : firstFunction(f, x, y))) {
    return false;
  }
  z = ofBall(y);
  return true;
}
inline bool rising(char f, const Box &x, Box &z) {
  Box a, b;
  if (!at(f, x.lo, a) || !at(f, x.hi, b)) {
    return false;
  }
  z = {a.lo, b.hi};
  return true;
}
// A number that is 0 may come out a little below. So an end that is that near to 0 counts as 0, as in sqrt of lib/precise_reals.edoxa
inline bool root(Box x, Box &z) {
  if (x.lo.neg) {
    End limit = x.hi;
    limit.e -= 50;
    if (sign(x.hi) <= 0 || compareMagnitudes(x.lo, limit) > 0) {
      return false;
    }
    x.lo = {};
  }
  return rising('v', x, z);
}

// The greatest whole number =< a, if it is short
inline bool floorOf(const End &a, int64_t &n) {
  if (!a.m) {
    n = 0;
    return true;
  }
  if (a.e > -2) {
    return false;
  }
  const uint64_t w = a.e <= -64 ? 0 : a.m >> -a.e;
  const bool rest = a.e <= -64 || (a.m & (((uint64_t)1 << -a.e) - 1));
  n = a.neg ? -(int64_t)w - rest : (int64_t)w;
  return true;
}
// sin and cos: the ends, and 1 or -1 if a multiple of pi, plus a quarter turn for sin, lies between
inline bool wave(char f, const Box &x, Box &z) {
  constexpr Box Pi{{0xC90FDAA22168C234u, -62, false}, {0xC90FDAA22168C235u, -62, false}}, Half{{(uint64_t)1 << 63, -64, true}, {(uint64_t)1 << 63, -64, true}};
  Box turns, a, b;
  int64_t from, to;
  if (!divide(x, Pi, turns)) {
    return false;
  }
  if (f == 's') {
    turns = add(turns, Half);
  }
  if (!floorOf(minus(turns.lo), from) || !floorOf(turns.hi, to)) {
    return false;
  }
  from = -from; // the whole numbers from .. to lie in turns
  const End one{(uint64_t)1 << 63, -63, false};
  if (to > from) {
    z = {minus(one), one};
    return true;
  }
  if (!at(f, x.lo, a) || !at(f, x.hi, b)) {
    return false;
  }
  z = {least(a.lo, b.lo), greatest(a.hi, b.hi)};
  if (to == from) {
    (to & 1 ? z.lo : z.hi) = to & 1 ? minus(one) : one;
  }
  z = {greatest(z.lo, minus(one)), least(z.hi, one)};
  return true;
}
inline bool function(char f, const Box &x, Box &z) {
  switch (f) {
  case 'v': return root(x, z);
  case 's': case 'c': return wave(f, x, z);
  case 'l': return sign(x.lo) > 0 && rising(f, x, z);
  case 'e': case 'a': return rising(f, x, z);
  }
  return false;
}

} // namespace box
