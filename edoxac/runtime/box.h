// Boxes: intervals [lo, hi] that hold the values of an expression for all numbers of a piece at once (PLAN.md, "Whole intervals"). A ball
// (ball64.h) stands for one number that is not known better; a box is as wide as it is. Its ends have 64 bits, or more as in
// box_long.h, the lower one rounded down and the upper one up. So a square does not go below 0, as it would with a middle and a radius.
// An operation is false where it says nothing: the divisor may be 0, or a number is too large.
#pragma once

#include "ball64.h"

#include <optional>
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
template <class E> struct BoxOf {
  E lo, hi;
};
using Box = BoxOf<End>;

constexpr int64_t MostExponent = (int64_t)1 << 30;
inline bool fits(const End &a) { return a.e < MostExponent && a.e > -MostExponent; }
template <class E> bool fits(const BoxOf<E> &b) { return fits(b.lo) && fits(b.hi); }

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
inline End power(int64_t e, const End &) { return {(uint64_t)1 << 63, e - 63, false}; } // 2^e, in the kind of the second
inline Box pi(const End &) { return {{0xC90FDAA22168C234u, -62, false}, {0xC90FDAA22168C235u, -62, false}}; }
inline bool tiny(const End &a, const End &b) { // is |a| so small next to |b| that it is no more than a rounding?
  End limit = b;
  limit.e -= 50;
  return compareMagnitudes(a, limit) <= 0;
}

// ---- boxes of ends of any kind E, which has minus, compare, sign, add, multiply, divide, at, floorOf, and numbers as below ----

template <class E> const E &least(const E &a, const E &b) { return compare(a, b) <= 0 ? a : b; }
template <class E> const E &greatest(const E &a, const E &b) { return compare(a, b) >= 0 ? a : b; }

template <class E> BoxOf<E> add(const BoxOf<E> &x, const BoxOf<E> &y) { return {add(x.lo, y.lo, false), add(x.hi, y.hi, true)}; }
template <class E> BoxOf<E> minus(const BoxOf<E> &x) { return {minus(x.hi), minus(x.lo)}; }
template <class E> BoxOf<E> smaller(const BoxOf<E> &x, const BoxOf<E> &y) { return {least(x.lo, y.lo), least(x.hi, y.hi)}; }
template <class E> BoxOf<E> larger(const BoxOf<E> &x, const BoxOf<E> &y) { return {greatest(x.lo, y.lo), greatest(x.hi, y.hi)}; }
template <class E> BoxOf<E> both(const BoxOf<E> &x, const BoxOf<E> &y) { return {least(x.lo, y.lo), greatest(x.hi, y.hi)}; } // what is in x or in y
template <class E> BoxOf<E> common(const BoxOf<E> &x, const BoxOf<E> &y) { return {greatest(x.lo, y.lo), least(x.hi, y.hi)}; } // what is in both
template <class E> BoxOf<E> absolute(const BoxOf<E> &x) {
  return sign(x.lo) >= 0 ? x : sign(x.hi) <= 0 ? minus(x) : BoxOf<E>{{}, greatest(minus(x.lo), x.hi)};
}
template <class E> BoxOf<E> multiply(const BoxOf<E> &x, const BoxOf<E> &y) {
  if (sign(x.lo) >= 0) {
    return {multiply(sign(y.lo) >= 0 ? x.lo : x.hi, y.lo, false), multiply(sign(y.hi) >= 0 ? x.hi : x.lo, y.hi, true)};
  }
  if (sign(x.hi) <= 0) {
    return minus(multiply(minus(x), y));
  }
  if (sign(y.lo) >= 0 || sign(y.hi) <= 0) {
    return multiply(y, x);
  }
  return {least(multiply(x.lo, y.hi, false), multiply(x.hi, y.lo, false)), greatest(multiply(x.lo, y.lo, true), multiply(x.hi, y.hi, true))};
}
template <class E> BoxOf<E> square(const BoxOf<E> &x) { // the same number twice: never below 0
  const BoxOf<E> a = absolute(x);
  return {multiply(a.lo, a.lo, false), multiply(a.hi, a.hi, true)};
}
template <class E> bool divide(const BoxOf<E> &x, const BoxOf<E> &y, BoxOf<E> &z) {
  if (sign(y.lo) <= 0 && sign(y.hi) >= 0) {
    return false;
  }
  if (sign(y.lo) < 0) {
    return divide(minus(x), minus(y), z);
  }
  z = {divide(x.lo, sign(x.lo) >= 0 ? y.hi : y.lo, false), divide(x.hi, sign(x.hi) >= 0 ? y.lo : y.hi, true)};
  return true;
}

template <class E> bool rising(char f, const BoxOf<E> &x, BoxOf<E> &z) {
  BoxOf<E> a, b;
  if (!at(f, x.lo, a) || !at(f, x.hi, b)) {
    return false;
  }
  z = {a.lo, b.hi};
  return true;
}
// A number that is 0 may come out a little below. So an end that is that near to 0 counts as 0, as in sqrt of lib/precise_reals.edoxa
template <class E> bool root(BoxOf<E> x, BoxOf<E> &z) {
  if (sign(x.lo) < 0) {
    if (sign(x.hi) <= 0 || !tiny(x.lo, x.hi)) {
      return false;
    }
    x.lo = {};
  }
  return rising('v', x, z);
}

// sin and cos: the ends, and 1 or -1 if a multiple of pi, plus a quarter turn for sin, lies between
template <class E> bool wave(char f, const BoxOf<E> &x, BoxOf<E> &z) {
  const E one = power(0, x.lo), half = minus(power(-1, x.lo));
  BoxOf<E> turns, a, b;
  int64_t from, to;
  if (!divide(x, pi(x.lo), turns)) {
    return false;
  }
  if (f == 's') {
    turns = add(turns, BoxOf<E>{half, half});
  }
  if (!floorOf(minus(turns.lo), from) || !floorOf(turns.hi, to)) {
    return false;
  }
  from = -from; // the whole numbers from .. to lie in turns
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
template <class E> bool function(char f, const BoxOf<E> &x, BoxOf<E> &z) {
  switch (f) {
  case 'v': return root(x, z);
  case 's': case 'c': return wave(f, x, z);
  case 'l': return sign(x.lo) > 0 && rising(f, x, z);
  case 'e': case 'a': return rising(f, x, z);
  }
  return false;
}

// ---- slopes ----
//
// What is known of a number that depends on the argument x, for all x of a piece: its value v; its value c in one place m of the piece; and
// its slope s, a box that holds (F x - F m) / (x - m) for all x of the piece but m. So F x is in c + s (x - m) too, which is
// narrower than v on a short piece. The rules are algebra and hold for min, max and abs, which have no derivative
template <class E> struct Slope {
  BoxOf<E> v, c, s;
  bool fixed = true;  // the same number for all x: c is v, and s is 0
  bool known = true;  // is there an s?
};
template <class E> Slope<E> fixedAt(const BoxOf<E> &b) { return {b, b, {}}; }

// s of the operation op, for operands with slopes and the result z with its v and c. y is x if there is only one
// turned, if it is given: cos x for sin, sin x for cos; or it is empty, and filled, as it costs more than all the rest and is the same for all arguments
template <class E>
bool slopeOf(char op, bool same, const Slope<E> &x, const Slope<E> &y, const Slope<E> &z, BoxOf<E> &s, std::optional<BoxOf<E>> *turned = nullptr) {
  const E one = power(0, x.v.lo);
  BoxOf<E> t;
  switch (op) {
  case '+': s = add(x.s, y.s); return true;
  case '-': s = add(x.s, minus(y.s)); return true;
  case '*': // x y - c d = (x - c) y + c (y - d)
    s = same ? multiply(x.s, add(x.v, x.c)) : add(multiply(x.s, y.v), multiply(x.c, y.s));
    return true;
  case '/': // x / y - c / d = ((x - c) - (c / d) (y - d)) / y
    return divide(add(x.s, minus(multiply(z.c, y.s))), y.v, s);
  case '~': s = minus(x.s); return true;
  case '|':
    s = sign(x.v.lo) >= 0 ? x.s : sign(x.v.hi) <= 0 ? minus(x.s) : both(x.s, minus(x.s));
    return true;
  case '<': case '>': { // the slope of the one that it is for all x; else one of both, or between them
    const Slope<E> &a = op == '<' ? x : y, &b = op == '<' ? y : x;
    s = compare(a.v.hi, b.v.lo) <= 0 ? x.s : compare(b.v.hi, a.v.lo) <= 0 ? y.s : both(x.s, y.s);
    return true;
  }
  case 'v': return sign(x.v.lo) >= 0 && divide(x.s, add(z.v, z.c), s); // below 0 the root counts as 0, and the quotient would be another one
  case 'e': s = multiply(z.v, x.s); return true;
  case 'l': return divide(x.s, x.v, s);
  case 's': case 'c':
    if (turned && *turned) {
      t = **turned;
    } else if (!function(op == 's' ? 'c' : 's', x.v, t)) {
      return false;
    }
    if (turned) {
      *turned = t;
    }
    s = multiply(op == 's' ? t : minus(t), x.s);
    return true;
  case 'a': return divide(x.s, add(BoxOf<E>{one, one}, square(x.v)), s);
  }
  return false;
}
// Makes v narrower with s. x is the argument itself: its v is the piece, and its c the place m
template <class E> void narrow(Slope<E> &z, const Slope<E> &x) {
  if (!z.fixed && z.known) {
    z.v = common(z.v, add(z.c, multiply(z.s, add(x.v, minus(x.c)))));
  }
}

} // namespace box
