// sqrt, exp, log, sin, cos, arctan and pi for balls: what lib/precise_reals.edoxa has under the same names, step by step, so the balls are the
// same to the last bit and the proofs in proofs/EdoxaProofs (Exp, Trig, Arctan, Log, PrecisePi, Fits) hold here too: change all three
// together. There the steps take longer than the arithmetic for few bits, so the library comes here for up to FunctionBits, and
// goes on by itself for more, where it leaves other processes their turn. The ways with whole numbers and tables (quick.h, quick256.h,
// fixed.h for exp, sin and cos) are not in the library; they have proofs of their own (Quick*.lean, Fixed.lean, FixedTrig.lean). proofs/check.sh compares this with the models, and
// tests/functions_test.edoxa with the library. Part of bigint.cc.
namespace functions {

Ball exactly(Big m, int64_t e = 0) { return {std::move(m), {}, e}; }
Ball whole(int64_t n) { return exactly(ofInt(n)); }
Ball around(Mag r, int64_t e) { return {{}, std::move(r), e}; } // 0 +- r * 2^e
Ball unit(int64_t e) { return around({1}, e); }
Ball negated(Ball b) {
  b.m.neg = !b.m.neg && !b.m.m.empty();
  return b;
}
int64_t length(const Big &b) { return lengthOf(b.m); }
int64_t length(int64_t n) { return n ? 64 - __builtin_clzll(n < 0 ? 0 - (uint64_t)n : (uint64_t)n) : 0; }
Big magnitude(const Ball &b) { return {false, b.m.m}; }

// Balls in machine numbers (ball128.h), which give the same in less time where all fits
bool isShort(int64_t p) { return p >= 4 && p <= ball128::MostBits; }
bool shortOf(const Ball &b, Ball128 &z) {
  if (lengthOf(b.m.m) > ball128::MostBits || b.r.size() > 1 || lengthOf(b.r) > 32 || std::abs(b.e) > ball128::MostExponent) {
    return false;
  }
  const Mag &m = b.m.m;
  z = {(Wide)(m.size() > 1 ? m[1] : 0) << 64 | (m.empty() ? 0 : m[0]), (uint32_t)(b.r.empty() ? 0 : b.r[0]), b.e, b.m.neg};
  return true;
}
Ball longOf(const Ball128 &z) {
  Ball b;
  for (Wide m = z.m; m; m >>= 64) {
    b.m.m.push_back((Limb)m);
  }
  b.m.neg = z.neg;
  if (z.r) {
    b.r.push_back(z.r);
  }
  b.e = z.e;
  return b;
}

// The operations with p bits
struct With {
  int64_t p;
  Ball add(const Ball &x, const Ball &y) const { return sum(x, y, false); }
  Ball sub(const Ball &x, const Ball &y) const { return sum(x, y, true); }
  Ball sum(const Ball &x, const Ball &y, bool minus) const {
    Ball128 a, b, z;
    return isShort(p) && shortOf(x, a) && shortOf(y, b) && ball128::add(a, b, minus, p, z) ? longOf(z) : addBalls(x, y, p, minus);
  }
  Ball mul(const Ball &x, const Ball &y) const {
    Ball128 a, b, z;
    return isShort(p) && shortOf(x, a) && shortOf(y, b) && ball128::multiply(a, b, p, z) ? longOf(z) : mulBalls(x, y, p);
  }
  Ball div(const Ball &x, const Ball &y) const {
    Ball128 a, b, z;
    return isShort(p) && shortOf(x, a) && shortOf(y, b) && ball128::divide(a, b, p, z) ? longOf(z) : divBalls(x, y, p);
  }
  Ball rounded(Big m, Mag r, int64_t e) const {
    Ball b{std::move(m), std::move(r), e};
    roundTo(b, p);
    return b;
  }
  bool below(const Ball &x, const Ball &y) const { // an error if it is not known
    const Ball d = sub(x, y);
    const int c = cmpMag(d.m.m, d.r);
    if (d.m.neg && c > 0) {
      return true;
    }
    if (d.m.neg || c < 0) {
      tooFew();
    }
    return false;
  }
};

Ball sqrt(const Ball &x, int64_t p) {
  if (Ball128 a, z; isShort(p) && shortOf(x, a) && ball128::root(a, p, z)) {
    return longOf(z);
  }
  const bool negative = x.m.neg, short_ = negative || cmpMag(x.m.m, x.r) < 0; // m < r
  if (negative && cmpMag(x.m.m, x.r) > 0) {
    edoxa_fatal("sqrt: the number is negative");
  }
  const int64_t k = 2 * std::max<int64_t>(0, p - length(x.m) / 2 + 2) + (x.e & 1), f = (x.e - k) / 2;
  Mag rest;
  if (short_) {
    const Big high = negative ? add({false, x.r}, {false, x.m.m}, true) : add({false, x.r}, x.m, false);
    Mag end = addMag(sqrtMag(shifted(high, k).m, rest), {1});
    return With{p}.rounded({false, end}, end, f - 1);
  }
  if (x.m.m.empty()) {
    return {};
  }
  Mag s = sqrtMag(magnitudeShifted(x.m.m, k), rest), r;
  if (!x.r.empty()) {
    Mag over;
    divMag(magnitudeShifted(x.r, k), s, r, over);
    if (!over.empty()) {
      r = addMag(r, {1});
    }
  }
  if (!rest.empty()) {
    r = addMag(r, {1});
  }
  return With{p}.rounded({false, std::move(s)}, std::move(r), f);
}

// The factors of the series: k, or 2k (2k + 1) for the sine
Limb factor(bool sine, int64_t k) { return sine ? (Limb)(2 * k) * (Limb)(2 * k + 1) : (Limb)k; }
int64_t terms(bool sine, int64_t q, int64_t w) {
  int64_t l = 0;
  for (int64_t i = 1;; ++i) {
    l += length((int64_t)factor(sine, i)) - 1;
    if (q * i + l >= w) {
      return i;
    }
  }
}
struct Part {
  Big p, q, t;
};
Part split(bool sine, const Big &h, int64_t b, bool last, int64_t a, int64_t c) {
  if (c == a + 1) {
    return {h, {false, ofLimb(factor(sine, c))}, h};
  }
  const int64_t d = (a + c) / 2;
  const Part x = split(sine, h, b, false, a, d), y = split(sine, h, b, last, d, c);
  return {last ? Big{} : ::mul(x.p, y.p), ::mul(x.q, y.q), ::add(shifted(::mul(x.t, y.q), b * (c - d)), ::mul(x.p, y.t), false)};
}
Ball series(bool sine, const Big &h, int64_t b, int64_t n, int64_t w, const With &o) {
  Part s = split(sine, h, b, true, 0, n);
  return o.add(o.add(whole(1), o.div(exactly(std::move(s.t), -(b * n)), exactly(std::move(s.q)))), unit(-w));
}
// first_piece: its length b, and h
int64_t firstPiece(const Big &y, int64_t a, int64_t w, Big &h) {
  const int64_t b = std::min(w, std::max(a + 8, 3 * a));
  h = shifted(y, b - w);
  return b;
}

// exp_pieces: e^y or e^-y for y = Y / 2^w < 2^-a
Ball expPieces(Big y, bool negative, int64_t a, int64_t w) {
  const With o{w};
  Ball z = whole(1);
  for (Big h; !y.m.empty();) {
    const int64_t l = firstPiece(y, a, w, h);
    if (!h.m.empty()) {
      const int64_t n = terms(false, l - length(h), w);
      y = ::add(y, shifted(h, w - l), true);
      h.neg = negative;
      z = o.mul(z, series(false, h, l, n, w, o));
    }
    a = l;
  }
  return z;
}
Ball expLong(const Ball &x, int64_t p) { // exp_here of the library
  const With all{p};
  const int64_t b = length(x.m) + x.e;
  if (lengthOf(x.r) + x.e > 0) {
    tooFew();
  }
  if (b > 61) {
    edoxa_fatal("exp: the exponent is too large");
  }
  Ball z = whole(1);
  if (!x.m.m.empty()) {
    const int64_t s = std::max<int64_t>(0, b + 16), w = p + s + 2 * length(p) + 8;
    const With o{w};
    z = expPieces(shifted(magnitude(x), x.e - s + w), x.m.neg, s - b, w);
    z = o.add(z, o.mul(z, unit(1 - w)));
    int64_t i = 0;
    if (Ball128 a, b; isShort(w) && shortOf(z, a)) {
      for (; i < s && ball128::multiply(a, a, w, b); ++i) {
        a = b;
      }
      z = longOf(a);
    }
    for (; i < s; ++i) {
      z = squareBall(z, w);
    }
  }
  return all.mul(z, x.r.empty() ? whole(1) : all.add(whole(1), around(x.r, x.e + 1)));
}

// A result of quick256.h with its error
Ball ballOf(const quick256::Quad &a, bool neg, int64_t e) {
  Mag m{a.v[0], a.v[1], a.v[2], a.v[3]};
  trim(m);
  neg = neg && !m.empty();
  return {{neg, std::move(m)}, {quick256::Error}, e};
}
Ball rounded(Ball b, int64_t p) { return With{p}.rounded(std::move(b.m), std::move(b.r), b.e); }

// exp, log, sin, cos and arctan of a ball in machine numbers, as compute gives them. False if quick.h is not for it, or if something does not fit
bool shortCase(char f, const Ball128 &x, int64_t p, Ball128 &y) {
  if (!isShort(p) || (f != 'l' && ball64::length((uint64_t)x.r) + x.e > 0)) {
    return false;
  }
  const Ball128 zero, one = ball128::whole(1), off{0, x.r, x.e, false};
  Ball128 z, c;
  switch (f) {
  case 'e':
    return quick::exp(x, p, z) && (!x.r || ball128::add(one, {0, x.r, x.e + 1, false}, false, p, c)) && ball128::multiply(z, x.r ? c : one, p, y);
  case 'l':
    return !x.neg && x.m > x.r && (x.m & (x.m - 1)) && quick::log(x, p, z) &&
           (!x.r || ball128::divide({0, x.r, 0, false}, {x.m - x.r, 0, 0, false}, p, c)) && ball128::add(z, x.r ? c : zero, false, p, y);
  case 's': case 'c': // both must fit, as in sinCos
    return quick::sinCos(x, p, z, c) && (!x.r || (ball128::add(z, off, false, p, z) && ball128::add(c, off, false, p, c))) &&
           ball128::add(f == 's' ? z : c, zero, false, p, y);
  case 'a': return quick::arctan(x, p, z) && ball128::add(z, x.r ? off : zero, false, p, y);
  }
  return false;
}

// The middle of x for fixed.h: |x| * 2^(64 n), cut off
bool isFixed(const Ball &x) { return !x.m.m.empty() && length(x.m) + x.e <= 20 && x.e >= -((int64_t)1 << 40); }
void fixedOf(const Ball &x, size_t n, Limb *F) {
  const Mag V = magnitudeShifted(x.m.m, x.e + 64 * (int64_t)n);
  std::copy(V.begin(), V.end(), F);
}
// e^x for it, not yet rounded. False if x is not for this
bool expFixed(const Ball &x, int64_t p, Ball &z) {
  if (p < 4 || p > fixed::MostBits || !isFixed(x)) {
    return false;
  }
  const size_t n = fixed::limbsFor(p);
  Limb F[fixed::MostLimbs + 1] = {};
  fixedOf(x, n, F);
  Mag m(n);
  int64_t k;
  if (!fixed::exp(F, x.m.neg, n, m.data(), k)) {
    return false;
  }
  trim(m);
  z = {{false, std::move(m)}, {fixed::Error}, k + 3 - 64 * (int64_t)n};
  return true;
}
// What does not fit into 128 bits
Ball exp256(const Ball &x, int64_t p) {
  quick256::Quad a;
  int64_t k;
  Ball z;
  if (lengthOf(x.r) + x.e > 0) {
    return expLong(x, p); // an error
  }
  if (p >= 4 && p <= quick256::MostBits && quick256::exp(x.m.m.data(), x.m.m.size(), x.e, x.m.neg, a, k)) {
    z = ballOf(a, false, k - 254);
  } else if (!expFixed(x, p, z)) {
    return expLong(x, p);
  }
  const Ball y = rounded(std::move(z), p + 8);
  const With all{p};
  return all.mul(y, x.r.empty() ? whole(1) : all.add(whole(1), around(x.r, x.e + 1)));
}
Ball exp(const Ball &x, int64_t p) {
  Ball128 a, z, y;
  const bool fits = isShort(p) && shortOf(x, a);
  if (fits && shortCase('e', a, p, y)) {
    return longOf(y);
  }
  if (!fits || lengthOf(x.r) + x.e > 0 || !quick::exp(a, p, z)) {
    return exp256(x, p);
  }
  const With all{p};
  return all.mul(longOf(z), x.r.empty() ? whole(1) : all.add(whole(1), around(x.r, x.e + 1)));
}

// sin_pieces: for y = Y / 2^v < 2^-a, from the angle 0
void sinPieces(Big y, int64_t a, int64_t v, const With &o, Ball &s, Ball &c) {
  s = whole(0);
  c = whole(1);
  for (Big h; !y.m.empty();) {
    const int64_t l = firstPiece(y, a, v, h);
    if (!h.m.empty()) {
      const int64_t n = terms(true, 2 * (l - length(h)), v - a);
      Big square = ::mul(h, h);
      square.neg = true;
      const Ball u = o.mul(exactly(h, -l), series(true, square, 2 * l, n, v - a, o)), z = sqrt(o.sub(whole(1), o.mul(u, u)), o.p);
      Ball next = o.add(o.mul(s, z), o.mul(c, u));
      c = o.sub(o.mul(c, z), o.mul(s, u));
      s = std::move(next);
      y = ::add(y, shifted(h, v - l), true);
    }
    a = l;
  }
}
void sinCosLong(const Ball &x, int64_t p, Ball &sine, Ball &cosine) { // sin_cos of the library
  const With all{p};
  const int64_t b = length(x.m) + x.e;
  if (lengthOf(x.r) + x.e > 0 || b > 1048576) {
    tooFew();
  }
  Ball s = whole(0), c = whole(1);
  if (x.m.m.empty()) {
  } else if (2 * b <= -p - 8) {
    s = all.add(exactly(x.m, x.e), unit(b - p - 8));
    c = all.add(c, unit(-p - 8));
  } else {
    const int64_t k = std::max<int64_t>(0, b + 8), w = p + 2 * k + 2 * length(p) + 8, v = w + k - b;
    const With o{w};
    sinPieces(shifted(magnitude(x), x.e - k + v), k - b, v, o, s, c);
    s = o.add(s, unit(-v));
    c = o.add(c, unit(-v));
    if (x.m.neg) {
      s = negated(std::move(s));
    }
    int64_t i = 0;
    if (Ball128 a, b, t, d, u; isShort(w) && shortOf(s, a) && shortOf(c, b)) {
      const Ball128 one = ball128::whole(1);
      for (; i < k && ball128::add(a, a, false, w, t) && ball128::multiply(t, b, w, d) && ball128::multiply(t, a, w, u) &&
             ball128::add(one, u, true, w, u);
           ++i) {
        a = d;
        b = u;
      }
      s = longOf(a);
      c = longOf(b);
    }
    for (; i < k; ++i) {
      const Ball t = o.add(s, s);
      Ball next = o.mul(t, c);
      c = o.sub(whole(1), o.mul(t, s));
      s = std::move(next);
    }
  }
  sine = x.r.empty() ? std::move(s) : all.add(s, around(x.r, x.e));
  cosine = x.r.empty() ? std::move(c) : all.add(c, around(x.r, x.e));
}

Ball cubeOf(const Ball &u, const With &o) {
  const Ball b = o.rounded({}, addMag(u.m.m, u.r), u.e);
  if (lengthOf(b.r) + b.e > -1) {
    tooFew();
  }
  if (b.e < -((int64_t)1 << 60)) {
    edoxa_fatal("precise: the number is too large or too close to 0");
  }
  return around(mulMag(mulMag(b.r, b.r), b.r), 3 * b.e);
}
Ball turnedOn(const Ball &y, const Ball &s, const Ball &c, const With &o) {
  const Ball u = o.div(s, c);
  return o.add(o.add(y, u), cubeOf(u, o));
}
Ball middle(Ball b) { return exactly(std::move(b.m), b.e); }

// The same with fixed.h: a small angle takes more limbs, so that its sine has p bits too
bool sinCosFixed(const Ball &x, int64_t p, Ball &sine, Ball &cosine) {
  if (p < 4 || p > fixed::MostBits || !isFixed(x)) {
    return false;
  }
  const size_t n = fixed::limbsFor(p + std::max<int64_t>(0, -(length(x.m) + x.e)));
  if (n > fixed::MostLimbs) {
    return false;
  }
  Limb F[fixed::MostLimbs + 1] = {};
  fixedOf(x, n, F);
  Mag s(n), c(n);
  bool below, left;
  if (!fixed::sinCos(F, x.m.neg, n, s.data(), below, c.data(), left)) {
    return false;
  }
  trim(s);
  trim(c);
  below = below && !s.empty();
  left = left && !c.empty();
  sine = {{below, std::move(s)}, {fixed::Error}, 3 - 64 * (int64_t)n};
  cosine = {{left, std::move(c)}, {fixed::Error}, 3 - 64 * (int64_t)n};
  return true;
}
// What does not fit into 128 bits
void sinCos256(const Ball &x, int64_t p, Ball &sine, Ball &cosine) {
  quick256::Quad s, c;
  bool below, left;
  if (lengthOf(x.r) + x.e > 0) {
    return sinCosLong(x, p, sine, cosine); // an error
  }
  if (p >= 4 && p <= quick256::MostBits && quick256::sinCos(x.m.m.data(), x.m.m.size(), x.e, x.m.neg, p, s, below, c, left)) {
    sine = ballOf(s, below, -254);
    cosine = ballOf(c, left, -254);
  } else if (!sinCosFixed(x, p, sine, cosine)) {
    return sinCosLong(x, p, sine, cosine);
  }
  sine = rounded(std::move(sine), p + 8);
  cosine = rounded(std::move(cosine), p + 8);
  if (!x.r.empty()) {
    const With all{p};
    sine = all.add(sine, around(x.r, x.e));
    cosine = all.add(cosine, around(x.r, x.e));
  }
}
void sinCos(const Ball &x, int64_t p, Ball &sine, Ball &cosine) {
  Ball128 a, s, c;
  if (!isShort(p) || !shortOf(x, a) || lengthOf(x.r) + x.e > 0 || !quick::sinCos(a, p, s, c)) {
    return sinCos256(x, p, sine, cosine);
  }
  const Ball128 d{0, a.r, a.e, false};
  Ball128 y, z;
  if (!a.r) {
    sine = longOf(s);
    cosine = longOf(c);
  } else if (ball128::add(s, d, false, p, y) && ball128::add(c, d, false, p, z)) {
    sine = longOf(y);
    cosine = longOf(z);
  } else {
    const With all{p};
    sine = all.add(longOf(s), around(x.r, x.e));
    cosine = all.add(longOf(c), around(x.r, x.e));
  }
}
Ball arctanFormula(const Ball &x, const With &o) {
  return o.div(x, o.add(whole(1), o.mul(o.mul(o.div(whole(7), whole(25)), x), x)));
}
Ball arctanGuess(const Ball &x, const With &o) {
  if (length(x.m) + x.e <= 0) {
    return arctanFormula(x, o);
  }
  return o.sub(o.div(whole(x.m.neg ? -11 : 11), whole(7)), arctanFormula(o.div(whole(1), x), o));
}
Ball arctanNear(const Ball &x, int64_t w, const With &o) {
  const Ball y = middle(w < 20 ? arctanGuess(x, o) : arctanNear(x, w / 3 + 2, With{w / 3 + 12}));
  Ball s, c;
  sinCos(y, o.p, s, c);
  const Ball d = o.add(c, o.mul(x, s));
  if (!o.below({magnitude(y), {}, y.e}, whole(3)) || !o.below(whole(0), d)) {
    tooFew();
  }
  return turnedOn(y, o.sub(o.mul(x, c), s), d, o);
}
Ball arctanLong(const Ball &x, int64_t p) { // arctan_here of the library
  const With all{p};
  if (lengthOf(x.r) + x.e > 0) {
    tooFew();
  }
  const int64_t w = p + 2 * length(p) + 8, b = length(x.m) + x.e;
  const Ball m = middle(x), z = x.m.m.empty()     ? whole(0)
                                : 2 * b <= -p - 8 ? all.add(m, unit(b - p - 8))
                                                  : arctanNear(m, w, With{w});
  return all.add(z, x.r.empty() ? whole(0) : around(x.r, x.e));
}
bool arctanMiddle(const Ball &x, int64_t p, Ball &z) { // arctan of the middle with 256 bits, not yet rounded
  uint64_t s[5];
  if (p < 4 || p > quick256::MostBits || !quick256::arctan(x.m.m.data(), x.m.m.size(), x.e, p, s)) {
    return false;
  }
  Mag m(s, s + 5);
  trim(m);
  const bool neg = x.m.neg && !m.empty();
  z = {{neg, std::move(m)}, {quick256::ArctanError}, -256};
  return true;
}
Ball arctan256(const Ball &x, int64_t p) { // what does not fit into 128 bits
  Ball z;
  if (lengthOf(x.r) + x.e > 0 || !arctanMiddle(x, p, z)) {
    return arctanLong(x, p);
  }
  z = rounded(std::move(z), p + 8);
  const With all{p};
  return all.add(z, x.r.empty() ? whole(0) : around(x.r, x.e));
}
Ball arctan(const Ball &x, int64_t p) {
  Ball128 a, z, y;
  const bool fits = isShort(p) && shortOf(x, a);
  if (fits && shortCase('a', a, p, y)) {
    return longOf(y);
  }
  if (!fits || lengthOf(x.r) + x.e > 0 || !quick::arctan(a, p, z)) {
    return arctan256(x, p);
  }
  const With all{p};
  return all.add(longOf(z), x.r.empty() ? whole(0) : around(x.r, x.e));
}

Ball piNear(int64_t w, const With &o) {
  static const Big Pi100 = add(mul(ofInt(3982441812995697), ofInt(1000000000000000)), ofInt(363688351113952), false);
  const Ball y = w < 280 ? exactly(Pi100, -100) : middle(piNear(w / 3 + 2, With{w / 3 + 12}));
  Ball s, c;
  sinCos(y, o.p, s, c);
  if (!o.below(whole(0), y) || !o.below(y, whole(7)) || !o.below(c, whole(0))) {
    tooFew();
  }
  return turnedOn(y, s, negated(c), o);
}
Ball pi(int64_t p) {
  const int64_t w = p + 2 * length(p) + 8;
  return With{p}.add(piNear(w, With{w}), whole(0));
}

Ball logNear(const Ball &x, int64_t k, int64_t w, const With &o) {
  static const Big Log100 = add(mul(ofInt(878668439483319), ofInt(1000000000000000)), ofInt(573618263538048), false); // log 2 * 2^100, about
  const Ball y = w < 8 ? exactly(mul(ofInt(k), Log100), -100) : middle(logNear(x, k, w / 3 + 2, With{w / 3 + length(k) + 10}));
  const Ball z = o.mul(x, exp(negated(y), o.p)), u = o.div(o.sub(z, whole(1)), o.add(z, whole(1)));
  return o.add(o.add(o.add(y, u), u), cubeOf(u, o));
}
Ball logLong(const Ball &x, int64_t p) { // log_here of the library
  const With all{p};
  const int c = cmpMag(x.m.m, x.r);
  if (x.m.neg ? c >= 0 : c == 0 && x.r.empty()) {
    edoxa_fatal("log: the number is not positive");
  }
  if (x.m.neg || c <= 0) {
    tooFew();
  }
  const int64_t b = length(x.m);
  Ball z = whole(0);
  if (b + x.e != 1 || anyBelow(x.m.m, (size_t)(b - 1))) {
    const int64_t k = cmpMag(shiftLeft(x.m.m, 2), shiftLeft({3}, (size_t)b)) < 0 ? b + x.e - 1 : b + x.e;
    z = logNear(middle(x), k, p, With{p + length(k) + 8});
  }
  return all.add(z, x.r.empty() ? whole(0) : all.div(around(x.r, 0), exactly({false, subMag(x.m.m, x.r)})));
}
// log of the middle, not yet rounded. False if x is not for quick256.h
bool logMiddle(const Ball &x, int64_t p, Ball &z) {
  uint64_t s[5];
  bool neg;
  if (p < 4 || p > quick256::MostBits || x.m.neg || cmpMag(x.m.m, x.r) <= 0 || !quick256::log(x.m.m.data(), x.m.m.size(), x.e, p, s, neg)) {
    return false;
  }
  Mag m(s, s + 5);
  trim(m);
  z = {{neg, std::move(m)}, {quick256::LogError}, -256};
  return true;
}
// What does not fit into 128 bits
Ball log256(const Ball &x, int64_t p) {
  Ball z;
  if (!logMiddle(x, p, z)) {
    return logLong(x, p); // also the errors, and log 1
  }
  z = rounded(std::move(z), p + 8);
  const With all{p};
  return all.add(z, x.r.empty() ? whole(0) : all.div(around(x.r, 0), exactly({false, subMag(x.m.m, x.r)})));
}
Ball log(const Ball &x, int64_t p) {
  Ball128 a, z, y;
  const bool fits = isShort(p) && shortOf(x, a);
  if (fits && shortCase('l', a, p, y)) {
    return longOf(y);
  }
  if (!fits || a.neg || a.m <= a.r || (a.m & (a.m - 1)) == 0 || !quick::log(a, p, z)) {
    return log256(x, p);
  }
  const With all{p};
  return all.add(longOf(z), x.r.empty() ? whole(0) : all.div(around(x.r, 0), exactly({false, subMag(x.m.m, x.r)})));
}

// P, S and C are the pieces by themselves, for the test: a mistake there is too small to be seen in most results
Ball compute(char f, const Ball &x, int64_t p) {
  switch (f) {
  case 'v': return sqrt(x, p);
  case 'e': return exp(x, p);
  case 'E': return expLong(x, p);
  case 'l': return log(x, p);
  case 'L': return logLong(x, p);
  case 'a': return arctan(x, p);
  case 'A': return arctanLong(x, p);
  case 'p': return pi(p);
  case 'T': case 'U': case 'V': { // e^t, sin t and cos t with the error by themselves, t = X / 2^128, for the comparison with the proof
    const Mag &m = x.m.m;
    const Wide t = (m.size() > 1 ? (Wide)m[1] << 64 : 0) | (m.empty() ? 0 : m[0]);
    if (f != 'T') {
      Wide s, c;
      quick::trigPart(t, s, c);
      return longOf({f == 'U' ? s : c, quick::Error, -126, false});
    }
    return longOf({quick::expPart(t), quick::Error, -126, false});
  }
  case 'W': case 'M': case 'N': { // the same with 256 bits, t = X / 2^256
    quick256::Quad t{};
    std::copy(x.m.m.data(), x.m.m.data() + x.m.m.size(), t.v);
    if (f != 'W') {
      quick256::Quad s, c;
      quick256::trigPart(t, s, c);
      return ballOf(f == 'M' ? s : c, false, -254);
    }
    return ballOf(quick256::expPart(t), false, -254);
  }
  case 'F': { // and with as many limbs as p bits need, t = X / 2^(64 n)
    const size_t n = fixed::limbsFor(p);
    Mag t = x.m.m, z(n);
    t.resize(n);
    fixed::Room room;
    fixed::expPart(z.data(), t.data(), n, room);
    trim(z);
    return {{false, std::move(z)}, {fixed::Error}, 3 - 64 * (int64_t)n};
  }
  case 'G': case 'H': { // sin and cos in the same way
    const size_t n = fixed::limbsFor(p);
    Mag t = x.m.m, s(n), c(n);
    t.resize(n);
    fixed::Room room;
    fixed::trigPart(s.data(), c.data(), t.data(), n, room);
    Mag &z = f == 'G' ? s : c;
    trim(z);
    return {{false, std::move(z)}, {fixed::Error}, 3 - 64 * (int64_t)n};
  }
  case 'O': { // log with 256 bits by itself, or 0
    Ball z;
    return logMiddle(x, p, z) ? z : whole(0);
  }
  case 'Q': { // and arctan
    Ball z;
    return arctanMiddle(x, p, z) ? z : whole(0);
  }
  case 'P': return expPieces(magnitude(x), x.m.neg, x.e, p);
  }
  Ball s, c;
  if (f == 'X' || f == 'Y') {
    sinCosLong(x, p, s, c);
    return With{p}.add(f == 'X' ? s : c, whole(0));
  }
  if (f == 'S' || f == 'C') {
    sinPieces(magnitude(x), x.e, p + x.e, With{p}, s, c);
    return f == 'S' ? s : c;
  }
  sinCos(x, p, s, c);
  if (f == 'x' || f == 'y') { // as arctan and pi use them
    return f == 'x' ? s : c;
  }
  return With{p}.add(f == 's' ? s : c, whole(0));
}

// The same for the first ball of a node, with 64 bits. compute stops the program if it needs more bits, or if there is no such number; so what
// may come near to that has no first ball: a wide ball that shortCase is not for, and numbers that are very large or very small
bool firstCase(char f, const Ball64 &x, Ball64 &z) {
  const Ball128 a{x.m, x.r, x.e, x.neg};
  Ball128 y;
  if (!shortCase(f, a, 64, y)) {
    const int64_t l = ball64::length(x.m) + (int64_t)x.e;
    if (f == 'l' ? x.neg || x.m <= x.r || (Wide)x.r * 16 > x.m || l > 1048576 || l < -1048576
                 : ball64::length((uint64_t)x.r) + (int64_t)x.e > (x.r ? -4 : 0) || (x.m && l > (f == 'a' ? 64 : 20)) || x.e < -((int64_t)1 << 30)) {
      return false;
    }
    if (!shortOf(compute(f, longOf(a), 64), y)) {
      return false;
    }
  }
  if (y.m >> 64 || y.e != (int32_t)y.e) {
    return false;
  }
  z = {(uint64_t)y.m, y.r, (int32_t)y.e, y.neg};
  return true;
}

} // namespace functions
