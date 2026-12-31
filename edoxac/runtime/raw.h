// Part of bigint.cc. Sums, differences and products of the balls of a run (rawOperation), for numbers of up to Most limbs: the same as addBalls and
// mulBalls, bit by bit, but on the words where they are, and with nothing made in between. What does not fit goes there: with a longer number the
// time for temporary ones does not count. tests/raw_test.cc compares them.

namespace raw {

constexpr size_t Most = 128, Room = 2 * Most + 4;

// The length of n limbs without the zeros above
inline size_t cut(const Limb *a, size_t n) {
  while (n && !a[n - 1]) {
    --n;
  }
  return n;
}
inline int64_t bits(const Limb *a, size_t n) { return n ? 64 * (int64_t)n - __builtin_clzll(a[n - 1]) : 0; }
inline bool below(const Limb *a, size_t n, size_t k) { // is there anything below 2^k?
  const size_t whole = std::min(k / 64, n);
  for (size_t i = 0; i < whole; ++i) {
    if (a[i]) {
      return true;
    }
  }
  return whole < n && k % 64 && a[whole] << (64 - k % 64);
}
inline size_t increased(Limb *a, size_t n) { // a + 1; there is room
  for (size_t i = 0; i < n; ++i) {
    if (++a[i]) {
      return n;
    }
  }
  a[n] = 1;
  return n + 1;
}
// r = a / 2^k, cut off. r may be a
inline size_t down(Limb *r, const Limb *a, size_t n, size_t k) {
  const size_t w = k / 64;
  const int s = (int)(k % 64);
  if (w >= n) {
    return 0;
  }
  for (size_t i = w; i < n; ++i) {
    r[i - w] = s ? a[i] >> s | (i + 1 < n ? a[i + 1] << (64 - s) : 0) : a[i];
  }
  return cut(r, n - w);
}
inline size_t up(Limb *r, const Limb *a, size_t n, size_t k) { // r = a * 2^k, of n + k / 64 + 1 limbs. r is not a
  if (!n) {
    return 0;
  }
  const size_t w = k / 64;
  const int s = (int)(k % 64);
  std::fill(r, r + w, 0);
  Limb over = 0;
  for (size_t i = 0; i < n; ++i) {
    r[w + i] = a[i] << s | over;
    over = s ? a[i] >> (64 - s) : 0;
  }
  r[w + n] = over;
  return cut(r, w + n + 1);
}

struct View {
  const Limb *m, *r;
  size_t n, k; // their limbs
  int64_t e;
  bool neg;
  Limb own;
  explicit View(const BallArg &a) {
    if (!a.words) {
      neg = a.whole < 0;
      own = neg ? 0 - (Limb)a.whole : (Limb)a.whole;
      n = own != 0;
      m = r = &own;
      k = 0;
      e = 0;
      return;
    }
    e = (int64_t)a.words[1];
    neg = a.words[2];
    n = a.words[3];
    k = a.words[4];
    m = a.words + RawHead;
    r = m + n;
  }
  View(const View &) = delete;
};

// roundTo, and pack: the number m, of n limbs, and the error r, of k, which are changed; each has room for one limb more
inline uint64_t *finish(Limb *m, size_t n, bool neg, Limb *r, size_t k, int64_t e, int64_t bits, uint64_t *room) {
  if (const int64_t by = std::max(raw::bits(m, n) - bits, raw::bits(r, k) - 32); by > 0) {
    const bool rest = below(m, n, (size_t)by), exact = !k && !rest, over = below(r, k, (size_t)by);
    n = down(m, m, n, (size_t)by);
    n = neg && rest ? increased(m, n) : n; // rounded down, also below 0
    k = down(r, r, k, (size_t)by);
    k = over ? increased(r, k) : k;
    k = exact ? 0 : increased(r, k);
    e = plus(e, by);
  }
  if (k && raw::bits(r, k) + e > 0) { // is 2 r >= m?
    const int64_t a = raw::bits(r, k) + 1, b = raw::bits(m, n);
    if (a > b) {
      tooFew();
    }
    if (a == b) {
      Limb twice[Room + 1];
      const size_t t = up(twice, r, k, 1);
      if (t > n || (t == n && cmpN(twice, m, n) >= 0)) {
        tooFew();
      }
    }
  }
  checkedExponent(e);
  const size_t need = n + k;
  if (!room || room[0] < need) {
    room = (uint64_t *)heapAlloc(H_DATA, (RawHead + need) * sizeof(uint64_t));
    room[0] = need;
  }
  room[1] = (uint64_t)e;
  room[2] = neg && n;
  room[3] = n;
  room[4] = k;
  std::copy(r, r + k, std::copy(m, m + n, room + RawHead));
  return room;
}

// Null if this is not for numbers of this size
inline uint64_t *multiply(const BallArg &a, const BallArg &b, int64_t bits, uint64_t *room) {
  const View x(a), y(b);
  if (x.n > Most || y.n > Most || x.k > 1 || y.k > 1) {
    return nullptr;
  }
  Limb m[Room], r[Room];
  size_t n = 0, k = 0;
  if (x.n && y.n) {
    const View &l = x.n < y.n ? y : x, &s = x.n < y.n ? x : y;
    if (s.n == 1) {
      m[l.n] = mulN(m, l.m, l.n, s.m[0]);
    } else {
      Limb t[6 * Most + 400]; // roomFor(Most)
      mulAny(m, l.m, l.n, s.m, s.n, t);
    }
    n = cut(m, x.n + y.n);
  }
  // |M| S + |N| R + R S
  if (y.k && x.n) {
    r[x.n] = mulN(r, x.m, x.n, y.r[0]);
    k = x.n + 1;
  }
  auto more = [&](const Limb *f, size_t fn, Limb g) { // r += f * g
    if (!fn) {
      return;
    }
    if (k < fn + 1) {
      std::fill(r + k, r + fn + 1, 0);
      k = fn + 1;
    }
    Limb c = addMul(r, f, fn, g);
    for (size_t i = fn; c; ++i) {
      if (i == k) {
        r[k++] = 0;
      }
      r[i] += c;
      c = r[i] < c;
    }
  };
  if (x.k) {
    more(y.m, y.n, x.r[0]);
    if (y.k) {
      more(y.r, 1, x.r[0]);
    }
  }
  return finish(m, n, x.neg != y.neg && n, r, cut(r, k), plus(x.e, y.e), bits, room);
}

inline uint64_t *add(const BallArg &a, const BallArg &b, bool minus, int64_t bits, uint64_t *room) {
  const View x(a), y(b);
  if (x.n > Most || y.n > Most || x.k > 1 || y.k > 1) {
    return nullptr;
  }
  const bool noX = !x.n && !x.k, noY = !y.n && !y.k, yneg = y.neg != minus && y.n;
  // As in addBalls: digits far below the last one of the result are cut off
  const int64_t lx = raw::bits(x.m, x.n), ly = raw::bits(y.m, y.n);
  const int64_t e = noX ? y.e : noY ? x.e : std::max(std::min(x.e, y.e), std::max(x.e + lx, y.e + ly) - bits - 2);
  Limb m[2][Room], r[2][Room];
  size_t n[2], k[2];
  for (int i = 0; i < 2; ++i) { // moveTo
    const View &v = i ? y : x;
    const int64_t by = v.e - e;
    if (i ? noY : noX) {
      n[i] = k[i] = 0;
    } else if (by >= 0) {
      if ((i ? ly : lx) + by > (int64_t)(64 * Most) || 64 + by > (int64_t)(64 * Most)) {
        return nullptr;
      }
      n[i] = up(m[i], v.m, v.n, (size_t)by);
      k[i] = up(r[i], v.r, v.k, (size_t)by);
    } else {
      const size_t far = (size_t)-by;
      n[i] = down(m[i], v.m, v.n, far);
      if ((i ? yneg : x.neg) && below(v.m, v.n, far)) {
        n[i] = increased(m[i], n[i]);
      }
      const bool over = below(v.r, v.k, far);
      k[i] = down(r[i], v.r, v.k, far);
      k[i] = over ? increased(r[i], k[i]) : k[i];
      k[i] = increased(r[i], k[i]);
    }
  }
  auto sum = [](Limb *p, size_t &pn, const Limb *q, size_t qn) { // p += q
    if (pn < qn) {
      std::fill(p + pn, p + qn, 0);
      pn = qn;
    }
    if (addN(p, p, q, qn)) {
      size_t i = qn;
      while (i < pn && !++p[i]) {
        ++i;
      }
      if (i == pn) {
        p[pn++] = 1;
      }
    }
  };
  sum(r[0], k[0], r[1], k[1]);
  if (x.neg == yneg || !n[0] || !n[1]) {
    const bool negative = n[0] ? x.neg : yneg;
    sum(m[0], n[0], m[1], n[1]);
    return finish(m[0], n[0], negative, r[0], k[0], e, bits, room);
  }
  const int big = n[0] != n[1] ? n[0] < n[1] : cmpN(m[0], m[1], n[0]) < 0;
  Limb *p = m[big], *q = m[1 - big];
  if (subN(p, p, q, n[1 - big])) {
    for (size_t i = n[1 - big]; !p[i]--; ++i) {
    }
  }
  const size_t left = cut(p, n[big]);
  return finish(p, left, (big ? yneg : x.neg) && left, r[0], k[0], e, bits, room);
}

} // namespace raw
