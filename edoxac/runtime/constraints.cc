// Constraints over int (lib/constraints.edoxa; reference, section 14.12).
//
// constrain (X + Y =< 10, X \= Y) says something of variables that have no value
// yet. Each has a domain, a list of intervals, and each constraint takes values
// out of the domains that it rules out (propagation). When one value is left, the
// variable is bound to it; when none is left, the goal fails.
//
// The domains and the constraints that still matter are a Store. It never
// changes: a new one takes its place, and stands on the trail with its position,
// so backtracking goes back to the one before. (Copying solvers do the same.)
// Variables of a store have arity 1, as those of delayed equations have: binding
// one sets Trail::wake, and the next unification calls propagateStore (term.cc).
//
// Propagation only takes away what cannot be: it need not find that there is no
// solution. But a constraint whose variables are all bound is decided, and
// conditions and collected solutions must not have others (openConstraints).
//
// Constraints compute exactly, in 128 bits: they do not wrap around as + does, and
// a number beyond 2^62 is an error.
#include "rt.h"

#include <algorithm>
#include <string>
#include <unordered_map>

using Wide = __int128;

namespace {

const int64_t Inf = (int64_t)1 << 62; // -Inf and Inf: no bound
const int MaxRuns = 200000;           // of constraints in one propagation; what is left waits

enum Op : int32_t { LE, EQ, NE, MUL, MIN, MAX, ABS, DOMAIN, DIFFERENT, CUMULATIVE };

struct Con {
  int32_t op, n;
  int64_t pos; // of the trail, when it was given
  int64_t c;
  edoxaTerm **x;
  int64_t *a; // LE, EQ, NE: sum of a[i] * x[i] op c. MUL...: x[0] = x[1] op x[2].
              // DOMAIN: each is one of a[0], ..., a[1].
              // CUMULATIVE: n durations, then n uses; c is the capacity
};

struct Span {
  int64_t lo, hi;
};
using Domain = std::vector<Span>; // in order, apart
struct Stored {
  int64_t n;
  Span s[1];
};

} // namespace

struct Store {
  Store *next;
  int64_t pos;
  int32_t nv, nc;
  edoxaTerm **v;
  Stored **d;
  Con **c;
};

namespace {

Wide total(const Domain &d) {
  Wide n = 0;
  for (auto &s : d) {
    n += (Wide)s.hi - s.lo + 1;
  }
  return n;
}

struct Solver {
  std::vector<Domain> dom;           // of a slot
  std::vector<int64_t> changed;      // when
  edoxaVec cell;                       // its variable, null for a number
  std::unordered_map<edoxaTerm *, int> slots;
  int64_t clock = 1;
  bool failed = false;

  int slotOf(edoxaTerm *t) {
    t = deref(t);
    if (t->tag == T_INT) {
      if (t->i > Inf || t->i < -Inf) {
        edoxa_fatal("a number in a constraint is too large");
      }
      dom.push_back({{t->i, t->i}});
      changed.push_back(0);
      cell.push_back(nullptr);
      return (int)dom.size() - 1;
    }
    if (t->tag != T_REF) {
      edoxa_fatal("a constraint on " + showTerm(t) + ", which is neither a number nor a variable");
    }
    auto [It, New] = slots.insert({t, (int)dom.size()});
    if (New) {
      dom.push_back({{-Inf, Inf}});
      changed.push_back(0);
      cell.push_back(t);
    }
    return It->second;
  }

  int64_t lo(int s) const { return dom[s].front().lo; }
  int64_t hi(int s) const { return dom[s].back().hi; }
  bool fixed(int s) const { return lo(s) == hi(s); }
  void touch(int s) {
    changed[s] = ++clock;
    failed |= dom[s].empty();
  }

  void meet(int s, const Span *b, size_t n) {
    Domain r;
    for (auto &a : dom[s]) {
      for (size_t i = 0; i < n; ++i) {
        int64_t l = std::max(a.lo, b[i].lo), h = std::min(a.hi, b[i].hi);
        if (l <= h) {
          r.push_back({l, h});
        }
      }
    }
    if (total(r) != total(dom[s])) {
      dom[s] = std::move(r);
      touch(s);
    }
  }
  void between(int s, Wide l, Wide h) {
    if (!failed && (l > lo(s) || h < hi(s))) {
      Span b{(int64_t)std::max<Wide>(l, -Inf), (int64_t)std::min<Wide>(h, Inf)};
      if (l > Inf || h < -Inf || b.lo > b.hi) {
        failed = true;
        return;
      }
      meet(s, &b, 1);
    }
  }
  void without(int s, int64_t l, int64_t h) {
    if (failed || l > h) {
      return;
    }
    Domain r;
    bool cut = false;
    for (auto &a : dom[s]) {
      if (a.hi < l || a.lo > h) {
        r.push_back(a);
        continue;
      }
      cut = true;
      if (a.lo < l) {
        r.push_back({a.lo, l - 1});
      }
      if (a.hi > h) {
        r.push_back({h + 1, a.hi});
      }
    }
    if (cut) {
      dom[s] = std::move(r);
      touch(s);
    }
  }

  // ---- the constraints ---------------------------------------------------------

  static Wide floorDiv(Wide a, Wide b) {
    Wide q = a / b;
    return a % b != 0 && (a < 0) != (b < 0) ? q - 1 : q;
  }
  static Wide ceilDiv(Wide a, Wide b) { return -floorDiv(-a, b); }

  using Sum = std::vector<std::pair<int, int64_t>>; // slot, factor

  // sum of sign * a * x =< c
  void atMost(const Sum &sum, int sign, Wide c) {
    Wide least = 0;
    int unbounded = 0, which = -1;
    auto low = [&](int s, int64_t a) -> std::pair<bool, Wide> { // the least value of a * x
      int64_t b = a > 0 ? lo(s) : hi(s);
      return {b > -Inf && b < Inf, (Wide)a * b};
    };
    for (auto &[s, f] : sum) {
      auto [known, m] = low(s, f * sign);
      if (known) {
        least += m;
      } else {
        ++unbounded;
        which = s;
      }
    }
    if (unbounded == 0 && least > c) {
      failed = true;
    }
    if (unbounded > 1) {
      return;
    }
    for (auto &[s, f] : sum) {
      if (failed || (unbounded && s != which)) {
        continue;
      }
      int64_t a = f * sign;
      Wide rest = c - (unbounded ? least : least - low(s, a).second);
      Wide before = low(s, a).second;
      if (a > 0) {
        between(s, -Inf, floorDiv(rest, a));
      } else {
        between(s, ceilDiv(rest, a), Inf);
      }
      if (!failed && !unbounded) {
        least += low(s, a).second - before; // a hole may have moved the other end
      }
    }
  }

  void differs(const Sum &sum, Wide c) {
    int open = -1;
    int64_t f = 0;
    for (auto &[s, a] : sum) {
      if (fixed(s)) {
        c -= (Wide)a * lo(s);
      } else if (open >= 0) {
        return;
      } else {
        open = s;
        f = a;
      }
    }
    if (open < 0) {
      failed |= c == 0;
    } else if (c % f == 0 && c / f >= -Inf && c / f <= Inf) {
      without(open, (int64_t)(c / f), (int64_t)(c / f));
    }
  }

  bool bounded(int s) const { return lo(s) > -Inf && hi(s) < Inf; }

  // z = x * y
  void product(int z, int x, int y) {
    if (bounded(x) && bounded(y)) {
      Wide p[4] = {(Wide)lo(x) * lo(y), (Wide)lo(x) * hi(y), (Wide)hi(x) * lo(y), (Wide)hi(x) * hi(y)};
      between(z, *std::min_element(p, p + 4), *std::max_element(p, p + 4));
    }
    for (int turn = 0; turn < 2 && !failed; ++turn, std::swap(x, y)) {
      // |x| =< |z| unless z can be 0; with y of one sign also by division
      if (!bounded(z)) {
        continue;
      }
      if (lo(y) > 0 || hi(y) < 0) {
        Wide lo_ = Inf, hi_ = -Inf;
        for (int64_t a : {lo(z), hi(z)}) {
          for (int64_t b : {lo(y), hi(y)}) {
            if (b == Inf || b == -Inf) { // the quotient comes near 0
              lo_ = std::min<Wide>(lo_, 0);
              hi_ = std::max<Wide>(hi_, 0);
            } else {
              lo_ = std::min(lo_, floorDiv(a, b));
              hi_ = std::max(hi_, ceilDiv(a, b));
            }
          }
        }
        between(x, lo_, hi_);
      } else if (lo(z) > 0 || hi(z) < 0) {
        Wide m = std::max<Wide>(hi(z), -(Wide)lo(z));
        between(x, -m, m);
        without(x, 0, 0);
      }
    }
  }

  void different(const std::vector<int> &xs) {
    for (size_t i = 0; i < xs.size(); ++i) {
      for (size_t j = i + 1; j < xs.size(); ++j) {
        failed |= xs[i] == xs[j];
      }
    }
    std::vector<bool> done(xs.size());
    for (bool again = true; again && !failed;) {
      again = false;
      for (size_t i = 0; i < xs.size() && !failed; ++i) {
        if (done[i] || !fixed(xs[i])) {
          continue;
        }
        done[i] = again = true;
        int64_t v = lo(xs[i]);
        for (size_t j = 0; j < xs.size(); ++j) {
          if (j != i) {
            without(xs[j], v, v);
          }
        }
      }
    }
    // k variables that fit only into k values keep the others out (Hall)
    std::vector<int> open;
    for (int s : xs) {
      if (!failed && !fixed(s) && bounded(s)) {
        open.push_back(s);
      }
    }
    std::vector<Span> tight;
    for (int first : open) {
      if (failed) {
        return;
      }
      int64_t a = lo(first);
      std::vector<int64_t> his;
      for (int s : open) {
        if (lo(s) >= a) {
          his.push_back(hi(s));
        }
      }
      std::sort(his.begin(), his.end());
      for (size_t k = 0; k < his.size(); ++k) {
        Wide room = (Wide)his[k] - a + 1;
        failed |= (Wide)k + 1 > room;
        if ((Wide)k + 1 == room) {
          tight.push_back({a, his[k]});
        }
      }
    }
    for (auto &t : tight) {
      for (int s : xs) {
        if (!failed && !(lo(s) >= t.lo && hi(s) <= t.hi)) {
          without(s, t.lo, t.hi);
        }
      }
    }
  }

  // At any time the tasks that run use at most cap (the time table of the parts
  // in which a task runs whatever its start)
  void cumulative(const std::vector<int> &xs, const int64_t *dur, const int64_t *use, int64_t cap) {
    struct Step {
      Wide from, to, use;
    };
    size_t n = xs.size();
    std::vector<std::pair<Wide, Wide>> events;
    auto sure = [&](size_t i, Wide &from, Wide &to) { // task i certainly runs in [from, to)
      from = hi(xs[i]);
      to = (Wide)lo(xs[i]) + dur[i];
      return bounded(xs[i]) && dur[i] > 0 && use[i] > 0 && from < to;
    };
    for (size_t i = 0; i < n; ++i) {
      failed |= dur[i] > 0 && use[i] > cap;
      Wide a, b;
      if (sure(i, a, b)) {
        events.push_back({a, use[i]});
        events.push_back({b, -(Wide)use[i]});
      }
    }
    std::sort(events.begin(), events.end());
    std::vector<Step> steps;
    Wide now = 0;
    for (size_t i = 0; i < events.size() && !failed;) {
      Wide t = events[i].first;
      for (; i < events.size() && events[i].first == t; ++i) {
        now += events[i].second;
      }
      failed |= now > cap;
      if (now > 0) {
        steps.push_back({t, events[i].first, now});
      }
    }
    for (size_t i = 0; i < n && !failed; ++i) {
      if (dur[i] <= 0 || use[i] <= 0 || fixed(xs[i])) {
        continue;
      }
      Wide a, b;
      bool own = sure(i, a, b);
      for (auto &s : steps) {
        // its own part is in the steps; a step lies all inside or all outside
        Wide others = s.use - (own && s.from >= a && s.to <= b ? use[i] : 0);
        if (others + use[i] > cap && !failed) { // it cannot run in [from, to)
          Wide l = std::max<Wide>(s.from - dur[i] + 1, -Inf), h = std::min<Wide>(s.to - 1, Inf);
          if (l <= h) {
            without(xs[i], (int64_t)l, (int64_t)h);
          }
        }
      }
    }
  }

  struct Task {
    Con *con;
    std::vector<int> xs;
    Sum sum;
    int64_t last;
  };

  Task task(Con *c, bool fresh) {
    Task t{c, {}, {}, fresh ? -1 : 0};
    for (int32_t i = 0; i < c->n; ++i) {
      int s = slotOf(c->x[i]);
      t.xs.push_back(s);
      if (c->op <= NE) { // variables may have become one
        auto It = std::find_if(t.sum.begin(), t.sum.end(), [&](auto &p) { return p.first == s; });
        if (It == t.sum.end()) {
          t.sum.push_back({s, c->a[i]});
        } else if (__builtin_add_overflow(It->second, c->a[i], &It->second)) {
          edoxa_fatal("a factor in a constraint is too large");
        } else if (It->second == 0) {
          t.sum.erase(It);
        }
      }
    }
    return t;
  }

  void run(Task &t) {
    const Con &c = *t.con;
    switch (c.op) {
    case EQ:
      atMost(t.sum, -1, -(Wide)c.c);
      if (failed) {
        return;
      }
      [[fallthrough]];
    case LE:
      return atMost(t.sum, 1, c.c);
    case NE:
      return differs(t.sum, c.c);
    case MUL:
      return product(t.xs[0], t.xs[1], t.xs[2]);
    case MIN:
    case MAX: {
      int z = t.xs[0], x = t.xs[1], y = t.xs[2];
      if (c.op == MAX) {
        between(z, std::max(lo(x), lo(y)), std::max(hi(x), hi(y)));
        if (!failed) {
          between(x, -Inf, hi(z));
          between(y, -Inf, hi(z));
        }
      } else {
        between(z, std::min(lo(x), lo(y)), std::min(hi(x), hi(y)));
        if (!failed) {
          between(x, lo(z), Inf);
          between(y, lo(z), Inf);
        }
      }
      for (int turn = 0; turn < 2 && !failed; ++turn, std::swap(x, y)) { // x cannot be it: y is
        if (c.op == MAX ? hi(x) < lo(z) : lo(x) > hi(z)) {
          Domain d = dom[z];
          meet(y, d.data(), d.size());
          if (!failed) {
            d = dom[y];
            meet(z, d.data(), d.size());
          }
        }
      }
      return;
    }
    case ABS: {
      int z = t.xs[0], x = t.xs[1];
      int64_t l = lo(x), h = hi(x);
      between(z, l > 0 ? l : h < 0 ? -h : 0, std::max(h, -l));
      if (!failed) {
        between(x, -hi(z), hi(z));
      }
      if (!failed && lo(z) > 0) {
        without(x, 1 - lo(z), lo(z) - 1);
      }
      return;
    }
    case DOMAIN:
      for (int s : t.xs) {
        between(s, c.a[0], c.a[1]);
      }
      return;
    case DIFFERENT:
      return different(t.xs);
    case CUMULATIVE:
      return cumulative(t.xs, c.a, c.a + c.n, c.c);
    }
  }
};

Con *newCon(Op op, const edoxaVec &x, const std::vector<int64_t> &a, int64_t c) {
  Con *r = (Con *)edoxa_alloc(sizeof(Con));
  r->x = nullptr;
  r->a = nullptr;
  r->op = op;
  r->n = (int32_t)x.size();
  r->c = c;
  r->pos = currentTrail().top;
  r->x = (edoxaTerm **)edoxa_alloc(sizeof(edoxaTerm *) * std::max<size_t>(1, x.size()));
  std::copy(x.begin(), x.end(), r->x);
  r->a = (int64_t *)heapAlloc(H_DATA, sizeof(int64_t) * std::max<size_t>(1, a.size()));
  std::copy(a.begin(), a.end(), r->a);
  return r;
}

using Cons = std::vector<Con *, HeapAllocator<Con *>>;

struct Cut { // a value that a variable does not have
  edoxaTerm *x;
  int64_t value;
};

// The store with these too, propagated. 0: there is no solution
int32_t solve(const Cons &more, const std::vector<Cut> &cuts) {
  Trail &T = currentTrail();
  Store *old = T.store;
  Solver S;
  std::vector<Solver::Task> tasks;
  for (int32_t i = 0; old && i < old->nv && !S.failed; ++i) {
    edoxaTerm *t = deref(old->v[i]);
    int s = S.slotOf(t);
    Stored *d = old->d[i];
    if (t == old->v[i]) { // as it was
      S.dom[s].size() == 1 && S.lo(s) == -Inf && S.hi(s) == Inf ? (void)(S.dom[s] = Domain(d->s, d->s + d->n))
                                                                : S.meet(s, d->s, (size_t)d->n);
    } else {
      S.meet(s, d->s, (size_t)d->n);
      if (!S.failed) {
        S.touch(s);
      }
    }
  }
  for (auto &c : cuts) {
    int s = S.failed ? 0 : S.slotOf(c.x);
    if (S.failed) {
      return 0;
    }
    S.without(s, c.value, c.value);
  }
  if (S.failed) {
    return 0;
  }
  bool any = !more.empty() || !cuts.empty();
  for (int32_t i = 0; old && i < old->nc; ++i) {
    tasks.push_back(S.task(old->c[i], false));
    // a variable that is bound now, or has become another one
    for (int32_t j = 0; j < old->c[i]->n; ++j) {
      if (deref(old->c[i]->x[j]) != old->c[i]->x[j]) {
        tasks.back().last = -1;
      }
    }
  }
  for (Con *c : more) {
    tasks.push_back(S.task(c, true));
  }
  int runs = 0;
  for (bool again = true; again && runs < MaxRuns;) {
    again = false;
    for (auto &t : tasks) {
      bool due = t.last < 0;
      for (size_t i = 0; i < t.xs.size() && !due; ++i) {
        due = S.changed[t.xs[i]] > t.last;
      }
      if (!due) {
        continue;
      }
      t.last = S.clock;
      S.run(t);
      if (S.failed) {
        return 0;
      }
      ++runs;
      again = true;
    }
  }
  any |= S.clock != 1;
  if (!any) {
    return 1;
  }
  // the new store: without variables that have a value, and constraints on them alone
  Store *N = (Store *)edoxa_alloc(sizeof(Store));
  *N = Store{};
  edoxaVec vars;
  std::vector<int> slots;
  for (size_t s = 0; s < S.dom.size(); ++s) {
    if (S.cell[s] && !S.fixed((int)s)) {
      vars.push_back(S.cell[s]);
      slots.push_back((int)s);
    }
  }
  Cons cons;
  for (auto &t : tasks) {
    if (std::any_of(t.xs.begin(), t.xs.end(), [&](int s) { return !S.fixed(s); })) {
      cons.push_back(t.con);
    }
  }
  N->nv = (int32_t)vars.size();
  N->nc = (int32_t)cons.size();
  N->v = (edoxaTerm **)edoxa_alloc(sizeof(edoxaTerm *) * std::max<size_t>(1, vars.size()));
  std::copy(vars.begin(), vars.end(), N->v);
  N->c = (Con **)edoxa_alloc(sizeof(Con *) * std::max<size_t>(1, cons.size()));
  std::copy(cons.begin(), cons.end(), N->c);
  Stored **ds = (Stored **)edoxa_alloc(sizeof(Stored *) * std::max<size_t>(1, vars.size()));
  std::fill(ds, ds + std::max<size_t>(1, vars.size()), nullptr);
  N->d = ds;
  for (size_t i = 0; i < slots.size(); ++i) {
    const Domain &d = S.dom[slots[i]];
    Stored *D = (Stored *)heapAlloc(H_DATA, sizeof(Stored) + sizeof(Span) * (d.size() - 1));
    D->n = (int64_t)d.size();
    std::copy(d.begin(), d.end(), D->s);
    N->d[i] = D;
    vars[i]->arity = 1; // binding it wakes the store
  }
  for (size_t s = 0; s < S.dom.size(); ++s) {
    if (S.cell[s] && S.fixed((int)s)) {
      bindRaw(S.cell[s], edoxa_int(S.lo((int)s)));
    }
  }
  N->next = old;
  N->pos = T.top++;
  T.store = N;
  __atomic_store_n(&edoxa_delayed, 1, __ATOMIC_RELAXED);
  // what was bound here has been seen; delayed equations may wait for it
  T.wake = T.delayed != nullptr;
  return 1;
}

int32_t solved(const Cons &more, const std::vector<Cut> &cuts) {
  return solve(more, cuts) && (!currentTrail().wake || resumeDelayed());
}

// ---- from terms ------------------------------------------------------------------

struct Linear {
  edoxaVec x;
  std::vector<int64_t> a;
  Wide c = 0;
};

int64_t narrow(Wide w) {
  if (w > Inf || w < -Inf) {
    edoxa_fatal("a number in a constraint is too large");
  }
  return (int64_t)w;
}

void add(Linear &l, const Linear &r, Wide k) {
  for (size_t i = 0; i < r.x.size(); ++i) {
    auto It = std::find(l.x.begin(), l.x.end(), r.x[i]);
    Wide f = k * r.a[i];
    if (It == l.x.end()) {
      l.x.push_back(r.x[i]);
      l.a.push_back(narrow(f));
    } else {
      int64_t &a = l.a[(size_t)(It - l.x.begin())];
      a = narrow(a + f);
    }
  }
  for (size_t i = l.x.size(); i--;) { // X - X says nothing of X
    if (l.a[i] == 0) {
      l.x.erase(l.x.begin() + (std::ptrdiff_t)i);
      l.a.erase(l.a.begin() + (std::ptrdiff_t)i);
    }
  }
  l.c = narrow(l.c + k * r.c);
}

// A variable (or a number) that is equal to l
edoxaTerm *oneVar(const Linear &l, Cons &out) {
  if (l.x.empty()) {
    return edoxa_int(narrow(l.c));
  }
  if (l.x.size() == 1 && l.a[0] == 1 && l.c == 0) {
    return l.x[0];
  }
  edoxaTerm *v = edoxa_var();
  Linear e = l;
  e.x.push_back(v);
  e.a.push_back(-1);
  out.push_back(newCon(EQ, e.x, e.a, narrow(-e.c)));
  return v;
}

Linear expression(edoxaTerm *t, Cons &out) {
  t = deref(t);
  std::string f = t->tag == T_STRUCT ? t->name() : "";
  Linear r;
  if (f == "num__") {
    edoxaTerm *x = deref(t->args()[0]);
    if (x->tag == T_INT) {
      r.c = narrow(x->i);
    } else if (x->tag == T_REF) {
      r.x.push_back(x);
      r.a.push_back(1);
    } else {
      edoxa_fatal("a constraint on " + showTerm(x) + ", which is neither a number nor a variable");
    }
    return r;
  }
  Linear a = expression(t->args()[0], out);
  if (f == "neg__") {
    add(r, a, -1);
    return r;
  }
  if (f == "abs__") {
    edoxaTerm *z = edoxa_var();
    out.push_back(newCon(ABS, {z, oneVar(a, out)}, {}, 0));
    r.x.push_back(z);
    r.a.push_back(1);
    return r;
  }
  Linear b = expression(t->args()[1], out);
  if (f == "add__" || f == "sub__") {
    add(a, b, f == "add__" ? 1 : -1);
    return a;
  }
  if (f == "mul__" && (a.x.empty() || b.x.empty())) {
    add(r, a.x.empty() ? b : a, a.x.empty() ? a.c : b.c);
    return r;
  }
  edoxaTerm *z = edoxa_var();
  edoxaTerm *x = oneVar(a, out), *y = oneVar(b, out);
  out.push_back(newCon(f == "mul__" ? MUL : f == "min__" ? MIN : MAX, {z, x, y}, {}, 0));
  r.x.push_back(z);
  r.a.push_back(1);
  return r;
}

edoxaVec listOf(edoxaTerm *l) {
  edoxaVec v;
  if (!listToVector(l, v)) {
    edoxa_fatal("a constraint needs a list whose length is known, not " + showTerm(l));
  }
  for (auto &t : v) {
    t = deref(t);
  }
  return v;
}

std::vector<int64_t> numbersOf(edoxaTerm *l, const char *what) {
  std::vector<int64_t> r;
  for (edoxaTerm *t : listOf(l)) {
    if (t->tag != T_INT || t->i < 0) {
      edoxa_fatal(std::string("cumulative: the ") + what + " must be known numbers, not negative; found " + showTerm(t));
    }
    r.push_back(t->i);
  }
  return r;
}

std::string text(const Con &c) {
  auto X = [&](int32_t i) { return showTerm(c.x[i]); };
  std::string s;
  int64_t turn = 1;
  switch (c.op) {
  case LE:
  case EQ:
  case NE:
    turn = c.n && c.a[0] < 0 ? -1 : 1; // X >= 4, not -X =< -4
    for (int32_t i = 0; i < c.n; ++i) {
      int64_t a = turn * c.a[i];
      s += i ? (a < 0 ? " - " : " + ") : "";
      a = a < 0 ? -a : a;
      s += (a == 1 ? "" : std::to_string(a) + " * ") + X(i);
    }
    return s + (c.op == EQ ? " = " : c.op == NE ? " \\= " : turn < 0 ? " >= " : " =< ") + std::to_string(turn * c.c);
  case MUL:
    return X(0) + " = " + X(1) + " * " + X(2);
  case MIN:
  case MAX:
    return X(0) + " = " + (c.op == MIN ? "min " : "max ") + X(1) + " " + X(2);
  case ABS:
    return X(0) + " = abs " + X(1);
  case DOMAIN:
    for (int32_t i = 0; i < c.n; ++i) {
      s += (i ? ", " : "") + X(i);
    }
    return "domain [" + s + "] " + std::to_string(c.a[0]) + " " + std::to_string(c.a[1]);
  default:
    s = c.op == DIFFERENT ? "all_different [" : "cumulative [";
    for (int32_t i = 0; i < c.n; ++i) {
      s += (i ? ", " : "") + X(i);
    }
    return s + "]" + (c.op == CUMULATIVE ? " ..." : "");
  }
}

} // namespace

void dropStores(Trail &T, int64_t mark) {
  while (T.store && T.store->pos >= mark) {
    T.store = T.store->next;
  }
}

int32_t propagateStore() { return solve({}, {}); }

// The constraints given since mark that are not decided, as a text: some, if there
// are many
std::string openConstraints(int64_t mark) {
  std::string s;
  Store *S = currentTrail().store;
  int n = 0;
  for (int32_t i = 0; S && i < S->nc; ++i) {
    const Con &c = *S->c[i];
    if (c.pos >= mark && std::any_of(c.x, c.x + c.n, [](edoxaTerm *x) { return deref(x)->tag == T_REF; })) {
      if (++n > 5) {
        return s + "\n  ...";
      }
      s += "\n  " + text(c);
    }
  }
  return s;
}

// A parallel conjunct has ended: its constraints pass to the process that waits
int32_t joinStore(const Trail &child) {
  Store *C = child.store;
  if (!C) {
    return 1;
  }
  Cons more;
  for (int32_t i = 0; i < C->nc; ++i) {
    more.push_back(C->c[i]);
    C->c[i]->pos = currentTrail().top;
  }
  return solve(more, {});
}

// ---------------------------------------------------------------------------------
// For lib/constraints.edoxa

extern "C" {

// post__ Cs: Cs is a list of le__ A B, lt__ A B, eq__ A B, ne__ A B
int32_t edoxa_fd_post(edoxaTerm **a) {
  Cons cons;
  for (edoxaTerm *t : listOf(a[0])) {
    std::string f = t->name();
    Linear l = expression(t->args()[0], cons);
    add(l, expression(t->args()[1], cons), -1);
    if (f == "lt__") {
      l.c += 1;
    }
    cons.push_back(newCon(f == "eq__" ? EQ : f == "ne__" ? NE : LE, l.x, l.a, narrow(-l.c)));
  }
  return solved(cons, {});
}

// domain Xs Lo Hi
int32_t edoxa_fd_domain(edoxaTerm **a) {
  int64_t lo = edoxa_int_value(a[1]), hi = edoxa_int_value(a[2]);
  if (lo > hi) {
    return listOf(a[0]).empty();
  }
  edoxaVec x = listOf(a[0]);
  return x.empty() || solved({newCon(DOMAIN, x, {narrow(lo), narrow(hi)}, 0)}, {});
}

int32_t edoxa_fd_different(edoxaTerm **a) {
  edoxaVec x = listOf(a[0]);
  return x.empty() || solved({newCon(DIFFERENT, x, {}, 0)}, {});
}

int32_t edoxa_fd_cumulative(edoxaTerm **a) {
  edoxaVec x = listOf(a[0]);
  std::vector<int64_t> dur = numbersOf(a[1], "durations"), use = numbersOf(a[2], "uses");
  if (dur.size() != x.size() || use.size() != x.size()) {
    edoxa_fatal("cumulative: the lists of starts, durations and uses must have the same length");
  }
  dur.insert(dur.end(), use.begin(), use.end());
  return x.empty() || solved({newCon(CUMULATIVE, x, dur, edoxa_int_value(a[3]))}, {});
}

// next__ Xs I V: the variable at I of Xs has the fewest values left, V the least
// of them. Fails if all have a value
int32_t edoxa_fd_next(edoxaTerm **a) {
  edoxaVec xs = listOf(a[0]);
  Store *S = currentTrail().store;
  std::unordered_map<edoxaTerm *, Stored *> doms;
  for (int32_t i = 0; S && i < S->nv; ++i) {
    doms[deref(S->v[i])] = S->d[i];
  }
  int64_t best = -1, value = 0;
  Wide least = 0;
  for (size_t i = 0; i < xs.size(); ++i) {
    if (xs[i]->tag != T_REF) {
      continue;
    }
    auto It = doms.find(xs[i]);
    Stored *d = It == doms.end() ? nullptr : It->second;
    if (!d || d->s[0].lo == -Inf || d->s[d->n - 1].hi == Inf) {
      edoxa_fatal("label: " + showTerm(xs[i]) + " has no " + (!d || d->s[0].lo == -Inf ? "least" : "greatest") +
                  " value: give it one with constrain or domain");
    }
    Wide n = total(Domain(d->s, d->s + d->n));
    if (best < 0 || n < least) {
      best = (int64_t)i;
      least = n;
      value = d->s[0].lo;
    }
  }
  return best >= 0 && edoxa_unify(a[1], edoxa_int(best)) && edoxa_unify(a[2], edoxa_int(value));
}

// set__ Xs I V, unset__ Xs I V: that variable has this value, or another one
int32_t edoxa_fd_set(edoxaTerm **a) {
  return edoxa_unify(listOf(a[0])[(size_t)edoxa_int_value(a[1])], edoxa_int(edoxa_int_value(a[2])));
}
int32_t edoxa_fd_unset(edoxaTerm **a) {
  int64_t v = edoxa_int_value(a[2]);
  return solved({}, {{listOf(a[0])[(size_t)edoxa_int_value(a[1])], v}});
}

// bound__ Xs: all have a value
int32_t edoxa_fd_bound(edoxaTerm **a) { return isGround(a[0]); }

// bounds__ [X] Lo Hi: fails if there is none
int32_t edoxa_fd_bounds(edoxaTerm **a) {
  edoxaTerm *x = listOf(a[0])[0];
  if (x->tag == T_INT) {
    return edoxa_unify(a[1], x) && edoxa_unify(a[2], x);
  }
  Store *S = currentTrail().store;
  for (int32_t i = 0; S && i < S->nv; ++i) {
    if (deref(S->v[i]) == x) {
      int64_t lo = S->d[i]->s[0].lo, hi = S->d[i]->s[S->d[i]->n - 1].hi;
      return lo > -Inf && hi < Inf && edoxa_unify(a[1], edoxa_int(lo)) && edoxa_unify(a[2], edoxa_int(hi));
    }
  }
  return 0;
}
}
