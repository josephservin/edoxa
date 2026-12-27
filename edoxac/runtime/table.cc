// Tabling: table p.  (reference, section 13.9)
//
// The compiler (src/check/table.cc) moves the clauses of a tabled p to p$table
// and gives p one clause, which asks for the answers of a call here. A process
// has a table for each call, up to the names of its variables, and a call is
// evaluated once, to the end, before it gives its first answer (as findall does).
//
// A call that is still being evaluated and comes up again gets the answers found
// so far. The outermost call on which others depend in this way, their leader,
// is then evaluated again, until a whole pass finds nothing new: "linear
// tabling" (Zhou, Sato and Shen 2008), which needs no copies of stacks.
//
//   depth  the place of a call among those being evaluated
//   dep    the lowest depth whose unfinished answers it has used, Never if none
//
// A call with dep < depth is not finished when its pass ends: its leader is
// further out. It stays Partial, its answers can be used again in this pass of
// the leader, and the next pass evaluates it anew, keeping its answers. In the
// last pass of a leader no table has changed, so every call has seen the final
// answers of the others: they are Complete.
//
// That holds while more answers of one call can only give more of another. A
// condition (not, ->, once, findall) must therefore see complete tables only:
// the compiler puts edoxa_table_begin and edoxa_table_check around those that
// take part in the recursion.
//
// Everything is in the heap. A table is an object with pointers, which the
// collector looks at again in every collection, so storing needs no card.
#include "rt.h"

#include <algorithm>
#include <cstring>

namespace {

enum State : int64_t { New, Active, Partial, Complete };
const int64_t Never = INT64_MAX;
const uint64_t NotAPointer = (uint64_t)1 << 63; // set in every hash

struct Answer {
  edoxaTerm *term, *id; // id: the term with constants for its variables
  uint64_t hash;
};
struct Table {
  Table *next; // in its bucket
  uint64_t hash;
  edoxaTerm *name, *id;
  int64_t state, depth, dep;
  Answer *answers;
  int64_t n, cap;
  int64_t *places; // of the answers, from 1, by their hash; 0: free
  int64_t slots;
  bool open;       // an answer has variables
  edoxaTerm *list; // of the first `listed` answers, if none has variables
  int64_t listed;
};
struct Tables {
  Table **buckets;
  int64_t slots, n;
  Table **active; // being evaluated, the outermost first: depth 1, 2, ...
  int64_t depth, activeCap;
  Table **waiting; // Partial or Active, in the order of their calls
  int64_t waits, waitCap;
  int64_t changes; // answers added so far
};

template <class T> T *zeroed(size_t n) {
  T *p = (T *)edoxa_alloc(n * sizeof(T));
  memset((void *)p, 0, n * sizeof(T));
  return p;
}

template <class T> void grow(T *&a, int64_t n, int64_t &cap) {
  if (n < cap) {
    return;
  }
  int64_t c = cap ? cap * 2 : 4;
  T *b = zeroed<T>((size_t)c);
  if (n) {
    memcpy((void *)b, (void *)a, (size_t)n * sizeof(T));
  }
  a = b;
  cap = c;
}

uint64_t mix(uint64_t h, uint64_t x) {
  h ^= x + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
  h ^= h >> 32;
  return h * 0xd6e8feb86659fd93ull;
}

// Terms that compareTerms finds equal have the same hash
uint64_t hashTerm(edoxaTerm *t, uint64_t h) {
  for (;;) {
    t = deref(t);
    switch (t->tag) {
    case T_INT:
      return mix(h, (uint64_t)t->i);
    case T_FLOAT: {
      double d = t->f == 0 ? 0 : t->f; // -0.0
      uint64_t x;
      memcpy(&x, &d, sizeof x);
      return mix(h, x);
    }
    case T_STR:
      return mix(h, std::hash<std::string_view>()(strView(t)));
    case T_STRUCT:
      if (isConst(t)) {
        return mix(h, (uint64_t)t->i);
      }
      h = mix(h, (uint64_t)t->cid);
      if (t->arity == 0) {
        return h;
      }
      for (int32_t i = 0; i + 1 < t->arity; ++i) {
        h = hashTerm(t->args()[i], h);
      }
      t = t->args()[t->arity - 1];
      continue;
    default: // abstractions, channels, handles: equal ones may look different
      return mix(h, 7);
    }
  }
}

// t with a numbered constant for each variable, in the order in which they
// appear: two terms get the same one if they differ only in names of variables
edoxaTerm *identity(edoxaTerm *t, bool &open) {
  VarMap vars;
  edoxaTerm *c = copyTermWith(t, vars);
  open = !vars.empty();
  for (size_t i = 0; i < vars.size(); i += 2) {
    // the copy is ours: its variables need no trail
    vars[i + 1]->ref = atomOf(ctorId(("_" + std::to_string(i / 2)).c_str(), -1 - (int32_t)(i / 2)));
  }
  return c;
}

Tables *mine() {
  void *&t = processTables();
  if (!t) {
    Tables *n = zeroed<Tables>(1);
    n->slots = 64;
    n->buckets = zeroed<Table *>(64);
    t = n;
  }
  return (Tables *)t;
}

Table *find(Tables *S, edoxaTerm *name, edoxaTerm *call) {
  bool open = false;
  edoxaTerm *id = isGround(call) ? call : identity(call, open);
  uint64_t h = hashTerm(id, hashTerm(name, 1)) | NotAPointer;
  for (Table *t = S->buckets[h % (uint64_t)S->slots]; t; t = t->next) {
    if (t->hash == h && compareTerms(t->name, name) == 0 && compareTerms(t->id, id) == 0) {
      return t;
    }
  }
  if (S->n >= S->slots) {
    int64_t slots = S->slots * 2;
    Table **b = zeroed<Table *>((size_t)slots);
    for (int64_t i = 0; i < S->slots; ++i) {
      for (Table *t = S->buckets[i], *next; t; t = next) {
        next = t->next;
        Table *&to = b[t->hash % (uint64_t)slots];
        t->next = to;
        to = t;
      }
    }
    S->buckets = b;
    S->slots = slots;
  }
  Table *t = zeroed<Table>(1);
  t->hash = h;
  t->name = name;
  t->id = id == call ? copyTerm(call) : id; // backtracking may undo what the call has bound
  t->dep = Never;
  Table *&to = S->buckets[h % (uint64_t)S->slots];
  t->next = to;
  to = t;
  ++S->n;
  return t;
}

// a: a copy, which nobody else binds
void addAnswer(Tables *S, Table *t, edoxaTerm *a) {
  bool open = false;
  edoxaTerm *id = isGround(a) ? a : identity(a, open);
  uint64_t h = hashTerm(id, 1) | NotAPointer;
  if (t->n * 2 >= t->slots) {
    int64_t slots = t->slots ? t->slots * 2 : 8;
    int64_t *p = zeroed<int64_t>((size_t)slots);
    for (int64_t i = 0; i < t->n; ++i) {
      uint64_t at = t->answers[i].hash % (uint64_t)slots;
      while (p[at]) {
        at = (at + 1) % (uint64_t)slots;
      }
      p[at] = i + 1;
    }
    t->places = p;
    t->slots = slots;
  }
  uint64_t at = h % (uint64_t)t->slots;
  for (; t->places[at]; at = (at + 1) % (uint64_t)t->slots) {
    Answer &b = t->answers[t->places[at] - 1];
    if (b.hash == h && compareTerms(b.id, id) == 0) {
      return;
    }
  }
  grow(t->answers, t->n, t->cap);
  t->answers[t->n] = {a, id, h};
  t->places[at] = ++t->n;
  t->open |= open;
  ++S->changes;
}

edoxaTerm *answersOf(Table *t) {
  if (t->list && t->listed == t->n && !t->open) {
    return t->list;
  }
  edoxaVec v;
  for (int64_t i = 0; i < t->n; ++i) {
    v.push_back(t->open ? copyTerm(t->answers[i].term) : t->answers[i].term);
  }
  t->list = edoxa_list(v);
  t->listed = t->n;
  return t->list;
}

void uses(Tables *S, int64_t depth) {
  if (S->depth) {
    Table *top = S->active[S->depth - 1];
    top->dep = std::min(top->dep, depth);
  }
}

void evaluate(Tables *S, Table *t, edoxaTerm *goal) {
  if (!isGround(goal)) {
    // new variables: constraints and delayed equations of the caller must not
    // narrow answers that are kept for others
    goal = copyTerm(goal);
  }
  grow(S->active, S->depth, S->activeCap);
  S->active[S->depth++] = t;
  t->depth = S->depth;
  t->state = Active;
  const int64_t base = S->waits;
  grow(S->waiting, S->waits, S->waitCap);
  S->waiting[S->waits++] = t;
  for (;;) {
    int64_t before = S->changes;
    t->dep = Never;
    edoxaVec found = allSolutions(goal);
    for (edoxaTerm *a : found) {
      addAnswer(S, t, a);
    }
    if (t->dep != t->depth || S->changes == before) {
      break; // it did not use itself, or belongs to a call further out, or nothing is new
    }
    for (int64_t i = base + 1; i < S->waits; ++i) {
      S->waiting[i]->state = New; // to be evaluated again in the next pass
      S->waiting[i] = nullptr;
    }
    S->waits = base + 1;
  }
  S->active[--S->depth] = nullptr;
  if (t->dep >= t->depth) {
    for (int64_t i = base; i < S->waits; ++i) {
      S->waiting[i]->state = Complete;
      S->waiting[i] = nullptr;
    }
    S->waits = base;
    return;
  }
  t->state = Partial;
  for (int64_t i = base; i < S->waits; ++i) {
    S->waiting[i]->dep = std::min(S->waiting[i]->dep, t->dep);
  }
}

} // namespace

// table__answers Name Call Goal L: L is the list of the answers of Call, a list of
// arguments; Goal K is true if K is a solution of it
extern "C" int32_t edoxa_table_answers(edoxaTerm **a) {
  Tables *S = mine();
  Table *t = find(S, deref(a[0]), a[1]);
  if (t->state == New) {
    evaluate(S, t, a[2]);
  }
  if (t->state == Active) {
    uses(S, t->depth);
  } else if (t->state == Partial) {
    uses(S, t->dep);
  }
  return edoxa_unify(a[3], answersOf(t));
}

// Around a condition: begin S, ... check S
extern "C" int32_t edoxa_table_begin(edoxaTerm **a) {
  Tables *S = mine();
  int64_t dep = Never;
  if (S->depth) {
    std::swap(dep, S->active[S->depth - 1]->dep);
  }
  return edoxa_unify(a[0], edoxa_int(dep));
}

extern "C" int32_t edoxa_table_check(edoxaTerm **a) {
  Tables *S = mine();
  if (S->depth) {
    Table *t = S->active[S->depth - 1];
    if (t->dep != Never) {
      std::string on(strView(S->active[t->dep - 1]->name));
      edoxa_fatal("a condition (not, ->, once, findall) in the evaluation of the tabled " + std::string(strView(t->name)) +
                  " depends on " + (on == strView(t->name) ? "that call itself" : on) +
                  ", whose answers are not complete yet: the recursion goes through the condition");
    }
    t->dep = deref(a[0])->i;
  }
  return 1;
}

// forget_tables: free the memory of the complete tables
extern "C" int32_t edoxa_table_forget(edoxaTerm **) {
  if (((Tables *)processTables()) && mine()->depth) {
    edoxa_fatal("forget_tables: a tabled predicate is being evaluated");
  }
  processTables() = nullptr;
  return 1;
}
