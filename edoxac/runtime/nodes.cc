// Nodes: real numbers that can be kept (PLAN.md, "creal"). A node is a handle: a formula, a ground term whose operands are
// nodes, and a slot for what a run has computed. Copying and the check for unbound variables stop at a handle. So a node
// that is used twice stays one node when a process or a channel gets it; as a structure it would be copied twice, and a graph
// of n steps 2^n times.
//
// The slot holds a ball and the number of bits it was computed with. It never holds a wrong one, so it does not matter which
// process stores or in which order, and backtracking undoes nothing. A trial run (a negative number of bits, see
// lib/precise_reals.edoxa) proves nothing: its balls have a slot of their own, which only a trial with the same number reads.
//
// A goal with rtest (number G) may give several numbers, and a run with more bits may decide a test otherwise. So a node also
// remembers which answers each test has offered, by its place in the run, and every later run offers the same ones. The first run
// to decide a test settles it for all processes. As a run depends on nothing but these answers, all of them compute one number.
// proofs/EdoxaProofs/Graph.lean proves it for a model of known, keep and empty, compared with this code: change both together.
//
// The arithmetic nodes, H * X + M among them, are computed here (node_advance), all others in Edoxa. So a formula with one of the names in simpleOperation
// has to mean what it says, whichever module it is from.
#include "rt.h"

#include <algorithm>
#include <atomic>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>

#define EDOXA_FN extern "C" int32_t

namespace {

constexpr int64_t Exact = INT64_MAX; // the number of bits of a ball that is a point: it serves every run, and is never dropped

struct Known { // never changed
  int64_t bits;
  edoxaTerm *ball;
};

// In an H_PTRS object, which every collection traces: so an old node may point to a young ball
struct Node {
  edoxaTerm *formula;
  std::atomic<Known *> proven, trial;
  std::atomic<uint64_t> asked; // somebody wanted this number: its ball is kept
  std::atomic<struct Choices *> choices; // the first of them; never dropped
  int64_t careful;                       // 1: there is a construct of LRT in it, see asksItself; 2: and one is an rcons
  std::atomic<bool> inside;              // of an rtail: nothing is cut off, see tailWaits
  char simple;                           // the operation, if the runtime can compute it, see simpleOperation; else 0
  std::atomic<bool> settled;             // the goal of each rcons in it has run, and gave a number without one: all bits will come

  std::atomic<Known *> &slot(int64_t bits) { return bits > 0 ? proven : trial; }
  Known *known(int64_t bits) {
    Known *K = proven.load(std::memory_order_acquire);
    if (K && (bits > 0 ? K->bits >= bits : K->bits == Exact)) {
      return K;
    }
    K = trial.load(std::memory_order_acquire);
    return K && K->bits == bits ? K : nullptr; // only in a trial, for the bits of a proven ball are positive
  }
  void empty(bool all) {
    trial.store(nullptr, std::memory_order_release);
    Known *K = proven.load(std::memory_order_acquire);
    if (all && K && K->bits != Exact) {
      proven.store(nullptr, std::memory_order_release);
    }
  }
};
static_assert(sizeof(std::atomic<Known *>) == sizeof(void *) && std::atomic<Known *>::is_always_lock_free);

// What the tests of a number have offered, 0 for one that is not decided yet: side by side, and then a pointer to the next ones
struct Choices {
  static constexpr size_t Many = 56;
  std::atomic<Choices *> next;
  std::atomic<uint8_t> offered[Many];
};
// One run of the goal of a number. Backtracking does not take a test back, so its place is the same in every run
struct Run {
  Node *node;
  std::atomic<Choices *> *part; // where the part with the next test is, or will be
  uint64_t place;               // of the next test, in this part
  int64_t process;              // whose run it is
};

Run *runArg(edoxaTerm *t) {
  t = deref(t);
  if (t->tag != T_HANDLE || t->ctor() != HD_CHOICES) {
    edoxa_fatal("expected the run of a number, found " + showTerm(t));
  }
  return (Run *)const_cast<char *>(t->cname);
}

Node *nodeArg(edoxaTerm *t) {
  t = deref(t);
  if (t->tag != T_HANDLE || t->ctor() != HD_NODE) {
    edoxa_fatal(t->tag == T_REF ? "instantiation error: a node is needed, but the argument is an unbound variable"
                                : "expected a node, found " + showTerm(t));
  }
  return (Node *)const_cast<char *>(t->cname);
}

int64_t bitsArg(edoxaTerm *t) {
  int64_t bits = edoxa_int_value(deref(t));
  if (!bits) {
    edoxa_fatal("node: the number of bits is 0");
  }
  return bits;
}

// The operations of ballOperation, by the names that lib/creals.edoxa has for them; and h * x + m, 'm', and the same cut off, 't'
char simpleOperation(edoxaTerm *formula) {
  static constexpr struct { const char *name; int32_t arity; char op; } Simple[] = {
      {"plus", 2, '+'}, {"minus", 2, '-'}, {"times", 2, '*'}, {"over", 2, '/'}, {"negated", 1, '~'}, {"absolute", 1, '|'}, {"fraction", 1, 'q'}, {"whole", 1, 'i'},
      {"mapped", 4, 'm'}, {"tailed", 5, 't'}};
  edoxaTerm *t = deref(formula);
  if (t->tag == T_STRUCT) {
    for (auto &S : Simple) {
      if (t->arity == S.arity && !strcmp(t->name(), S.name)) {
        return S.op;
      }
    }
  }
  return 0;
}

// A set of nodes, at most half full. std::unordered_set takes an allocation for each one
class NodeSet {
  std::vector<Node *> table = std::vector<Node *>(64);
  size_t count = 0;

  Node *&place(Node *N) {
    size_t mask = table.size() - 1, i = ((uintptr_t)N * 0x9E3779B97F4A7C15u >> 20) & mask;
    while (table[i] && table[i] != N) {
      i = (i + 1) & mask;
    }
    return table[i];
  }

public:
  bool contains(Node *N) { return place(N); }
  bool insert(Node *N) { // false if it was in there
    if (contains(N)) {
      return false;
    }
    if (++count * 2 > table.size()) {
      std::vector<Node *> old(table.size() * 2);
      old.swap(table);
      for (Node *M : old) {
        if (M) {
          place(M) = M;
        }
      }
    }
    place(N) = N;
    return true;
  }
};

// The operands of a node: the arguments of its formula that are nodes. The store of an rcons is one too, but no number: its formula
// is an int, and its slot holds link H M N once the goal has been run. Its operand is N. The store itself is never emptied, for
// the goal must not run twice: with other choices it could give another number
template <class F> void operands(Node *N, F each) {
  edoxaTerm *t = deref(N->formula);
  for (int32_t i = 0; t->tag == T_STRUCT && i < t->arity; ++i) {
    edoxaTerm *x = deref(t->args()[i]);
    if (x->tag != T_HANDLE || x->ctor() != HD_NODE) {
      continue;
    }
    if (deref(nodeArg(x)->formula)->tag == T_STRUCT) {
      each(x);
    } else if (Known *K = nodeArg(x)->proven.load(std::memory_order_acquire)) {
      each(deref(deref(K->ball)->args()[2]));
    }
  }
}
// The constructs of LRT ask for their operands themselves, with fewer bits or more than they are asked for: a program that calls
// itself in the goal of an rcons may not come to an end if it is asked for one bit too many
bool asksItself(Node *N) {
  edoxaTerm *t = deref(N->formula);
  return t->tag == T_STRUCT && (!strcmp(t->name(), "mapped") || !strcmp(t->name(), "tailed") || !strcmp(t->name(), "consed"));
}

bool isFormula(Node *N, const char *name) {
  edoxaTerm *t = deref(N->formula);
  return t->tag == T_STRUCT && !strcmp(t->name(), name);
}
bool isSettled(Node *N) { return N->careful < 2 || N->settled.load(std::memory_order_relaxed); }
// Finds out which nodes are settled, from the operands up
void settle(Node *Root) {
  std::vector<std::pair<Node *, bool>> stack{{Root, false}};
  NodeSet seen;
  while (!stack.empty()) {
    auto [N, open] = stack.back();
    stack.pop_back();
    if (open) {
      size_t numbers = 0;
      bool all = true;
      operands(N, [&](edoxaTerm *x) {
        ++numbers;
        all &= isSettled(nodeArg(x));
      });
      N->settled.store(all && numbers > 0, std::memory_order_relaxed); // an rcons has none before its goal has run
    } else if (!isSettled(N) && seen.insert(N)) {
      stack.push_back({N, true});
      operands(N, [&](edoxaTerm *x) { stack.push_back({nodeArg(x), false}); });
    }
  }
}
// An rtail of a number that may give some bits and then no more, for there is an rcons in it. If all of it is cut off, the first bits
// do, so it asks for one after the other, until it is known that nothing is cut off
bool tailWaits(Node *N) { return !isSettled(N) && !N->inside.load(std::memory_order_relaxed) && isFormula(N, "tailed"); }

} // namespace

EDOXA_FN edoxa_node_new(edoxaTerm **a) {
  if (!isGround(a[0])) {
    edoxa_fatal("a number cannot contain an unbound variable: " + showTerm(a[0]));
  }
  static std::atomic<int64_t> Counter{0};
  Node *N = (Node *)edoxa_alloc(sizeof(Node)); // all zero
  N->formula = copyTerm(a[0]);                 // backtracking may undo what the term has bound
  N->careful = isFormula(N, "consed") ? 2 : asksItself(N) ? 1 : 0;
  operands(N, [&](edoxaTerm *x) { N->careful = std::max(N->careful, nodeArg(x)->careful); });
  N->simple = simpleOperation(N->formula);
  return edoxa_unify(a[1], newHandle(HD_NODE, ++Counter, N));
}
EDOXA_FN edoxa_node_formula(edoxaTerm **a) { return edoxa_unify(a[1], nodeArg(a[0])->formula); }

EDOXA_FN edoxa_node_careful(edoxaTerm **a) { return nodeArg(a[0])->careful != 0; }
EDOXA_FN edoxa_node_tail_waits(edoxaTerm **a) { return tailWaits(nodeArg(a[0])); }
EDOXA_FN edoxa_node_inside(edoxaTerm **a) {
  nodeArg(a[0])->inside.store(true, std::memory_order_relaxed);
  return true;
}

// node_run N R: a new run R of the goal of N
EDOXA_FN edoxa_node_run(edoxaTerm **a) {
  Run *R = (Run *)edoxa_alloc(sizeof(Run));
  R->node = nodeArg(a[0]);
  R->part = &R->node->choices;
  R->place = 0;
  R->process = currentProcess();
  return edoxa_unify(a[1], newHandle(HD_CHOICES, 0, R));
}
// node_test R A: the next test of the run has offered the answers A before, 1 left, 2 right, 3 both; or 0, if no run has decided it.
// -1 in another process: it knows R from the one that has started it, but its tests come in no fixed order, and in those that limit
// and approximate start, there are more or fewer of them in each run
EDOXA_FN edoxa_node_test(edoxaTerm **a) {
  Run *R = runArg(a[0]);
  if (R->process != currentProcess()) {
    return edoxa_unify(a[1], edoxa_int(-1));
  }
  Choices *C = R->part->load(std::memory_order_acquire);
  if (R->place == Choices::Many) { // full, so it exists
    R->part = &C->next;
    R->place = 0;
    C = C->next.load(std::memory_order_acquire);
  }
  return edoxa_unify(a[1], edoxa_int(C ? C->offered[R->place++].load(std::memory_order_acquire) : (R->place++, 0)));
}
// node_settle R A B: this test offers A, or what another process has settled in the meantime: B
EDOXA_FN edoxa_node_settle(edoxaTerm **a) {
  Run *R = runArg(a[0]);
  Choices *C = R->part->load(std::memory_order_acquire);
  if (!C) {
    Choices *fresh = (Choices *)edoxa_alloc(sizeof(Choices)); // all zero
    if (R->part->compare_exchange_strong(C, fresh, std::memory_order_acq_rel)) {
      C = fresh;
    }
  }
  uint8_t stands = 0, mine = (uint8_t)edoxa_int_value(deref(a[1]));
  if (C->offered[R->place - 1].compare_exchange_strong(stands, mine, std::memory_order_acq_rel)) {
    stands = mine;
  }
  return edoxa_unify(a[2], edoxa_int(stands));
}

// node_known N P B: B was computed with P bits or more; in a trial, with exactly as many
EDOXA_FN edoxa_node_known(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  Known *K = N->known(bitsArg(a[1]));
  return K && edoxa_unify(a[2], K->ball);
}

// ball was computed for N with so many bits, and contains no variable, bound or not. One with more bits stays
static void keep(Node *N, int64_t bits, edoxaTerm *ball) {
  std::atomic<Known *> &slot = N->slot(bits);
  Known *old = slot.load(std::memory_order_acquire);
  if (N->known(bits)) { // so also a point in a trial
    return;
  }
  Known *K = (Known *)edoxa_alloc(sizeof(Known));
  K->bits = bits;
  K->ball = ball;
  while (!slot.compare_exchange_weak(old, K, std::memory_order_acq_rel)) {
    if (bits > 0 && old && old->bits >= bits) {
      return;
    }
  }
}
// node_keep N P B: B was computed with P bits
EDOXA_FN edoxa_node_keep(edoxaTerm **a) {
  if (!isGround(a[2])) {
    edoxa_fatal("node: the ball contains an unbound variable: " + showTerm(a[2]));
  }
  keep(nodeArg(a[0]), bitsArg(a[1]), copyTerm(a[2]));
  return 1;
}

// As worth in lib/precise_reals.edoxa: the number of bits that a ball is good for, if P were asked for and the run has so many
static int64_t worth(edoxaTerm *ball, int64_t P, int64_t bits) {
  if (P < 0 || P >= bits) {
    return P;
  }
  int64_t e = ballErrorBits(ball);
  return e == INT64_MIN ? bits : std::max(P, std::min(bits, -e));
}
// node_advance Ns Ps P B L Rest X: computes the first ones of Ns, which come from node_pending or node_asked, as compute_one of
// lib/precise_reals.edoxa does it, up to the first one that is not simple or whose operands somebody has emptied. Rest: that one and all
// after it, with their numbers of bits, and X is L; or X is the ball of the last one. Each is asked for with its number in Ps, or all with P if
// Ps is []; the run has B bits. L is any ball. Now and then it stops for other processes
EDOXA_FN edoxa_node_advance(edoxaTerm **a) {
  edoxaTerm *nodes = deref(a[0]), *asked = deref(a[1]), *last = deref(a[4]);
  const int64_t all = bitsArg(a[2]), run = bitsArg(a[3]);
  const bool each = asked->tag == T_STRUCT && asked->arity == 2;
  for (int n = 0; n < 1000 && nodes->tag == T_STRUCT && nodes->arity == 2; ++n) {
    Node *N = nodeArg(nodes->args()[0]);
    int64_t P = each ? edoxa_int_value(deref(asked->args()[0])) : all;
    if (!N->simple) {
      break;
    }
    int64_t bits = P > all && P + 16 > run ? P + 16 : run; // graph_bits
    edoxaTerm *t = deref(N->formula), *x = deref(t->args()[0]), *y = nullptr, *ball;
    if (N->simple == 'm' || N->simple == 't') {
      if (P < 0 || (N->simple == 't' && tailWaits(N))) {
        break;
      }
      const bool m = N->simple == 'm'; // mapped K H M X, tailed K Ab X H M
      int64_t Q = P + edoxa_int_value(x);
      Known *K = nodeArg(t->args()[m ? 3 : 2])->known(Q);
      ball = K ? ballImage(t->args()[m ? 1 : 3], t->args()[m ? 2 : 4], K->ball, std::max(bits, Q + 16), !m) : nullptr;
      if (!ball) {
        break;
      }
      keep(N, worth(ball, P, bits), ball);
    } else if (N->simple == 'i') {
      ball = ballOperation('i', x, nullptr, bits, last);
      keep(N, Exact, ball);
    } else {
      if (N->simple != 'q') {
        Known *K = nodeArg(x)->known(P), *L = t->arity == 2 ? nodeArg(t->args()[1])->known(P) : K;
        if (!K || !L) {
          break;
        }
        x = K->ball;
        y = L->ball;
      }
      ball = ballOperation(N->simple, x, y, bits, last);
      keep(N, worth(ball, P, bits), ball);
    }
    last = ball;
    nodes = deref(nodes->args()[1]);
    asked = each ? deref(asked->args()[1]) : asked;
  }
  return edoxa_unify(a[5], nodes) && edoxa_unify(a[6], asked) && edoxa_unify(a[7], last);
}

EDOXA_FN edoxa_node_bits(edoxaTerm **a) {
  Known *K = nodeArg(a[0])->proven.load(std::memory_order_acquire);
  return edoxa_unify(a[1], edoxa_int(K ? K->bits : 0));
}

// node_pending N P Ns: the nodes that a run with P bits has to compute for N, each after its operands, N last; N itself
// always. With a stack of its own, since a graph can be very deep. Nothing is allocated in the heap of terms on the way, and
// all nodes hang on N, so the collector needs to know nothing
EDOXA_FN edoxa_node_pending(edoxaTerm **a) {
  int64_t bits = bitsArg(a[1]);
  edoxaTerm *root = deref(a[0]);
  NodeSet entered;
  std::vector<std::pair<edoxaTerm *, bool>> stack{{root, false}}; // and whether its operands are in the order already
  std::vector<edoxaTerm *> order;
  while (!stack.empty()) {
    auto [t, ready] = stack.back();
    if (ready) {
      order.push_back(t);
      stack.pop_back();
    } else if (!entered.insert(nodeArg(t))) { // it was put on the stack twice
      stack.pop_back();
    } else {
      stack.back().second = true;
      operands(nodeArg(t), [&](edoxaTerm *x) {
        Node *X = nodeArg(x);
        if (!X->known(bits) && !entered.contains(X)) {
          stack.push_back({x, false});
        }
      });
    }
  }
  edoxaVec list;
  for (edoxaTerm *t : order) {
    list.push_back(t);
  }
  return edoxa_unify(a[2], edoxa_list(list));
}

// node_asked N P E Ns Ps: the same for a careful node, with the number of bits that each one is asked for: mapped K _ _ X and
// tailed K _ X _ _ ask X for K more than they are asked for, operations for as many, and the largest number counts (but see tailWaits). What an rcons
// asks for is known only when its goal has run, so it asks itself. One that is left out here is computed when somebody asks for it.
// If N itself is not the last of Ns, they have to be computed, and then node_asked is to be called again
EDOXA_FN edoxa_node_asked(edoxaTerm **a) {
  struct Asked {
    edoxaTerm *term;
    int64_t bits;
    bool expanded; // its operands are looked at here
    enum { WAITING, OPEN, DONE } state = WAITING;
  };
  std::unordered_map<Node *, size_t> number;
  std::vector<Asked> all{{deref(a[0]), bitsArg(a[1]), true}};
  std::vector<size_t> stack{0}, order;
  number[nodeArg(all[0].term)] = 0;
  const int64_t first = edoxa_int_value(deref(a[2]));
  bool waits = false;
  settle(nodeArg(a[0]));
  auto below = [&](Node *N, int64_t bits) -> int64_t { // how many bits the operands are asked for
    bool more = isFormula(N, "mapped") || isFormula(N, "tailed");
    bits += more ? edoxa_int_value(deref(deref(N->formula)->args()[0])) : 0;
    if (tailWaits(N)) { // it asks for the others itself
      waits = true;
      return std::min(bits, first);
    }
    return bits;
  };
  auto opaque = [](Node *N) { return isFormula(N, "consed"); };
  while (!stack.empty()) {
    size_t i = stack.back();
    if (all[i].state != Asked::WAITING) { // its operands are in the order now; or it was in the stack twice
      stack.pop_back();
      if (all[i].state == Asked::OPEN) {
        order.push_back(i);
      }
      all[i].state = Asked::DONE;
      continue;
    }
    all[i].state = Asked::OPEN;
    Node *N = nodeArg(all[i].term);
    if (!all[i].expanded || opaque(N)) {
      continue;
    }
    int64_t bits = below(N, all[i].bits);
    operands(N, [&](edoxaTerm *x) {
      Node *X = nodeArg(x);
      auto [at, fresh] = number.try_emplace(X, all.size());
      if (fresh) {
        all.push_back({x, bits, !X->known(bits)});
        stack.push_back(at->second);
      } else if (all[at->second].state == Asked::WAITING) { // waiting in the stack: it has to come before this one too
        stack.push_back(at->second);
      }
    });
  }
  // A node comes after its operands in the order. So from the end on, all who ask for one are done when it is its turn
  for (size_t k = order.size(); k-- > 0;) {
    Asked &A = all[order[k]];
    Node *N = nodeArg(A.term);
    if (k + 1 < order.size() && N->known(A.bits)) {
      A.term = nullptr;
      continue;
    }
    if (!opaque(N) && A.expanded) {
      int64_t bits = below(N, A.bits);
      operands(N, [&](edoxaTerm *x) {
        Asked &X = all[number.at(nodeArg(x))];
        X.bits = std::max(X.bits, bits);
      });
    }
  }
  // If an rtail waits, each rcons comes first, alone. Mostly it is settled then, and no rtail waits any more
  auto comesFirst = [&](size_t i) { return i != 0 && all[i].term && opaque(nodeArg(all[i].term)) && !isSettled(nodeArg(all[i].term)); };
  bool part = waits && std::any_of(order.begin(), order.end(), comesFirst);
  edoxaVec nodes, bits;
  for (size_t i : order) {
    if (part ? comesFirst(i) : all[i].term != nullptr) {
      nodes.push_back(all[i].term);
      bits.push_back(edoxa_int(all[i].bits));
    }
  }
  return edoxa_unify(a[3], edoxa_list(nodes)) && edoxa_unify(a[4], edoxa_list(bits));
}

// node_clean N: after a request for N. Of all below it, only numbers that were asked for themselves keep their balls: a long
// computation would keep as many long numbers as it has steps. A run that needs an emptied node computes it again
EDOXA_FN edoxa_node_clean(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  N->asked.store(1, std::memory_order_relaxed);
  N->empty(false);
  std::vector<Node *> stack{N};
  NodeSet seen;
  seen.insert(N);
  while (!stack.empty()) {
    Node *M = stack.back();
    stack.pop_back();
    operands(M, [&](edoxaTerm *x) {
      Node *X = nodeArg(x);
      if (seen.insert(X)) {
        X->empty(!X->asked.load(std::memory_order_relaxed));
        stack.push_back(X);
      }
    });
  }
  return 1;
}

// ---- a creal as text ----
namespace {

// The formula down to some depth, as Edoxa writes it, with ... for what is below. Nothing is computed. A number that is used twice
// is written twice, so the text could be of any length, and writing it stops when it is longer than the limit
struct FormulaText {
  static constexpr size_t Limit = 200;
  std::string out;
  bool cut = false, unknown = false; // there is more below; a formula of another module

  enum Level { SUM, PRODUCT, FACTOR, ARGUMENT }; // what may stand there without parentheses: 1 + 2, 1 * 2, sin 1, 1

  void operation(edoxaTerm *x, const char *op, edoxaTerm *y, Level own, Level at, int depth) {
    bool paren = own < at;
    size_t start = out.size();
    out += paren ? "(" : "";
    size_t inner = out.size();
    write(x, own, depth - 1);
    out += op;
    write(y, (Level)(own + 1), depth - 1);
    if (out.compare(inner, out.npos, std::string("...") + op + "...") == 0) { // says nothing
      out.resize(start);
      out += "...";
      return;
    }
    out += paren ? ")" : "";
  }
  void number(const std::string &s, Level at, bool whole) {
    if (!whole && s.size() > Limit) {
      out += "...";
      return;
    }
    Level own = s[0] == '-' ? SUM : s.find('/') != s.npos ? PRODUCT : ARGUMENT; // -1/2 as an operand always gets parentheses
    bool paren = own < at || (s[0] == '-' && !whole);
    out += paren ? "(" + s + ")" : s;
  }
  void write(edoxaTerm *node, Level at, int depth, bool root = false) {
    node = deref(node);
    if (out.size() > Limit || unknown) {
      return;
    }
    edoxaTerm *t = deref(nodeArg(node)->formula);
    if (t->tag != T_STRUCT) {
      unknown = true;
      return;
    }
    std::string f = t->name();
    edoxaTerm **a = t->args();
    if (f == "whole" || f == "fraction") {
      return number(showTerm(a[0]), at, root);
    }
    if (f == "pi") {
      out += "creal_pi";
      return;
    }
    if (depth == 0) {
      out += "...";
      cut = true;
      return;
    }
    if (f == "plus" || f == "minus") {
      return operation(a[0], f == "plus" ? " + " : " - ", a[1], SUM, at, depth);
    }
    if (f == "times" || f == "over") {
      return operation(a[0], f == "times" ? " * " : " / ", a[1], PRODUCT, at, depth);
    }
    if (f == "mapped") { // H * X + M, with H > 0
      std::string h = showTerm(a[1]), m = showTerm(a[2]);
      bool factor = h != "1", sum = m != "0", paren = !root && (sum ? SUM : factor ? PRODUCT : ARGUMENT) < at;
      out += paren ? "(" : "";
      if (factor) {
        number(h, PRODUCT, false);
        out += " * ";
      }
      write(a[3], factor ? FACTOR : sum ? SUM : at, depth - 1);
      if (sum) {
        out += m[0] == '-' ? " - " : " + ";
        number(m[0] == '-' ? m.substr(1) : m, PRODUCT, false);
      }
      out += paren ? ")" : "";
      return;
    }
    static const char *Names[][2] = {{"negated", "-"},     {"absolute", "abs"}, {"smaller", "min"}, {"larger", "max"},           {"root", "sqrt"},   {"power", "exp"},      {"logarithm", "log"},
                                     {"sine", "sin"},      {"cosine", "cos"},   {"arc", "arctan"},  {"continued", "from_exact"}, {"limited", "limit"}, {"solution", "number"},
                                     {"tailed", "rtail"},  {"consed", "rcons"}};
    for (auto &[name, shown] : Names) {
      if (f != name) {
        continue;
      }
      bool paren = !root && (at == ARGUMENT || shown[0] == '-');
      out += paren ? "(" : "";
      out += shown;
      int32_t n = f == "tailed" || f == "consed" ? t->arity - 2 : t->arity; // the last two of these follow from the interval
      for (int32_t i = f == "tailed" ? 1 : 0; i < n; ++i) {
        edoxaTerm *x = deref(a[i]);
        if (x->tag == T_HANDLE && x->ctor() == HD_NODE && deref(nodeArg(x)->formula)->tag != T_STRUCT) {
          continue; // the store of an rcons
        }
        out += " ";
        if (x->tag == T_HANDLE && x->ctor() == HD_NODE) {
          write(x, ARGUMENT, depth - 1);
        } else {
          std::string s = showArg(x); // a function, or an exact
          out += s.size() > Limit ? "..." : s;
        }
      }
      out += paren ? ")" : "";
      return;
    }
    unknown = true;
  }
};

} // namespace

// made N, a creal of lib/creals.edoxa: its formula, at the greatest depth with which it has no more than 200 characters. Else ""
std::string showCreal(edoxaTerm *t) {
  if (t->tag != T_STRUCT || t->arity != 1 || strcmp(t->name(), "made")) {
    return "";
  }
  edoxaTerm *n = deref(t->args()[0]);
  if (n->tag != T_HANDLE || n->ctor() != HD_NODE) {
    return "";
  }
  std::string best;
  for (int depth = 1;; ++depth) {
    FormulaText F;
    F.write(n, FormulaText::SUM, depth, true);
    if (F.unknown) {
      return "";
    }
    if (depth == 1 || F.out.size() <= FormulaText::Limit) {
      best = F.out;
    }
    if (!F.cut || F.out.size() > FormulaText::Limit) {
      return best;
    }
  }
}
