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
#include "rt.h"

#include <atomic>
#include <cstring>
#include <string>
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

// The operands of a node: the arguments of its formula that are nodes
template <class F> void operands(Node *N, F each) {
  edoxaTerm *t = deref(N->formula);
  for (int32_t i = 0; t->tag == T_STRUCT && i < t->arity; ++i) {
    edoxaTerm *x = deref(t->args()[i]);
    if (x->tag == T_HANDLE && x->ctor() == HD_NODE) {
      each(x);
    }
  }
}

} // namespace

EDOXA_FN edoxa_node_new(edoxaTerm **a) {
  if (!isGround(a[0])) {
    edoxa_fatal("a number cannot contain an unbound variable: " + showTerm(a[0]));
  }
  static std::atomic<int64_t> Counter{0};
  Node *N = (Node *)edoxa_alloc(sizeof(Node)); // all zero
  N->formula = copyTerm(a[0]);                 // backtracking may undo what the term has bound
  return edoxa_unify(a[1], newHandle(HD_NODE, ++Counter, N));
}
EDOXA_FN edoxa_node_formula(edoxaTerm **a) { return edoxa_unify(a[1], nodeArg(a[0])->formula); }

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

// node_keep N P B: B was computed with P bits. One with more bits stays
EDOXA_FN edoxa_node_keep(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  int64_t bits = bitsArg(a[1]);
  if (!isGround(a[2])) {
    edoxa_fatal("node: the ball contains an unbound variable: " + showTerm(a[2]));
  }
  std::atomic<Known *> &slot = N->slot(bits);
  Known *old = slot.load(std::memory_order_acquire);
  if (N->known(bits)) { // so also a point in a trial
    return 1;
  }
  Known *K = (Known *)edoxa_alloc(sizeof(Known));
  K->bits = bits;
  K->ball = copyTerm(a[2]);
  while (!slot.compare_exchange_weak(old, K, std::memory_order_acq_rel)) {
    if (bits > 0 && old && old->bits >= bits) {
      return 1;
    }
  }
  return 1;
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
    static const char *Names[][2] = {{"negated", "-"},     {"absolute", "abs"}, {"smaller", "min"}, {"larger", "max"},           {"root", "sqrt"},   {"power", "exp"},      {"logarithm", "log"},
                                     {"sine", "sin"},      {"cosine", "cos"},   {"arc", "arctan"},  {"continued", "from_exact"}, {"limited", "limit"}, {"solution", "number"}};
    for (auto &[name, shown] : Names) {
      if (f != name) {
        continue;
      }
      bool paren = !root && (at == ARGUMENT || shown[0] == '-');
      out += paren ? "(" : "";
      out += shown;
      for (int32_t i = 0; i < t->arity; ++i) {
        edoxaTerm *x = deref(a[i]);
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
