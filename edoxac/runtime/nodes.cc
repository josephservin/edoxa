// Nodes: real numbers that can be kept (PLAN.md, "creal"). A node is a handle: a formula, whose operands are ground terms or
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
// A node made of nothing but + - * /, sqrt, exp and the like has a first ball, computed when it is made: what a run with 64 bits gives, in machine
// numbers (ball64.h). It is never dropped, so many a test and a short answer need no run. If there is none, a run finds out why.
//
// The arithmetic nodes, H * X + M among them, are computed here (node_go, node_advance), all others in Edoxa. So a formula with one of the names in Operations
// has to mean what it says, whichever module it is from.
#include "ball128.h"
#include "ball64.h"
#include "box_long.h"
#include "rt.h"

#include <algorithm>
#include <atomic>
#include <cstring>
#include <mutex>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

#define EDOXA_FN extern "C" int32_t

static edoxaTerm *constantTerm(int64_t n, int64_t d);

namespace {

constexpr int64_t Exact = INT64_MAX; // the number of bits of a ball that is a point: it serves every run, and is never dropped

// What is known of a node with so many bits; never changed. The collector takes it for a structure with one argument, the ball
struct Known {
  edoxaTerm head;
  static constexpr size_t Bytes = 32;
  edoxaTerm *&ball() { return head.args()[0]; }
  int64_t &bits() { return *(int64_t *)(head.args() + 1); }
};
Known *newKnown(int64_t bits, edoxaTerm *ball) {
  Known *K = (Known *)heapAlloc(H_CELL, Known::Bytes);
  memset((void *)K, 0, Known::Bytes);
  K->head.tag = T_STRUCT;
  K->head.arity = 1;
  K->ball() = ball;
  K->bits() = bits;
  return K;
}

// The cell of the handle itself, with all that a node has. The operands of a formula with one or two arguments stand in it; it is made
// again as a term when Edoxa asks for it. A short fraction stands there as two numbers. If an operand of + - * / is a constant with small numbers, these
// stand in the place of the pointer (packed), so a long sum of fractions has one node for each step, and a run knows only the others as operands. Any other formula stands there as a term. A store of a pointer has to be followed by edoxa_remember:
// a minor collection looks at an old node only if it was changed
struct Slots;
struct Node {
  int32_t tag;       // as in edoxaTerm, up to handle
  uint32_t mark;     // see Planning; 0 for all others
  int32_t handle;
  std::atomic<uint32_t> word; // the flags; and what never changes: careful, arity + 2, and the constructor of the formula
  std::atomic<Slots *> slots; // none for most nodes
  union {
    edoxaTerm *arg[2]; // the second one, if it is not used: the first Choices, never dropped
    struct {
      int64_t n, d;    // CONSTANT: n / d in lowest terms, d > 0: whole n if d is 1, else fraction n / d, and then both are short
    };
  };
  // The first ball, if FIRST is set. The cell of a constant ends here: its first ball is computed when it is needed
  uint64_t firstM;
  uint32_t firstR;
  int32_t firstE;
  // The arity of a formula with up to two arguments, which are arg; or TERM: it is arg[0]; or CONSTANT
  static constexpr int32_t TERM = -1, CONSTANT = -2;
  static constexpr int CarefulAt = 6, ArityAt = 8, CidAt = 11;
  static_assert(EdoxaMaxCtors <= 1 << (32 - CidAt));
  uint32_t fixed() const { return word.load(std::memory_order_relaxed); }
  int32_t cid() const { return (int32_t)(fixed() >> CidAt); }
  int32_t arity() const { return (int32_t)(fixed() >> ArityAt & 7) - 2; }
  int careful() const { return (int)(fixed() >> CarefulAt & 3); } // 1: there is a construct of LRT in it; 2: and one is an rcons
  void start(int32_t cid, int32_t arity, int careful) { // for a new node
    word.store((uint32_t)cid << CidAt | (uint32_t)(arity + 2) << ArityAt | (uint32_t)careful << CarefulAt, std::memory_order_relaxed);
  }
  const struct Operation &operation() const;
  char simple() const; // the operation, if the runtime can compute it, else 0
  char lrt() const;    // a construct of LRT, which asks for its operands itself, else 0

  enum : uint32_t { // below CarefulAt
    ASKED = 1,  // somebody wanted this number: its ball is kept
    INSIDE = 2, // of an rtail: nothing is cut off, see tailWaits
    SETTLED = 4, // the goal of each rcons in it has run, and gave a number without one: all bits will come
    FIRST = 8,
    NEGATIVE = 16, // the first ball is around -firstM
    WRAPPED = 32 // behind it in the same cell is the creal made N, see wrapped. The collector takes a pointer into a cell for one to the cell
  };
  // n / d with |n| < 2^30 and d < 2^31 as one word: no pointer has the highest bit
  static constexpr int64_t Middle = (int64_t)1 << 30;
  bool packs() const { return arity() == CONSTANT && n < Middle && n > -Middle && d < 2 * Middle; }
  edoxaTerm *packed() const { return (edoxaTerm *)((uint64_t)1 << 63 | (uint64_t)(n + Middle) << 32 | (uint64_t)d); }
  bool isPacked(int32_t i) const { return arity() > 0 && (int64_t)arg[i] < 0; }
  int64_t packedN(int32_t i) const { return ((int64_t)arg[i] >> 32 & (2 * Middle - 1)) - Middle; }
  int64_t packedD(int32_t i) const { return (int64_t)arg[i] & (2 * Middle - 1); }

  bool is(uint32_t flag) const { return fixed() & flag; }
  static constexpr size_t WrapBytes = 16 + sizeof(edoxaTerm *); // as newStruct
  size_t bytes() const { return arity() == CONSTANT ? offsetof(Node, firstM) : sizeof(Node); }
  edoxaTerm *wrapped() const { return (edoxaTerm *)((char *)this + bytes()); }
  void setFresh(uint32_t flag) { word.store(fixed() | flag, std::memory_order_relaxed); } // nobody else has it yet
  void set(uint32_t flag) { word.fetch_or(flag, std::memory_order_relaxed); }

  edoxaTerm *term() const { return (edoxaTerm *)this; }
  // The arguments of the formula, if it is a structure
  bool isStruct() const { return arity() != TERM || arg[0]->tag == T_STRUCT; }
  int32_t count() const { return arity() >= 0 ? arity() : arity() == CONSTANT ? 1 : arg[0]->tag == T_STRUCT ? arg[0]->arity : 0; }
  edoxaTerm *at(int32_t i) const {
    if (arity() == CONSTANT) {
      return d == 1 ? edoxa_int(n) : fractionTerm(n, d);
    }
    return isPacked(i) ? constantTerm(packedN(i), packedD(i)) : deref(arity() >= 0 ? arg[i] : arg[0]->args()[i]);
  }
  const char *name() const { return arity() != TERM ? edoxaCtorName[cid()] : arg[0]->name(); }
  edoxaTerm *formula() const {
    if (arity() == CONSTANT) {
      edoxaTerm *x[1] = {at(0)};
      return structOf(cid(), 1, x);
    }
    if (arity() < 0) {
      return arg[0];
    }
    edoxaTerm *x[2] = {nullptr, nullptr};
    for (int32_t i = 0; i < arity(); ++i) {
      x[i] = isPacked(i) ? at(i) : arg[i];
    }
    return structOf(cid(), arity(), x);
  }
  std::atomic<struct Choices *> *choices() {
    if (arity() > 1 || arity() == CONSTANT) {
      edoxa_fatal("the formula of a number that is given by a goal has one argument");
    }
    return (std::atomic<Choices *> *)&arg[1];
  }

  std::atomic<Known *> &slot(int64_t bits); // makes the slots, if there are none
  Known *proven() const;
  Known *slotFor(int64_t bits) const;
  static constexpr int64_t FirstBits = 64;
  bool firstOf(int32_t i, Ball64 &b) const { // of an operand
    return isPacked(i) ? ball64::fraction(packedN(i), packedD(i), b) : ((Node *)deref(arg[i]))->first(b);
  }
  bool first(Ball64 &b) const {
    if (arity() == CONSTANT) {
      return ball64::fraction(n, d, b);
    }
    if (!is(FIRST)) {
      return false;
    }
    b = {firstM, firstR, firstE, is(NEGATIVE)};
    return true;
  }
  bool isWhole() const { return arity() == CONSTANT && d == 1; } // its ball is a point, and always known
  bool isKnown(int64_t bits) { return isWhole() || slotFor(bits) || (bits > 0 && bits <= FirstBits && (arity() == CONSTANT || is(FIRST))); }
  edoxaTerm *known(int64_t bits) { // the ball, or none
    if (isWhole()) {
      return ballOfFraction(n, 1, FirstBits, nullptr);
    }
    if (Known *K = slotFor(bits)) {
      return K->ball();
    }
    Ball64 b;
    return bits > 0 && bits <= FirstBits && first(b) ? ballOfWords(b.neg, b.m, b.r, b.e) : nullptr;
  }
  void empty(bool all);
};
// The two slots of a node, made when the first ball comes; H_PTRS, so a store needs no edoxa_remember
struct Slots {
  std::atomic<Known *> trial, proven;
};
std::atomic<Known *> &Node::slot(int64_t bits) {
  Slots *there = slots.load(std::memory_order_acquire);
  if (!there) {
    Slots *fresh = (Slots *)heapAlloc(H_PTRS, sizeof(Slots)); // all zero
    if (slots.compare_exchange_strong(there, fresh, std::memory_order_acq_rel)) {
      edoxa_remember(&slots);
      there = fresh;
    }
  }
  return bits > 0 ? there->proven : there->trial;
}
Known *Node::proven() const {
  Slots *there = slots.load(std::memory_order_acquire);
  return there ? there->proven.load(std::memory_order_acquire) : nullptr;
}
Known *Node::slotFor(int64_t bits) const {
  Slots *there = slots.load(std::memory_order_acquire);
  if (!there) {
    return nullptr;
  }
  Known *K = there->proven.load(std::memory_order_acquire);
  if (K && (bits > 0 ? K->bits() >= bits : K->bits() == Exact)) {
    return K;
  }
  K = there->trial.load(std::memory_order_acquire);
  return K && K->bits() == bits ? K : nullptr; // only in a trial, for the bits of a proven ball are positive
}
void Node::empty(bool all) {
  Slots *there = slots.load(std::memory_order_acquire);
  if (!there) {
    return;
  }
  there->trial.store(nullptr, std::memory_order_release);
  Known *K = there->proven.load(std::memory_order_acquire);
  if (all && K && K->bits() != Exact) {
    there->proven.store(nullptr, std::memory_order_release);
  }
}
static_assert(sizeof(std::atomic<Known *>) == sizeof(void *) && std::atomic<Known *>::is_always_lock_free);
static_assert(offsetof(Node, firstM) == NodeCell && offsetof(Node, handle) == offsetof(edoxaTerm, cid) && sizeof(Node) == 56 &&
              offsetof(Node, slots) == NodeSlots && offsetof(Node, arg) == NodeArgs, "the collector reads nodes with this layout");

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
  return (Node *)t;
}

int64_t bitsArg(edoxaTerm *t) {
  int64_t bits = edoxa_int_value(deref(t));
  if (!bits) {
    edoxa_fatal("node: the number of bits is 0");
  }
  return bits;
}

// The operations of ballOperation, by the names that lib/creals.edoxa has for them; and h * x + m, 'm', and the same cut off, 't'. The
// constructs of LRT ask for their operands themselves, with fewer bits or more than they are asked for: a program that calls
// itself in the goal of an rcons may not come to an end if it is asked for one bit too many
// first: an operation that only gives a first ball. function: one that a run with up to FunctionBits computes; for more the library does
struct Operation { const char *name; int32_t arity; char simple, lrt, first = 0, function = 0; };
constexpr Operation Operations[] = {
    {"", 0, 0, 0}, {"plus", 2, '+', 0}, {"minus", 2, '-', 0}, {"times", 2, '*', 0}, {"over", 2, '/', 0}, {"negated", 1, '~', 0}, {"absolute", 1, '|', 0},
    {"fraction", 1, 'q', 0}, {"whole", 1, 'i', 0}, {"mapped", 4, 'm', 'm'}, {"tailed", 5, 't', 't'}, {"consed", 5, 0, 'c'},
    {"smaller", 2, 0, 0, '<'}, {"larger", 2, 0, 0, '>'}, {"root", 1, 0, 0, 'v', 'v'}, {"pi", 0, 0, 0, 'p', 'p'},
    {"power", 1, 0, 0, 'e', 'e'}, {"logarithm", 1, 0, 0, 'l', 'l'}, {"sine", 1, 0, 0, 's', 's'}, {"cosine", 1, 0, 0, 'c', 'c'}, {"arc", 1, 0, 0, 'a', 'a'}};
// Those with an entry in first: for them no result on constants is worked out
constexpr bool hasOnlyFirst(char op) {
  for (const Operation &O : Operations) {
    if (O.first == op) {
      return true;
    }
  }
  return false;
}
constexpr bool isFunction(char op) { return op == 'e' || op == 'l' || op == 's' || op == 'c' || op == 'a'; }
// By the constructor, so that the names are compared once: 0 not known yet, else 1 more than the place in Operations
const Operation &operationOf(int32_t cid, int32_t arity) {
  static std::atomic<uint8_t> Places[EdoxaMaxCtors];
  uint8_t place = Places[cid].load(std::memory_order_relaxed);
  if (!place) {
    place = 1;
    for (size_t i = 1; i < std::size(Operations); ++i) {
      if (arity == Operations[i].arity && !strcmp(edoxaCtorName[cid], Operations[i].name)) {
        place = (uint8_t)(i + 1);
      }
    }
    Places[cid].store(place, std::memory_order_relaxed);
  }
  return Operations[place - 1];
}
const Operation &Node::operation() const { return operationOf(cid(), count()); }
char Node::simple() const { return operation().simple; }
char Node::lrt() const { return operation().lrt; }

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

// The operands of a node: the arguments of its formula that are nodes, but no packed constants. The store of an rcons is one too, but no number: its formula
// is an int, and its slot holds link H M N once the goal has been run. Its operand is N. The store itself is never emptied, for
// the goal must not run twice: with other choices it could give another number
template <class F> void operands(Node *N, F each) {
  for (int32_t i = 0, n = N->arity() == Node::CONSTANT ? 0 : N->count(); i < n; ++i) {
    if (i < 2 && N->isPacked(i)) {
      continue;
    }
    edoxaTerm *x = N->at(i);
    if (x->tag != T_HANDLE || x->ctor() != HD_NODE) {
      continue;
    }
    if (nodeArg(x)->isStruct()) {
      each(x);
    } else if (Known *K = nodeArg(x)->proven()) {
      each(deref(deref(K->ball())->args()[2]));
    }
  }
}

bool isSettled(Node *N) { return N->careful() < 2 || N->is(Node::SETTLED); }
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
      if (all && numbers > 0) { // an rcons has none before its goal has run
        N->set(Node::SETTLED);
      }
    } else if (!isSettled(N) && seen.insert(N)) {
      stack.push_back({N, true});
      operands(N, [&](edoxaTerm *x) { stack.push_back({nodeArg(x), false}); });
    }
  }
}
// An rtail of a number that may give some bits and then no more, for there is an rcons in it. If all of it is cut off, the first bits
// do, so it asks for one after the other, until it is known that nothing is cut off
bool tailWaits(Node *N) { return N->lrt() == 't' && !isSettled(N) && !N->is(Node::INSIDE); }

} // namespace

// An argument of a formula, for good: backtracking may undo what a variable has bound
static edoxaTerm *lasting(edoxaTerm *t, edoxaTerm *formula) {
  t = deref(t);
  if (t->tag == T_HANDLE || t->tag == T_INT) {
    return t;
  }
  if (!isGround(t)) {
    edoxa_fatal("a number cannot contain an unbound variable: " + showTerm(formula));
  }
  return copyTerm(t);
}
static Node *newNode(size_t bytes = sizeof(Node)) {
  Node *N = (Node *)heapAlloc(H_CELL, bytes);
  memset((void *)N, 0, bytes);
  N->tag = T_HANDLE;
  N->handle = HD_NODE;
  return N;
}
// The whole numbers from SmallMin to SmallMax exist once, side by side outside of the heap: the address of the creal says which number
// it is, and compiled code counts with addresses (inlineCreal in codegen.cc). Each is made when it is first needed. All that one ever
// gets is the ball that is a point, so none points into the heap
constexpr int64_t SmallMin = -256, SmallMax = 1023;
constexpr size_t SmallBytes = 64;
extern "C" {
alignas(64) char edoxa_small_creals[(SmallMax - SmallMin + 1) * SmallBytes];
}
static_assert(offsetof(Node, firstM) == 40 && offsetof(Node, firstM) + Node::WrapBytes <= SmallBytes, "codegen.cc knows where the creal is");
static bool isSmall(int64_t n, int64_t d) { return d == 1 && n >= SmallMin && n <= SmallMax; }
// All but the tag, see constantNode
static void wrap(Node *N) {
  edoxaTerm *t = N->wrapped();
  t->cid = EDOXA_CTOR("made", IncomparableIndex);
  t->arity = 1;
  *(edoxaTerm **)((char *)t + 16) = N->term(); // its first argument; args() would read the tag
  N->setFresh(Node::WRAPPED);
}
static Node *smallPlace(int64_t n) { return (Node *)(edoxa_small_creals + (size_t)(n - SmallMin) * SmallBytes); }
// The tag of the creal is written last
static bool isMade(Node *N) { return __atomic_load_n(&((edoxaTerm *)((char *)N + offsetof(Node, firstM)))->tag, __ATOMIC_ACQUIRE) == T_STRUCT; }
// The node, if x is one of these creals
static inline Node *smallNode(edoxaTerm *x) {
  const uintptr_t at = (uintptr_t)x - (uintptr_t)edoxa_small_creals;
  return at < sizeof edoxa_small_creals ? (Node *)(edoxa_small_creals + at / SmallBytes * SmallBytes) : nullptr;
}
static void fillConstant(Node *N, int64_t n, int64_t d) {
  N->start(d == 1 ? EDOXA_CTOR("whole", 0) : EDOXA_CTOR("fraction", 1), Node::CONSTANT, 0); // as in lib/creals.edoxa
  N->n = n;
  N->d = d;
}
static std::atomic<bool> SmallTaken[SmallMax - SmallMin + 1];
// n / d as a node
static Node *constantNode(int64_t n, int64_t d) {
  if (isSmall(n, d)) {
    Node *N = smallPlace(n);
    if (isMade(N)) {
      return N;
    }
    // Who comes while another one makes it does not wait, but takes a node of its own
    if (!SmallTaken[n - SmallMin].exchange(true, std::memory_order_relaxed)) {
      N->tag = T_HANDLE;
      N->handle = HD_NODE;
      fillConstant(N, n, d);
      wrap(N);
      __atomic_store_n(&N->wrapped()->tag, (int32_t)T_STRUCT, __ATOMIC_RELEASE);
      return N;
    }
  }
  Node *N = newNode(offsetof(Node, firstM) + Node::WrapBytes);
  fillConstant(N, n, d);
  wrap(N);
  N->wrapped()->tag = T_STRUCT;
  return N;
}
static edoxaTerm *constantTerm(int64_t n, int64_t d) { return constantNode(n, d)->term(); }
// Small constants among the operands of + - * / move into the node. Not those of an operation that the library may compute, as min: it asks for nodes
static void packOperands(Node *N) {
  if (N->arity() == 2 && !N->careful() && (N->simple() == '+' || N->simple() == '-' || N->simple() == '*' || N->simple() == '/')) {
    for (edoxaTerm *&x : N->arg) {
      if (const Node *X = nodeArg(x); X->packs()) {
        x = X->packed();
      }
    }
  }
}
// The operation with constants is a constant, if it is short. Not if something is divided by 0: that is an error only when somebody
// asks for the number. And not if fractions give 0: 1 / (1/3 - 1/3) has to stay unknown, and must not stop who asks for it
static Node *folded(char op, const Node *X, const Node *Y) {
  auto isShort = [](const Node *N) { return N->arity() == Node::CONSTANT && N->n < ShortEnd && N->n > -ShortEnd; };
  if (!isShort(X) || !isShort(Y) || (op == '/' && !Y->n)) {
    return nullptr;
  }
  if (int64_t w; X->d == 1 && Y->d == 1 && op != '/') { // whole numbers
    switch (op) {
    case '+': w = X->n + Y->n; break;
    case '-': w = X->n - Y->n; break;
    case '*':
      if (__builtin_mul_overflow(X->n, Y->n, &w)) {
        return nullptr;
      }
      break;
    case '~': w = -X->n; break;
    case '|': w = X->n < 0 ? -X->n : X->n; break;
    default: return nullptr;
    }
    return w < ShortEnd && w > -ShortEnd ? constantNode(w, 1) : nullptr;
  }
  __int128 a = X->n, b = X->d, c = Y->n, d = Y->d, n, m;
  switch (op) {
  case '+': n = a * d + c * b, m = b * d; break;
  case '-': n = a * d - c * b, m = b * d; break;
  case '*': n = a * c, m = b * d; break;
  case '/': n = c < 0 ? -a * d : a * d, m = c < 0 ? -b * c : b * c; break;
  case '~': n = -a, m = b; break;
  case '|': n = a < 0 ? -a : a, m = b; break;
  default: return nullptr;
  }
  constexpr __int128 Wide = (__int128)1 << 63;
  if ((!n && (X->d != 1 || Y->d != 1)) || n >= Wide || n <= -Wide || m >= Wide) { // a long one could be short after the division, but seldom is
    return nullptr;
  }
  int64_t g = std::gcd((int64_t)n, (int64_t)m);
  n = (int64_t)n / g;
  m = (int64_t)m / g;
  return n < ShortEnd && n > -ShortEnd && m < ShortEnd ? constantNode((int64_t)n, (int64_t)m) : nullptr;
}

// The first ball of a node with this operation. Nothing is reported: who asks for the number finds the error, if there is one
static void makeFirst(Node *N, char op) {
  Ball64 x, y, z;
  if (!op || N->careful() || op == 'i' || op == 'q' || (N->arity() >= 1 && !N->firstOf(0, x)) || (N->arity() == 2 && !N->firstOf(1, y))) {
    return;
  }
  bool there = false;
  switch (op) {
  case '+': there = ball64::add(x, y, false, z); break;
  case '-': there = ball64::add(x, y, true, z); break;
  case '*': there = ball64::multiply(x, y, z); break;
  case '/': there = ball64::divide(x, y, z); break;
  case '~': there = true, z = x, z.neg = !x.neg && x.m; break;
  case '|': there = true, z = x, z.neg = false; break;
  case '<': there = ball64::smaller(x, y, z); break;
  case '>': there = ball64::larger(x, y, z); break;
  case 'v': there = ball64::root(x, z); break;
  case 'e': case 'l': case 's': case 'c': case 'a': there = firstFunction(op, x, z); break;
  case 'p': there = true, z = {14488038916154245684u, 2, -62, false}; break; // what precise_pi gives with 64 bits
  }
  if (there) {
    N->firstM = z.m;
    N->firstR = z.r;
    N->firstE = z.e;
    N->setFresh(Node::FIRST | (z.neg ? Node::NEGATIVE : 0));
  }
}

EDOXA_FN edoxa_node_new(edoxaTerm **a) {
  edoxaTerm *t = deref(a[0]), *arg[2] = {nullptr, nullptr};
  const bool plain = t->tag == T_STRUCT && t->cid >= 0;
  const bool inside = plain && t->arity <= 2;
  static constexpr Operation None{"", 0, 0, 0};
  const Operation &O = plain ? operationOf(t->cid, t->arity) : None;
  if (O.simple && !O.lrt) {
    edoxaTerm *x = deref(t->args()[0]), *y = O.arity == 2 ? deref(t->args()[1]) : x;
    int64_t n, d;
    Node *N = O.simple == 'i' && x->tag == T_INT          ? constantNode(x->i, 1)
              : O.simple == 'q' && shortFraction(x, n, d) ? constantNode(n, d)
              : x->tag == T_HANDLE && y->tag == T_HANDLE  ? folded(O.simple, nodeArg(x), nodeArg(y))
                                                          : nullptr;
    if (N) {
      return edoxa_unify(a[1], N->term());
    }
  }
  for (int32_t i = 0; inside && i < t->arity; ++i) {
    arg[i] = lasting(t->args()[i], t);
  }
  if (!inside) {
    arg[0] = lasting(t, t);
  }
  Node *N = newNode();
  const int32_t cid = plain ? t->cid : 0, arity = inside ? t->arity : Node::TERM;
  N->start(cid, arity, 0);
  N->arg[0] = arg[0];
  N->arg[1] = arg[1];
  int careful = O.lrt == 'c' ? 2 : O.lrt ? 1 : 0;
  operands(N, [&](edoxaTerm *x) { careful = std::max(careful, nodeArg(x)->careful()); });
  N->start(cid, arity, careful);
  packOperands(N);
  makeFirst(N, O.first ? O.first : O.simple);
  return edoxa_unify(a[1], N->term());
}

// The same, but never taken for a constant: each call gives an argument of its own (see edoxa_node_box_tells)
EDOXA_FN edoxa_node_argument(edoxaTerm **a) { return edoxa_node_new(a); }

// The operations of creal: as edoxa_node_new, without a formula. A creal is made N, for a node N
static Node *crealArg(edoxaTerm *t) {
  t = deref(t);
  if (t->tag != T_STRUCT || t->arity != 1) {
    edoxa_fatal(t->tag == T_REF ? "instantiation error: a creal is needed, but the argument is an unbound variable"
                                : "expected a creal, found " + showTerm(t));
  }
  return nodeArg(t->args()[0]);
}
static edoxaTerm *madeOf(Node *N) {
  if (N->is(Node::WRAPPED)) {
    return N->wrapped();
  }
  edoxaTerm *x[1] = {N->term()};
  return structOf(EDOXA_CTOR("made", IncomparableIndex), 1, x);
}
// Y is null for an operation with one operand; cid is its constructor in lib/creals.edoxa
static edoxaTerm *operation(char op, int32_t cid, Node *X, Node *Y) {
  // Counting, as most programs do
  if ((op == '+' || op == '-') && Y && X->isWhole() && Y->isWhole()) {
    int64_t n;
    if (!(op == '+' ? __builtin_add_overflow(X->n, Y->n, &n) : __builtin_sub_overflow(X->n, Y->n, &n)) && isSmall(n, 1)) {
      if (Node *there = smallPlace(n); isMade(there)) {
        return (edoxaTerm *)((char *)there + offsetof(Node, firstM)); // wrapped
      }
    }
  }
  Node *N = !hasOnlyFirst(op) ? folded(op, X, Y ? Y : X) : nullptr;
  if (!N) {
    N = newNode(sizeof(Node) + Node::WrapBytes);
    N->start(cid, Y ? 2 : 1, Y ? std::max(X->careful(), Y->careful()) : X->careful());
    wrap(N);
    N->wrapped()->tag = T_STRUCT;
    N->arg[0] = X->term();
    N->arg[1] = Y ? Y->term() : nullptr;
    packOperands(N);
    makeFirst(N, op);
  }
  return madeOf(N);
}
#define CREAL2(name, op, ctor, index)                                              \
  EDOXA_FN name##_n(edoxaTerm *a, edoxaTerm *b, edoxaTerm **out) {                 \
    *out = operation(op, EDOXA_CTOR(ctor, index), crealArg(a), crealArg(b));       \
    return 1;                                                                      \
  }                                                                                \
  EDOXA_FN name(edoxaTerm **a) {                                                   \
    edoxaTerm *r;                                                                  \
    return name##_n(a[0], a[1], &r) && edoxa_unify(a[2], r);                       \
  }
#define CREAL1(name, op, ctor, index)                                              \
  EDOXA_FN name##_n(edoxaTerm *a, edoxaTerm **out) {                               \
    *out = operation(op, EDOXA_CTOR(ctor, index), crealArg(a), nullptr);           \
    return 1;                                                                      \
  }                                                                                \
  EDOXA_FN name(edoxaTerm **a) {                                                   \
    edoxaTerm *r;                                                                  \
    return name##_n(a[0], &r) && edoxa_unify(a[1], r);                             \
  }
CREAL2(edoxa_creal_add, '+', "plus", 2)
CREAL2(edoxa_creal_sub, '-', "minus", 3)
CREAL2(edoxa_creal_mul, '*', "times", 4)
CREAL2(edoxa_creal_div, '/', "over", 5)
CREAL1(edoxa_creal_neg, '~', "negated", 6)
CREAL1(edoxa_creal_abs, '|', "absolute", 7)
CREAL2(edoxa_creal_min, '<', "smaller", 8)
CREAL2(edoxa_creal_max, '>', "larger", 9)
CREAL1(edoxa_creal_sqrt, 'v', "root", 10)
CREAL1(edoxa_creal_exp, 'e', "power", 11)
CREAL1(edoxa_creal_log, 'l', "logarithm", 12)
CREAL1(edoxa_creal_sin, 's', "sine", 13)
CREAL1(edoxa_creal_cos, 'c', "cosine", 14)
CREAL1(edoxa_creal_arctan, 'a', "arc", 15)
EDOXA_FN edoxa_creal_whole_n(int64_t n, edoxaTerm **out) {
  *out = madeOf(constantNode(n, 1));
  return 1;
}
EDOXA_FN edoxa_creal_whole(edoxaTerm **a) {
  edoxaTerm *r;
  return edoxa_creal_whole_n(edoxa_int_value(deref(a[0])), &r) && edoxa_unify(a[1], r);
}
#undef CREAL1
#undef CREAL2

EDOXA_FN edoxa_node_formula(edoxaTerm **a) { return edoxa_unify(a[1], nodeArg(a[0])->formula()); }

EDOXA_FN edoxa_node_careful(edoxaTerm **a) { return nodeArg(a[0])->careful() != 0; }
EDOXA_FN edoxa_node_tail_waits(edoxaTerm **a) { return tailWaits(nodeArg(a[0])); }
EDOXA_FN edoxa_node_inside(edoxaTerm **a) {
  nodeArg(a[0])->set(Node::INSIDE);
  return true;
}

// node_run N R: a new run R of the goal of N
EDOXA_FN edoxa_node_run(edoxaTerm **a) {
  Run *R = (Run *)edoxa_alloc(sizeof(Run));
  R->node = nodeArg(a[0]);
  R->part = R->node->choices();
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
      edoxa_remember(R->part);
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
  edoxaTerm *ball = N->known(bitsArg(a[1]));
  return ball && edoxa_unify(a[2], ball);
}
// node_constant N Q: N is the rational Q, and that is seen without computing
EDOXA_FN edoxa_node_constant(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  return N->arity() == Node::CONSTANT && edoxa_unify(a[1], fractionTerm(N->n, N->d));
}

// The sign of a * 2^e - b, for |a| and |b| below 2^126
static int compareShifted(__int128 a, int64_t e, __int128 b) {
  auto sign = [](__int128 x) { return x < 0 ? -1 : x > 0; };
  auto fits = [](__int128 x, int64_t k) { return ball64::length((ball64::Wide)(x < 0 ? -x : x)) + k <= 126; };
  if (e >= 0) {
    return !a || fits(a, e) ? sign((a ? a * ((__int128)1 << e) : 0) - b) : sign(a);
  }
  return !b || fits(b, -e) ? sign(a - (b ? b * ((__int128)1 << -e) : 0)) : -sign(b);
}
// shortFraction, for bounds that are nearly always short
static inline bool bound(edoxaTerm *t, int64_t &n, int64_t &d) {
  t = deref(t);
  if (t->tag == T_STRUCT && t->arity == 2 && t->args()[0]->tag == T_INT && t->args()[1]->tag == T_INT && isRat(t)) {
    n = t->args()[0]->i;
    d = t->args()[1]->i;
    return n < ShortEnd && n > -ShortEnd && d < ShortEnd;
  }
  return shortFraction(t, n, d);
}
// The same with less than 2^30 above and below
static inline bool tinyBound(edoxaTerm *t, int64_t &n, int64_t &d) {
  t = deref(t);
  if (!isRat(t)) {
    return false;
  }
  const edoxaTerm *a = t->args()[0], *b = t->args()[1];
  n = a->i;
  d = b->i;
  return a->tag == T_INT && b->tag == T_INT && (uint64_t)(n + Node::Middle) < 2 * (uint64_t)Node::Middle && d < Node::Middle; // d > 0
}
// What a constant, or the first ball, says to rtest n/d m/c: 1 that N < m/c, 2 that N > n/d, 3 both, 0 neither
static int tells(Node *N, int64_t n, int64_t d, int64_t m, int64_t c) {
  if (N->arity() == Node::CONSTANT) {
    return ((__int128)N->n * c < (__int128)m * N->d ? 1 : 0) + ((__int128)N->n * d > (__int128)n * N->d ? 2 : 0);
  }
  if (Ball64 b; N->first(b)) {
    const __int128 M = b.neg ? -(__int128)b.m : (__int128)b.m;
    return (compareShifted((M + b.r) * c, b.e, m) < 0 ? 1 : 0) + (compareShifted((M - b.r) * d, b.e, n) > 0 ? 2 : 0);
  }
  return 0;
}
// creal_tells L R X A: this, for a creal. Fails if it says nothing, if L or R is a long fraction, or if not L < R
EDOXA_FN edoxa_creal_tells_n(edoxaTerm *l, edoxaTerm *r, edoxaTerm *x, int64_t *A) {
  int64_t n, d, m, c;
  if (const Node *N = smallNode(deref(x)); N && tinyBound(l, n, d) && tinyBound(r, m, c)) { // counting: no product has more than 63 bits
    *A = n * c < m * d ? (N->n * c < m ? 1 : 0) + (N->n * d > n ? 2 : 0) : 0;
    return *A != 0;
  }
  if (!bound(l, n, d) || !bound(r, m, c) || (__int128)n * c >= (__int128)m * d) {
    return 0;
  }
  *A = tells(crealArg(x), n, d, m, c);
  return *A != 0;
}
// The same for the test as a condition, where left counts if both are right: 1 left, 2 right, 0 if only a run can tell. Compiled code asks this
// first (quickTest in codegen.cc)
EDOXA_FN edoxa_creal_side(edoxaTerm *l, edoxaTerm *r, edoxaTerm *x) {
  int64_t A;
  return !edoxa_creal_tells_n(l, r, x, &A) ? 0 : A & 1 ? 1 : 2;
}
EDOXA_FN edoxa_creal_tells(edoxaTerm **a) {
  int64_t A;
  return edoxa_creal_tells_n(a[0], a[1], a[2], &A) && edoxa_unify(a[3], edoxa_int(A));
}
// node_tells L R N A: the same for a node, and for any L and R (proofs/tells.edoxa)
EDOXA_FN edoxa_node_tells(edoxaTerm **a) {
  int64_t n, d, m, c;
  if (!shortFraction(deref(a[0]), n, d) || !shortFraction(deref(a[1]), m, c)) {
    return 0;
  }
  const int A = tells(nodeArg(a[2]), n, d, m, c);
  return A && edoxa_unify(a[3], edoxa_int(A));
}

// ---- a function on all numbers of a piece ------------------------------------
//
// Var is a node with the formula argument, which has no value: the argument of a function that has been applied to it. A walk computes what
// all nodes are for all numbers Var of a piece (box.h). There may be several such nodes, each with its own piece. Then a node has a slope
// for each of them, all from the same place m: F x - F m is the sum of the s (x - m). The rules are those for one, slope by slope, for in
// each rule F x - F m is the same sum of multiples of what the operands have
namespace {
// What depends on the kind of the ends. Less than 128 bits: 64
box::Box boxOf(edoxaTerm *t, const box::End &) { return box::ofBall(shortBallOf(t)); } // of a rational or a ball
box::LongBox boxOf(edoxaTerm *t, const box::LongEnd &) { return box::longBoxOf(t); }
box::Box fractionBox(int64_t n, int64_t d, const box::End &) {
  Ball64 b;
  ball64::fraction(n, d, b);
  return box::ofBall(b);
}
box::LongBox fractionBox(int64_t n, int64_t d, const box::LongEnd &) { return box::longFraction(n, d); }
bool firstBox(Node *N, box::Box &z) {
  Ball64 b;
  if (!N->first(b)) {
    return false;
  }
  z = box::ofBall(b);
  return true;
}
bool firstBox(Node *N, box::LongBox &z) { // only if it is exact
  Ball64 b;
  if (N->arity() == Node::CONSTANT) {
    z = box::longFraction(N->n, N->d);
    return true;
  }
  if (!N->first(b) || b.r) {
    return false;
  }
  const box::LongEnd x{mag::ofLimb(b.m), b.m ? b.e : 0, b.neg};
  z = {x, x};
  return true;
}
bool isNear(edoxaTerm *, const box::End &) { return true; }
bool isNear(edoxaTerm *ball, const box::LongEnd &) { return ballErrorBits(ball) <= -box::LongBits; }

template <class E> struct BoxWalk {
  using Box = box::BoxOf<E>;
  using Slope = box::Slope<E>;
  std::vector<Node *> vars;
  Node *missing = nullptr; // a number that has to be computed first
  int64_t most = -1;       // of several arguments: the one whose piece makes Root most uncertain, if the slopes tell
  bool slopes;             // also those, and the values in the place m
  std::unordered_map<Node *, Slope> known;
  std::vector<Node *> order;                         // those with a slope, operands first
  std::unordered_map<Node *, std::optional<Box>> turned; // see box::slopeOf
  std::unordered_map<Node *, std::vector<Box>> more; // the slopes for the second argument and those after it; none for a number that is fixed

  // One argument, in [A, B], and m is any place of it too. So the slopes hold for each two places, as a derivative would
  BoxWalk(Node *V, edoxaTerm *A, edoxaTerm *B) : vars{V}, slopes(true) {
    known.reserve(128);
    const E one = box::power(0, E{});
    const Box all{boxOf(A, E{}).lo, boxOf(B, E{}).hi};
    known[V] = {all, all, {one, one}, false, true};
  }
  // A list of terms span V A B. m is in the middle of all pieces
  BoxWalk(edoxaTerm *spans, bool withSlopes) : slopes(withSlopes) {
    known.reserve(128);
    const E one = box::power(0, E{}), half = box::power(-1, E{});
    for (edoxaTerm *t = deref(spans); t->arity == 2; t = deref(t->args()[1])) {
      edoxaTerm *const s = deref(t->args()[0]);
      Node *const V = nodeArg(deref(s->args()[0]));
      const Box A = boxOf(deref(s->args()[1]), E{}), B = boxOf(deref(s->args()[2]), E{});
      const Box unit = vars.empty() ? Box{one, one} : Box{};
      known[V] = {{A.lo, B.hi}, slopes ? box::multiply(box::add(A, B), Box{half, half}) : Box{}, unit, false, slopes};
      vars.push_back(V);
    }
    if (slopes && vars.size() > 1) {
      for (size_t i = 0; i < vars.size(); i++) {
        std::vector<Box> &m = more[vars[i]];
        m.resize(vars.size() - 1);
        if (i) {
          m[i - 1] = {one, one};
        }
      }
    }
  }
  // The box of a number without Var
  bool number(Node *N, Box &z) {
    if (firstBox(N, z)) {
      return true;
    }
    if (Known *K = N->proven(); K && isNear(K->ball(), E{})) {
      z = boxOf(K->ball(), E{});
      return true;
    }
    missing = N;
    return false;
  }
  static bool isWalked(Node *N) { // computed here from its operands. What has a first ball does not depend on Var
    const Operation &O = N->operation();
    Ball64 b;
    return O.arity > 0 && !N->lrt() && O.simple != 'i' && O.simple != 'q' && !N->first(b);
  }
  Slope operand(Node *N, int32_t i) {
    return N->isPacked(i) ? box::fixedAt(fractionBox(N->packedN(i), N->packedD(i), E{})) : known.find(nodeArg(N->at(i)))->second;
  }
  static bool value(char op, bool same, const Box &x, const Box &y, Box &z) {
    switch (op) {
    case '~': z = box::minus(x); return true;
    case '|': z = box::absolute(x); return true;
    case 'v': case 'e': case 'l': case 's': case 'c': case 'a': return box::function(op, x, z);
    case '+': z = box::add(x, y); return true;
    case '-': z = box::add(x, box::minus(y)); return true;
    case '*': z = same ? box::square(x) : box::multiply(x, y); return true;
    case '/': return box::divide(x, y, z);
    case '<': z = box::smaller(x, y); return true;
    case '>': z = box::larger(x, y); return true;
    }
    edoxa_fatal("no operation of boxes");
  }
  // The slope of the operand i for an argument after the first one
  Slope withSlope(Slope x, Node *N, int32_t i, size_t argument) {
    x.s = Box{};
    if (!x.fixed) {
      x.s = more.find(nodeArg(N->at(i)))->second[argument];
    }
    return x;
  }
  bool compute(Node *N, Slope &z) {
    const Operation &O = N->operation();
    const char op = O.simple ? O.simple : O.first;
    const bool two = O.arity > 1, same = two && !N->isPacked(0) && !N->isPacked(1) && N->at(0) == N->at(1);
    const Slope x = operand(N, 0), y = two && !same ? operand(N, 1) : x;
    if (!value(op, same, x.v, y.v, z.v) || !box::fits(z.v)) {
      return false;
    }
    z.fixed = x.fixed && y.fixed;
    z.known = slopes;
    if (slopes) {
      if (z.fixed) {
        z.c = z.v;
      } else {
        if (!value(op, same, x.c, y.c, z.c) || !box::fits(z.c)) {
          z.c = z.v; // m is a number of the piece too
        }
        order.push_back(N);
        slopeAt(N, op, same, x, y, z);
      }
    }
    return true;
  }
  // z.s and those of the further arguments
  void slopeAt(Node *N, char op, bool same, const Slope &x, const Slope &y, Slope &z) {
    const bool two = N->operation().arity > 1;
    std::optional<Box> *const t = op == 's' || op == 'c' ? &turned[N] : nullptr;
    z.known = x.known && y.known && box::slopeOf(op, same, x, y, z, z.s, t) && box::fits(z.s);
    if (vars.size() > 1 && z.known) {
      std::vector<Box> all(vars.size() - 1);
      for (size_t i = 0; i < all.size() && z.known; i++) {
        const Slope xi = withSlope(x, N, 0, i), yi = two && !same ? withSlope(y, N, 1, i) : xi;
        z.known = box::slopeOf(op, same, xi, yi, z, all[i], t) && box::fits(all[i]);
      }
      if (z.known) {
        more[N] = std::move(all);
      }
    }
  }
  // After run: m is any place of the pieces from now on, so that the slopes hold for each two places. The values stay
  Slope anywhere(Node *Root) {
    for (Node *V : vars) {
      known[V].c = known[V].v;
    }
    for (Node *N : order) {
      const Operation &O = N->operation();
      const bool two = O.arity > 1, same = two && !N->isPacked(0) && !N->isPacked(1) && N->at(0) == N->at(1);
      Slope &z = known[N];
      z.c = z.v;
      const Slope x = operand(N, 0), y = two && !same ? operand(N, 1) : x;
      slopeAt(N, O.simple ? O.simple : O.first, same, x, y, z);
    }
    return known[Root];
  }
  // False if an operation says nothing, or if a number is missing
  bool run(Node *Root, Slope &z) {
    std::vector<Node *> stack{Root};
    while (!stack.empty()) {
      Node *N = stack.back();
      if (known.count(N)) {
        stack.pop_back();
        continue;
      }
      if (!isWalked(N)) {
        Box y;
        if (!number(N, y)) {
          return false;
        }
        known[N] = box::fixedAt(y);
        continue;
      }
      const size_t before = stack.size();
      operands(N, [&](edoxaTerm *x) {
        if (!known.count(nodeArg(x))) {
          stack.push_back(nodeArg(x));
        }
      });
      if (stack.size() == before) {
        Slope y;
        if (!compute(N, y)) {
          return false;
        }
        known[N] = std::move(y);
      }
    }
    z = known[Root];
    if (vars.size() < 2) {
      box::narrow(z, known[vars[0]]);
    } else if (!z.fixed && z.known) {
      Box sum = z.c;
      E widest{};
      for (size_t i = 0; i < vars.size(); i++) {
        const Slope &x = known[vars[i]];
        const Box part = box::multiply(i ? more[Root][i - 1] : z.s, box::add(x.v, box::minus(x.c)));
        const E width = box::add(part.hi, box::minus(part.lo), true);
        if (box::compare(width, widest) > 0) {
          widest = width;
          most = (int64_t)i;
        }
        sum = box::add(sum, part);
      }
      z.v = box::common(z.v, sum);
    }
    return true;
  }
};

// Sets the number of bits of the long ends. True if they are needed
bool isLong(edoxaTerm *bits) {
  const int64_t p = edoxa_int_value(deref(bits));
  box::LongBits = p;
  return p > 64;
}
// As box_tells below; or as box_answers
template <class E> int64_t boxTells(edoxaTerm **a, bool slopes, Node *&missing, int64_t &most, bool answers) {
  BoxWalk<E> W(a[1], slopes);
  box::Slope<E> z;
  if (!W.run(nodeArg(a[0]), z)) {
    missing = W.missing;
    return missing ? 5 : 4;
  }
  most = W.most;
  const box::BoxOf<E> L = boxOf(a[2], E{}), R = boxOf(a[3], E{});
  const int64_t code = (box::compare(z.v.hi, R.lo) < 0 ? 1 : 0) + (box::compare(z.v.lo, L.hi) > 0 ? 2 : 0);
  return !answers || code == 0 || code == 3            ? code
         : code == 1 && box::compare(z.v.hi, L.lo) > 0 ? 6
         : code == 2 && box::compare(z.v.lo, R.hi) < 0 ? 7
                                                       : code;
}
int32_t tellsWith(edoxaTerm **a, bool answers) {
  const bool far = isLong(a[4]);
  Node *missing = nullptr;
  int64_t most = -1, code = 0;
  for (const bool slopes : {false, true}) {
    if (code == 0 || code > 5) {
      code = far ? boxTells<box::LongEnd>(a, slopes, missing, most, answers) : boxTells<box::End>(a, slopes, missing, most, answers);
    }
  }
  return edoxa_unify(a[5], edoxa_int(code)) && edoxa_unify(a[6], (missing ? missing : nodeArg(a[0]))->term()) &&
         (answers || edoxa_unify(a[7], edoxa_int(most)));
}
template <class E> edoxaTerm *rationalEnd(const E &x) {
  if constexpr (std::is_same_v<E, box::End>) {
    return box::rationalOf({mag::ofLimb(x.m), x.e, x.neg});
  } else {
    return box::rationalOf(x);
  }
}
constexpr int64_t MostRational = 1 << 20; // the exponent of an end that is given as a rational
// The slopes of Root: bit 2 i: for the argument i it is nowhere below 0; bit 2 i + 1: nowhere above
template <class E> int64_t sidesOf(BoxWalk<E> &W, Node *Root, const box::Slope<E> &z) {
  int64_t sides = 0;
  for (size_t i = 0; !z.fixed && z.known && i < W.vars.size() && i < 31; i++) {
    const box::BoxOf<E> &s = i ? W.more[Root][i - 1] : z.s;
    sides |= (int64_t)(box::sign(s.lo) >= 0 ? 1 : box::sign(s.hi) <= 0 ? 2 : 0) << (2 * i);
  }
  return sides;
}
template <class E> bool boxLeast(edoxaTerm **a) {
  Node *const Root = nodeArg(a[0]);
  BoxWalk<E> W(a[1], true);
  box::Slope<E> z;
  int64_t code = 0;
  if (!W.run(Root, z)) {
    code = W.missing ? 5 : 4;
  } else {
    for (const E &x : {z.v.lo, z.c.hi}) {
      code = std::abs(x.e) > MostRational ? 4 : code;
    }
  }
  if (code) {
    edoxaTerm *const zero = fractionTerm(0, 1);
    return edoxa_unify(a[3], edoxa_int(code)) && edoxa_unify(a[4], zero) && edoxa_unify(a[5], zero) && edoxa_unify(a[6], zero) && edoxa_unify(a[7], edoxa_int(0)) &&
           edoxa_unify(a[8], edoxa_int(-1)) && edoxa_unify(a[9], (W.missing ? W.missing : Root)->term());
  }
  const E width = box::add(z.c.hi, box::minus(z.c.lo), true);
  int64_t sides = sidesOf(W, Root, z);
  if (sides) { // those for each two places are wider: so only then
    sides = sidesOf(W, Root, W.anywhere(Root));
  }
  return edoxa_unify(a[3], edoxa_int(0)) && edoxa_unify(a[4], rationalEnd(z.v.lo)) && edoxa_unify(a[5], rationalEnd(z.c.hi)) &&
         edoxa_unify(a[6], std::abs(width.e) > MostRational ? fractionTerm(width.e < 0 ? 0 : ShortEnd - 1, 1) : rationalEnd(width)) &&
         edoxa_unify(a[7], edoxa_int(sides)) && edoxa_unify(a[8], edoxa_int(W.most)) && edoxa_unify(a[9], Root->term());
}
// 1 Root rises from A to B, 2 it falls, 0 not known, 4 and 5 as in box_tells
template <class E> int64_t boxWay(edoxaTerm **a, Node *&missing) {
  BoxWalk<E> W(nodeArg(a[1]), a[2], a[3]);
  box::Slope<E> z;
  if (!W.run(nodeArg(a[0]), z)) {
    missing = W.missing;
    return missing ? 5 : 4;
  }
  return z.fixed || !z.known ? 0 : box::sign(z.s.lo) > 0 ? 1 : box::sign(z.s.hi) < 0 ? 2 : 0;
}
} // namespace
// box_tells Root Spans L R Bits Code N W: what is known of Root for all numbers V in [A, B], for each span V A B of the list: 1 Root < R, 2 Root > L, 3 both,
// 0 neither, 4 an operation says nothing there. Or 5: first the number N, in which no V occurs, or not so that it can be seen, has to be asked for with
// 2^-Bits. The slopes are only tried if the values alone do not tell. W: of several spans the one to be cut in two, counted from 0; or -1, not known
EDOXA_FN edoxa_node_box_tells(edoxaTerm **a) { return tellsWith(a, false); }
// box_answers: the same for rtest L R Root, without W. 1 and 2: this answer is right for all Var, and the other one for none. 3: both are right for all. 6: 1 is right for
// all, and the other one may be for some; 7: the same with 2. 0, 4 and 5 as above
EDOXA_FN edoxa_node_box_answers(edoxaTerm **a) { return tellsWith(a, true); }
// box_least Root Spans Bits Code Lo Hi W Sides Cut N: Code 0: Root >= Lo on the whole box, and Root =< Hi in its middle; W is how far Lo and Hi would be apart
// for the middle alone. Sides: bit 2 i is set if Root nowhere falls when only the argument i grows, wherever the others are; bit 2 i + 1: if it nowhere
// rises. Cut: as W of box_tells. Or 4 or 5 as above
EDOXA_FN edoxa_node_box_least(edoxaTerm **a) { return isLong(a[2]) ? boxLeast<box::LongEnd>(a) : boxLeast<box::End>(a); }

// box_way Root Var A B Bits Code N: Code 1: for all x < y in [A, B] the number for Var = x is below the one for y; 2: above it; 0: not known. Or 4 or 5 as above
EDOXA_FN edoxa_node_box_way(edoxaTerm **a) {
  Node *missing = nullptr;
  const int64_t code = isLong(a[4]) ? boxWay<box::LongEnd>(a, missing) : boxWay<box::End>(a, missing);
  return edoxa_unify(a[5], edoxa_int(code)) && edoxa_unify(a[6], (missing ? missing : nodeArg(a[0]))->term());
}

// ball was computed for N with so many bits, and contains no variable, bound or not. One with more bits stays
static void keep(Node *N, int64_t bits, edoxaTerm *ball) {
  std::atomic<Known *> &slot = N->slot(bits);
  Known *old = slot.load(std::memory_order_acquire);
  if (N->isKnown(bits)) { // so also a point in a trial
    return;
  }
  Known *K = newKnown(bits, ball);
  while (!slot.compare_exchange_weak(old, K, std::memory_order_acq_rel)) {
    if (bits > 0 && old && old->bits() >= bits) {
      return;
    }
  }
  edoxa_remember(&slot);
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
// node_advance Ns Ps P B L Rest X: computes the first ones of Ns, which come from node_asked, as compute_one of
// lib/precise_reals.edoxa does it, up to the first one that is not simple or whose operands somebody has emptied. Rest: that one and all
// after it, with their numbers of bits, and X is L; or X is the ball of the last one. Each is asked for with its number in Ps, and
// the last one with P; the run has B bits. L is any ball. Now and then it stops for other processes
EDOXA_FN edoxa_node_advance(edoxaTerm **a) {
  edoxaTerm *nodes = deref(a[0]), *asked = deref(a[1]), *last = deref(a[4]);
  const int64_t all = bitsArg(a[2]), run = bitsArg(a[3]);
  for (int n = 0; n < 1000 && nodes->tag == T_STRUCT && nodes->arity == 2; ++n) {
    Node *N = nodeArg(nodes->args()[0]);
    int64_t P = edoxa_int_value(deref(asked->args()[0]));
    if (!N->simple()) {
      break;
    }
    int64_t bits = P > all && P + 16 > run ? P + 16 : run; // graph_bits
    edoxaTerm *x = N->arity() == Node::CONSTANT ? nullptr : N->isPacked(0) ? N->term() : N->at(0), *y = nullptr, *ball;
    if (!x) {
      ball = ballOfFraction(N->n, N->d, bits, last);
      keep(N, N->d == 1 ? Exact : worth(ball, P, bits), ball);
    } else if (N->simple() == 'm' || N->simple() == 't') {
      if (P < 0 || (N->simple() == 't' && tailWaits(N))) {
        break;
      }
      const bool m = N->simple() == 'm'; // mapped K H M X, tailed K Ab X H M
      int64_t Q = P + edoxa_int_value(x);
      edoxaTerm *known = nodeArg(N->at(m ? 3 : 2))->known(Q);
      ball = known ? ballImage(N->at(m ? 1 : 3), N->at(m ? 2 : 4), known, std::max(bits, Q + 16), !m) : nullptr;
      if (!ball) {
        break;
      }
      keep(N, worth(ball, P, bits), ball);
    } else if (N->simple() == 'i') {
      ball = ballOperation('i', x, nullptr, bits, last);
      keep(N, Exact, ball);
    } else {
      if (N->simple() != 'q') {
        auto operand = [&](int32_t i) {
          return N->isPacked(i) ? ballOfFraction(N->packedN(i), N->packedD(i), bits, last) : nodeArg(N->at(i))->known(P);
        };
        x = operand(0);
        y = N->arity() == 2 ? operand(1) : x;
        if (!x || !y) {
          break;
        }
      }
      ball = ballOperation(N->simple(), x, y, bits, last);
      keep(N, worth(ball, P, bits), ball);
    }
    last = ball;
    nodes = deref(nodes->args()[1]);
    asked = deref(asked->args()[1]);
  }
  return edoxa_unify(a[5], nodes) && edoxa_unify(a[6], asked) && edoxa_unify(a[7], last);
}

EDOXA_FN edoxa_node_bits(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  Known *K = N->proven();
  return edoxa_unify(a[1], edoxa_int(K ? K->bits() : N->isKnown(Node::FirstBits) ? Node::FirstBits : 0));
}

// ---- runs ----
// What a run with P bits has to compute for a node without constructs of LRT in it: each node after its operands. The balls are the run's
// own, each in a place that is free again after the last node that needs it. So a long computation holds only the balls it still needs,
// and no other process can take one away. In the slots are only the ball of the node asked for, and those of nodes that somebody has
// asked for before; and for a moment the operands of a node that Edoxa computes. PLAN.md, "Smaller and faster creal", step 4
namespace {

// How far the last two runs of a request came before they stopped, if they did
struct Watch {
  int64_t bitsBefore, atBefore, bits, at, count;
};

struct Plan {
  Node *root;        // on it hang all the others
  Node **order;      // no pointers for the collector
  uint32_t *places;  // of two operands for each: INLINE, or the number of the place, and LAST if nobody needs it after that
  uint64_t **balls;  // see rawOperation. A free place keeps its words, for the next ball
  uint32_t *free;    // a stack of places
  edoxaTerm *result; // the ball of root, at the end
  Watch *watch;      // or null
  uint64_t *rooms[2]; // for the balls of packed fractions
  uint32_t count, at, top;
  uint8_t lent;      // operands whose balls are in their slots only for the node that is computed now
  static constexpr uint32_t LAST = 1u << 31, INLINE = LAST - 1; // INLINE: a whole number or a packed constant, whose ball is made when it is needed
};

// Who makes a plan numbers the nodes in Node::mark, which is 0 else. One at a time does so, and allocates nothing in the heap meanwhile, so
// it never waits for a collection
std::mutex Planning;

Plan *planArg(edoxaTerm *t) {
  t = deref(t);
  if (t->tag != T_HANDLE || t->ctor() != HD_PLAN) {
    edoxa_fatal("expected a run, found " + showTerm(t));
  }
  return (Plan *)const_cast<char *>(t->cname);
}

// The operands that are nodes, with their places in the formula, as operands does, but no store of an rcons: such a node is not computed here
template <class F> void numbers(Node *N, F each) {
  int32_t k = N->isPacked(0);
  operands(N, [&](edoxaTerm *x) { each(k++, nodeArg(x)); });
  if (k > 2) {
    edoxa_fatal("a number with more than two operands");
  }
}

} // namespace

// node_plan N P R: a new run R with P bits for N
EDOXA_FN edoxa_node_plan(edoxaTerm **a) {
  Node *Root = nodeArg(a[0]);
  const int64_t bits = bitsArg(a[1]);
  std::vector<Node *> order, known;
  std::vector<uint32_t> places, spare;
  uint64_t **balls = nullptr;
  uint32_t used = 0;
  for (bool again = true; again;) {
    again = false;
    order.clear();
    known.clear();
    places.clear();
    spare.clear();
    // One walk over the graph, which is slow in memory: it writes down the operands of each node by their numbers, and the rest needs only these.
    // The mark of a node: WAY, or its number in the order or among the known ones, times two, and KNOWN
    constexpr uint32_t WAY = 1, KNOWN = 1, FirstMark = 2;
    {
      std::lock_guard<std::mutex> L(Planning);
      constexpr uintptr_t READY = 1; // its operands are in the order already
      std::vector<uintptr_t> stack{(uintptr_t)Root};
      while (!stack.empty()) {
        Node *N = (Node *)(stack.back() & ~READY);
        if (!(stack.back() & READY) && N->mark) { // it was put on the stack twice
          stack.pop_back();
          continue;
        }
        const bool ready = stack.back() & READY;
        const size_t before = stack.size();
        uint32_t from[2] = {Plan::INLINE, Plan::INLINE};
        stack.back() |= READY;
        N->mark = N->mark ? N->mark : WAY;
        numbers(N, [&](int32_t k, Node *X) {
          if (X->isWhole()) {
            return;
          }
          if (!X->mark) { // also if N is ready, but another process has just proven an rcons
            if (!X->isKnown(bits)) {
              stack.push_back((uintptr_t)X);
              return;
            }
            X->mark = FirstMark + 2 * (uint32_t)known.size() + KNOWN;
            known.push_back(X);
          }
          from[k] = X->mark;
        });
        if (ready && stack.size() == before) {
          N->mark = FirstMark + 2 * (uint32_t)order.size();
          order.push_back(N);
          places.push_back(from[0]);
          places.push_back(from[1]);
          stack.pop_back();
        }
        if (order.size() + known.size() >= Plan::INLINE / 4) {
          edoxa_fatal("a number has too many operations");
        }
      }
      for (Node *N : order) {
        N->mark = 0;
      }
      for (Node *N : known) {
        N->mark = 0;
      }
    } // the stack goes too: in a long run each of these lists takes megabytes
    // From the end on, the first one that uses a node is the last one in the run
    const uint32_t knowns = (uint32_t)known.size();
    std::vector<uint32_t> placeOf(knowns + order.size(), Plan::LAST); // first the known ones; LAST: nobody has used it yet
    for (size_t i = order.size(); i-- > 0;) {
      for (size_t k = 0; k < 2; ++k) {
        if (uint32_t &p = places[2 * i + k]; p != Plan::INLINE) {
          const uint32_t x = (p - FirstMark) / 2 + (p & KNOWN ? 0 : knowns);
          p = x | placeOf[x];
          placeOf[x] = 0;
        }
      }
    }
    // Now the places, in the same way as node_go takes and frees them
    for (used = 0; used < knowns; ++used) {
      placeOf[used] = used;
    }
    for (size_t i = 0; i < order.size(); ++i) {
      for (size_t k = 0; k < 2; ++k) {
        if (uint32_t &p = places[2 * i + k]; p != Plan::INLINE) {
          const uint32_t last = p & Plan::LAST;
          p = placeOf[p & ~Plan::LAST];
          if (last) {
            spare.push_back(p);
          }
          p |= last;
        }
      }
      uint32_t place = used;
      if (spare.empty()) {
        ++used;
      } else {
        place = spare.back();
        spare.pop_back();
      }
      placeOf[knowns + i] = place;
    }
    balls = (uint64_t **)edoxa_alloc(sizeof(uint64_t *) * std::max<uint32_t>(used, 1)); // all zero
    for (size_t i = 0; i < known.size(); ++i) {
      if (edoxaTerm *ball = known[i]->known(bits)) {
        balls[i] = rawOfBall(ball, nullptr);
      } else { // another process has emptied it just now
        again = true;
      }
    }
  }
  Plan *R = (Plan *)heapAlloc(H_PTRS, sizeof(Plan));
  memset((void *)R, 0, sizeof(Plan));
  edoxaTerm *handle = newHandle(HD_PLAN, 0, R);
  R->root = Root;
  R->count = (uint32_t)order.size();
  R->balls = balls;
  R->free = (uint32_t *)heapAlloc(H_DATA, sizeof(uint32_t) * std::max<uint32_t>(used, 1));
  // the places that have never been used come first, from the lowest on
  R->top = 0;
  for (uint32_t p = used; p-- > known.size();) {
    R->free[R->top++] = p;
  }
  R->order = (Node **)heapAlloc(H_DATA, sizeof(Node *) * order.size());
  std::copy(order.begin(), order.end(), R->order);
  std::vector<Node *>().swap(order);
  R->places = (uint32_t *)heapAlloc(H_DATA, sizeof(uint32_t) * places.size());
  std::copy(places.begin(), places.end(), R->places);
  std::vector<uint32_t>().swap(places);
  return edoxa_unify(a[2], handle);
}

static Watch *watchArg(edoxaTerm *t) {
  t = deref(t);
  if (t->tag != T_HANDLE || t->ctor() != HD_WATCH) {
    edoxa_fatal("expected what is known of the runs, found " + showTerm(t));
  }
  return (Watch *)const_cast<char *>(t->cname);
}
// node_new_watch 0 W
EDOXA_FN edoxa_node_new_watch(edoxaTerm **a) {
  Watch *W = (Watch *)heapAlloc(H_DATA, sizeof(Watch));
  *W = {};
  return edoxa_unify(a[1], newHandle(HD_WATCH, 0, W));
}
// node_watch R W P: the run R, with P bits, writes into W how far it is. A trial does not, for it has other numbers
EDOXA_FN edoxa_node_watch(edoxaTerm **a) {
  Plan *R = planArg(a[0]);
  Watch *W = watchArg(a[1]);
  if (int64_t P = bitsArg(a[2]); P > 0) {
    *W = {W->bits, W->at, P, 0, R->count};
    R->watch = W;
    edoxa_remember(&R->watch);
  }
  return 1;
}
// node_hint W P T Q: after a run with P bits that stopped, Q bits may do for an error of 2^T. In a long loop each step costs about as many
// bits as the one before, so the steps that the last bits have won tell what the rest takes; and a few to spare. As the steps may
// differ, no more than 8 P. Or 0: it cannot be said
EDOXA_FN edoxa_node_hint(edoxaTerm **a) {
  const Watch W = *watchArg(a[0]);
  const int64_t P = bitsArg(a[1]), T = edoxa_int_value(deref(a[2])), won = W.at - W.atBefore, more = W.bits - W.bitsBefore;
  int64_t Q = 0;
  if (W.bits == P && W.bitsBefore > 0 && more > 0 && won >= 8) {
    const double all = (double)P + (double)(W.count - W.at) * (double)more / (double)won;
    Q = (int64_t)std::min(all * 1.0625 + 16 + (double)std::max<int64_t>(0, -T), 8.0 * (double)P);
  }
  return edoxa_unify(a[3], edoxa_int(Q));
}

// The places of the last operands of the node that is computed now are free again. Then a place for its own ball
static uint64_t *&ownPlace(Plan *R) {
  const uint32_t *places = R->places + 2 * R->at;
  for (int k = 0; k < 2; ++k) {
    if (places[k] != Plan::INLINE && (places[k] & Plan::LAST)) {
      R->free[R->top++] = places[k] & ~Plan::LAST;
    }
  }
  return R->balls[R->free[--R->top]];
}
// The ball is needed as a term too, if it is what the run is for, or belongs to a number that somebody has asked for
static bool isKept(const Plan *R) { return R->order[R->at] == R->root || R->order[R->at]->is(Node::ASKED); }
static void keepBall(Plan *R, edoxaTerm *ball, int64_t good) {
  Node *N = R->order[R->at];
  if (N == R->root) {
    R->result = ball;
  }
  keep(N, good, ball);
}

// Most runs have no more than 120 bits, and compute with machine numbers (ball128.h) as long as all fits
static bool shortBall(const BallArg &a, int64_t bits, Ball128 &b) {
  if (!a.words) {
    if (a.d != 1) {
      return ball128::fraction(a.whole, a.d, bits, b);
    }
    b = ball128::whole(a.whole);
    return true;
  }
  const uint64_t *w = a.words, *m = w + RawHead;
  const size_t n = w[3];
  const uint64_t r = w[4] ? m[n] : 0;
  const int64_t e = (int64_t)w[1];
  if (n > 2 || w[4] > 1 || r >> 32 || e > ball128::MostExponent || e < -ball128::MostExponent) {
    return false;
  }
  b = {(unsigned __int128)(n > 1 ? m[1] : 0) << 64 | (n ? m[0] : 0), (uint32_t)r, e, w[2] != 0};
  return !(b.m >> ball128::MostBits);
}
// The same words as pack of bigint.cc
static void storeBall(const Ball128 &b, uint64_t *&room) {
  constexpr size_t Limbs = 3;
  if (!room || room[0] < Limbs) {
    room = (uint64_t *)heapAlloc(H_DATA, (RawHead + Limbs) * sizeof(uint64_t));
    room[0] = Limbs;
  }
  const uint64_t low = (uint64_t)b.m, high = (uint64_t)(b.m >> 64);
  const size_t n = high ? 2 : low ? 1 : 0;
  room[1] = (uint64_t)b.e;
  room[2] = b.neg;
  room[3] = n;
  room[4] = b.r != 0;
  room[RawHead] = low;
  room[RawHead + 1] = high;
  if (b.r) {
    room[RawHead + n] = b.r;
  }
}
static bool shortOperation(char op, const BallArg *a, int64_t bits, Ball128 &z) {
  Ball128 x, y;
  if (!shortBall(a[0], bits, x) || (op != 'v' && op != '~' && op != '|' && !isFunction(op) && !shortBall(a[1], bits, y))) {
    return false;
  }
  switch (op) {
  case '+': return ball128::add(x, y, false, bits, z);
  case '-': return ball128::add(x, y, true, bits, z);
  case '*': return ball128::multiply(x, y, bits, z);
  case '/': return ball128::divide(x, y, bits, z);
  case '<': return ball128::smaller(x, y, bits, z);
  case '>': return ball128::larger(x, y, bits, z);
  case 'v': return ball128::root(x, bits, z);
  case 'e': case 'l': case 's': case 'c': case 'a': return shortFunction(op, x, bits, z);
  }
  return false;
}

// node_go R P B S: goes on with the run R, for P bits by a run that has B. S: 0 all is computed; 1 the next node is not for the runtime: its
// operands are in their slots, and node_give takes its ball; 2 go on, but others may have their turn first
EDOXA_FN edoxa_node_go(edoxaTerm **a) {
  Plan *R = planArg(a[0]);
  const int64_t P = bitsArg(a[1]), bits = bitsArg(a[2]);
  for (int n = 0; R->at < R->count; ++n, ++R->at) {
    if (n == 1000) {
      return edoxa_unify(a[3], edoxa_int(2));
    }
    if (R->watch) {
      R->watch->at = R->at;
    }
    Node *N = R->order[R->at];
    const uint32_t *places = R->places + 2 * R->at;
    BallArg x[2] = {{nullptr, 0}, {nullptr, 0}};
    Node *X[2] = {nullptr, nullptr};
    const char simple = N->simple();
    if (N->arity() > 0 && simple && simple != 'q' && simple != 'i' && !N->lrt()) { // only a whole number is looked up, for the walk through memory is slow
      for (int32_t k = 0; k < N->arity(); ++k) {
        x[k] = N->isPacked(k)                ? BallArg{nullptr, N->packedN(k), N->packedD(k)}
               : places[k] == Plan::INLINE ? BallArg{nullptr, nodeArg(N->arg[k])->n}
                                           : BallArg{R->balls[places[k] & ~Plan::LAST], 0};
      }
    } else {
      numbers(N, [&](int32_t k, Node *Y) {
        X[k] = Y;
        x[k] = places[k] == Plan::INLINE ? BallArg{nullptr, Y->n} : BallArg{R->balls[places[k] & ~Plan::LAST], 0};
      });
      for (int32_t k = 0; k < N->arity(); ++k) {
        if (N->isPacked(k)) {
          x[k] = {nullptr, N->packedN(k), N->packedD(k)};
        }
      }
    }
    const bool constant = N->arity() == Node::CONSTANT;
    if (constant && N->d == 1) { // only if it is the root
      ownPlace(R);
      keepBall(R, N->known(P), Exact);
      continue;
    }
    if (bits >= 64 && bits <= ball128::MostBits) {
      Ball128 z;
      const char op = constant || N->lrt() ? 0 : N->simple() ? N->simple() : N->arity() > 0 ? operationOf(N->cid(), N->arity()).first : 0;
      if (constant ? ball128::fraction(N->n, N->d, bits, z) : op && shortOperation(op, x, bits, z)) {
        uint64_t *&own = ownPlace(R);
        storeBall(z, own);
        if (isKept(R)) {
          edoxaTerm *ball = ballOfRaw(own);
          keepBall(R, ball, worth(ball, P, bits));
        }
        continue;
      }
    }
    const char function = constant || N->simple() || N->lrt() || bits < 0 || bits > FunctionBits || N->arity() < 0 ? 0 : operationOf(N->cid(), N->arity()).function;
    if (constant || function || (N->simple() && !N->lrt() && N->simple() != 'q')) {
      for (int k = 0; k < 2; ++k) {
        if (x[k].d != 1) {
          R->rooms[k] = rawFraction(x[k].whole, x[k].d, bits, R->rooms[k]);
          x[k] = {R->rooms[k], 0};
        }
      }
      uint64_t *&own = ownPlace(R); // of an operand, perhaps: the operation reads before it writes
      own = constant ? rawFraction(N->n, N->d, bits, own) : function ? rawFunction(function, x[0], bits, own) : rawOperation(N->simple(), x[0], x[1], bits, own);
      if (isKept(R)) {
        edoxaTerm *ball = ballOfRaw(own);
        keepBall(R, ball, worth(ball, P, bits));
      }
      continue;
    }
    R->lent = 0;
    for (int k = 0; k < 2; ++k) {
      if (X[k] && !X[k]->isKnown(P)) {
        keep(X[k], P, ballOfRaw(x[k].words));
        R->lent |= (uint8_t)(1 << k);
      }
    }
    return edoxa_unify(a[3], edoxa_int(1));
  }
  return edoxa_unify(a[3], edoxa_int(0));
}
// node_next R N: the node that node_go has stopped at
EDOXA_FN edoxa_node_next(edoxaTerm **a) {
  Plan *R = planArg(a[0]);
  return R->at < R->count && edoxa_unify(a[1], R->order[R->at]->term());
}
// node_give R K X: its ball X, which is good for K bits
EDOXA_FN edoxa_node_give(edoxaTerm **a) {
  Plan *R = planArg(a[0]);
  if (!isGround(a[2])) {
    edoxa_fatal("node: the ball contains an unbound variable: " + showTerm(a[2]));
  }
  numbers(R->order[R->at], [&](int32_t k, Node *X) {
    if ((R->lent >> k & 1) && !X->is(Node::ASKED)) {
      X->empty(true);
    }
  });
  uint64_t *&own = ownPlace(R);
  own = rawOfBall(a[2], own);
  if (isKept(R)) {
    keepBall(R, copyTerm(a[2]), bitsArg(a[1]));
  }
  ++R->at;
  return true;
}
// node_result R X: when all is computed, the ball of the node asked for
EDOXA_FN edoxa_node_result(edoxaTerm **a) { return edoxa_unify(a[1], planArg(a[0])->result); }
// node_asked_for N: after a request for N, which has left no balls below it
EDOXA_FN edoxa_node_asked_for(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  N->set(Node::ASKED);
  N->empty(false);
  return true;
}

// node_asked N P E Ns Ps: the nodes that a run with P bits has to compute for a careful node N, each after its operands, N last, with the number of bits that each one is asked for: mapped K _ _ X and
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
    bits += N->lrt() == 'm' || N->lrt() == 't' ? edoxa_int_value(N->at(0)) : 0;
    if (tailWaits(N)) { // it asks for the others itself
      waits = true;
      return std::min(bits, first);
    }
    return bits;
  };
  auto opaque = [](Node *N) { return N->lrt() == 'c'; };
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
        all.push_back({x, bits, !X->isKnown(bits)});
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
    if (k + 1 < order.size() && N->isKnown(A.bits)) {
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
  N->set(Node::ASKED);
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
        X->empty(!X->is(Node::ASKED));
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
    Node *N = nodeArg(node);
    if (!N->isStruct()) {
      unknown = true;
      return;
    }
    std::string f = N->name();
    edoxaTerm *a[5] = {};
    for (int32_t i = 0; i < std::min(N->count(), 5); ++i) {
      a[i] = N->at(i);
    }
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
      int32_t n = std::min(N->count(), 5) - (f == "tailed" || f == "consed" ? 2 : 0); // the last two of these follow from the interval
      for (int32_t i = f == "tailed" ? 1 : 0; i < n; ++i) {
        edoxaTerm *x = deref(a[i]);
        if (x->tag == T_HANDLE && x->ctor() == HD_NODE && !nodeArg(x)->isStruct()) {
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
