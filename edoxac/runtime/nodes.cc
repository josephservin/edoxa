// Nodes: real numbers that can be kept (PLAN.md, "creal"). A node is a handle: a formula, a ground term whose operands are
// nodes, and a slot for what a run has computed. Copying and the check for unbound variables stop at a handle. So a node
// that is used twice stays one node when a process or a channel gets it; as a structure it would be copied twice, and a graph
// of n steps 2^n times.
//
// The slot holds a ball and the number of bits it was computed with. It never holds a wrong one, so it does not matter which
// process stores or in which order, and backtracking undoes nothing. A trial run (a negative number of bits, see
// lib/precise_reals.edoxa) proves nothing: its balls have a slot of their own, which only a trial with the same number reads.
#include "rt.h"

#include <atomic>

#define EDOXA_FN extern "C" int32_t

namespace {

struct Known { // never changed
  int64_t bits;
  edoxaTerm *ball;
};

// In an H_PTRS object, which every collection traces: so an old node may point to a young ball
struct Node {
  edoxaTerm *formula;
  std::atomic<Known *> proven, trial;
};
static_assert(sizeof(std::atomic<Known *>) == sizeof(void *) && std::atomic<Known *>::is_always_lock_free);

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

// node_known N P B: B was computed with P bits or more; in a trial, with exactly as many
EDOXA_FN edoxa_node_known(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  int64_t bits = bitsArg(a[1]);
  Known *K = (bits > 0 ? N->proven : N->trial).load(std::memory_order_acquire);
  return K && (bits > 0 ? K->bits >= bits : K->bits == bits) && edoxa_unify(a[2], K->ball);
}

// node_keep N P B: B was computed with P bits. One with more bits stays
EDOXA_FN edoxa_node_keep(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  int64_t bits = bitsArg(a[1]);
  if (!isGround(a[2])) {
    edoxa_fatal("node: the ball contains an unbound variable: " + showTerm(a[2]));
  }
  std::atomic<Known *> &slot = bits > 0 ? N->proven : N->trial;
  Known *old = slot.load(std::memory_order_acquire);
  if (bits > 0 && old && old->bits >= bits) {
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

EDOXA_FN edoxa_node_empty(edoxaTerm **a) {
  Node *N = nodeArg(a[0]);
  N->proven.store(nullptr, std::memory_order_release);
  N->trial.store(nullptr, std::memory_order_release);
  return 1;
}
