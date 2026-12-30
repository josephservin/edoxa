#ifndef EDOXA_TERM_H
#define EDOXA_TERM_H

#include <memory>
#include <string>
#include <vector>

// A term as read from the source. Edoxa programs are read as terms, as in
// lambdaProlog: clauses, goals, declarations and types are all terms,
// which later phases interpret.
struct Term;
using TermP = std::shared_ptr<Term>;

struct Term {
  enum Kind { Var, Functor, Int, Float, String } K = Functor;
  std::string Name; // functor name, or variable name; for a Float its text, for an Int too large for 64 bits its digits, else none
  std::vector<TermP> Args;
  long long I = 0;
  double F = 0;
  int Line = 0;
  // This name is written in the module itself, not made by a block or by the macro of
  // another module: a declaration of the module is taken before an accumulated one
  bool Written = false;
  // This name is from the body of a macro of this other module, and is looked up there first
  const std::string *Of = nullptr;
  // module.name: Name is both, until the type checker has found what it means
  bool Qualified = false;

  // Set by the type checker: what a functor term denotes
  enum Res { RNone, RCtor, RFunc, RClosure, RLambda, RApply, RIte } R = RNone;
  struct Ctor *Ct = nullptr;      // RCtor
  struct PredDecl *Fn = nullptr;  // RFunc, RClosure: the function or predicate
  int ProcIx = 0;                 // RClosure: the procedure (mode) captured
  std::shared_ptr<struct Lambda> Lam; // RLambda, and RIte: Body = condition, Params = then, else

  // The term as read. If a goal is expected here, the type checker makes it an
  // abstraction without parameters
  TermP Raw;

  static TermP var(const std::string &N, int Line);
  static TermP atom(const std::string &N, int Line);
  static TermP app(const std::string &N, std::vector<TermP> Args, int Line);
  // ... with the name of T, which is written where T is
  static TermP renew(const TermP &T, std::vector<TermP> Args);
  static TermP integer(long long V, int Line);
  static TermP integer(const std::string &Digits, int Line); // perhaps after a -
  static TermP floating(double V, int Line, const std::string &Text = "");
  static TermP string(const std::string &S, int Line);

  bool isVar() const { return K == Var; }
  bool isInt() const { return K == Int && Name.empty(); } // one that fits
  bool isAtom(const char *N = nullptr) const {
    return K == Functor && Args.empty() && (!N || Name == N);
  }
  bool is(const char *N, size_t Arity) const {
    return K == Functor && Name == N && Args.size() == Arity;
  }
  size_t arity() const { return Args.size(); }

  std::string str() const; // print in Edoxa syntax
};

// Collect the variable names of a term (in order of first occurrence)
void termVars(const TermP &T, std::vector<std::string> &Out);

// Convert a list term [a, b | T] into elements; false if not a proper list
bool listElements(const TermP &T, std::vector<TermP> &Out);

// Split a term built with a right-associative binary operator: a , b , c
void flattenOp(const TermP &T, const char *Op, std::vector<TermP> &Out);

TermP mkList(const std::vector<TermP> &Elems, TermP Tail, int Line);

#endif
