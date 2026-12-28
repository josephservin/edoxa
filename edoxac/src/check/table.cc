// Tabling: table p.
//
// The clauses of a tabled p move to p$table, and p gets one clause:
//
//   p A B :- table__answers "m.p/2" [A, B] (p$goal A B) L, table__member [A, B] L.
//   p$goal A B K :- p$table A B, K = [A, B].
//
// table__answers (runtime/table.cc) evaluates p$goal once for each call, up to
// the names of its variables, and keeps the answers. That repeats nothing and
// ends for left recursion. The modes and the determinism of p are those of
// p$table (infer.cc).
//
// It is right only if p has the same answers whenever it is called, so p must
// not reach goals that do more than compute, nor predicates that => extends. And
// where the recursion of p goes through a condition (not, ->, findall), the
// answers that the condition sees must be complete, which the runtime checks:
//
//   not G   becomes   table__begin S, (G, table__check S -> fail ; table__check S)
#include "check/check.h"
#include "logger/logger.h"

#include <algorithm>
#include <deque>
#include <functional>
#include <map>
#include <set>

namespace {

const std::set<std::string> Concurrent{"edoxa_new_channel", "edoxa_new_buffered", "edoxa_spawn", "edoxa_stop", "edoxa_start",
                                       "edoxa_watch",       "edoxa_cancel",       "edoxa_close", "edoxa_io_error"};

bool holdsPredicate(const TypeP &T) {
  return T->K == Type::Pred || T->K == Type::Func || std::any_of(T->Args.begin(), T->Args.end(), holdsPredicate);
}

// What a goal of a tabled predicate cannot be, or ""
std::string forbidden(const GoalP &G) {
  switch (G->K) {
  case Goal::Select:
    return "communicates on a channel";
  case Goal::ParConj:
    return "runs goals in parallel";
  case Goal::Assume:
    return "assumes clauses with =>";
  default:
    for (auto &S : G->Sub) {
      std::string W = forbidden(S);
      if (!W.empty()) {
        return W;
      }
    }
    return "";
  }
}

std::string forbidden(const PredDecl &P) {
  if (P.Extern >= 0) {
    return ""; // C code is taken at its word
  }
  if (!P.Foreign.empty()) {
    return Concurrent.count(P.Foreign) || !computes(P.Foreign) ? "does more than compute" : "";
  }
  if (P.Dynamic) {
    return "may get clauses from =>";
  }
  for (auto &C : P.Clauses) {
    std::string W = forbidden(C->Body);
    if (!W.empty()) {
      return W;
    }
  }
  return "";
}

struct Tabler {
  Program &Prog;
  Module *Lib;
  Ctor *Nil = nullptr, *Cons = nullptr;
  std::map<const PredDecl *, std::vector<PredDecl *>> Uses;
  int Fresh = 0;

  explicit Tabler(Program &P) : Prog(P), Lib(P.find("builtin")) {
    for (auto &C : typeDefByName("list")->Ctors) {
      (C->Name == "nil" ? Nil : Cons) = C.get();
    }
  }

  const std::vector<PredDecl *> &uses(const PredDecl *P) {
    auto It = Uses.find(P);
    return It != Uses.end() ? It->second : Uses[P] = mentioned(P);
  }

  // ---- goals that only compute -------------------------------------------------

  void pure(const Module &M, int Line, PredDecl *P) {
    std::map<PredDecl *, PredDecl *> From{{P, nullptr}};
    std::deque<PredDecl *> Queue{P};
    while (!Queue.empty()) {
      PredDecl *Q = Queue.front();
      Queue.pop_front();
      std::string W = forbidden(*Q);
      if (W.empty()) {
        for (PredDecl *U : uses(Q)) {
          if (From.insert({U, Q}).second) {
            Queue.push_back(U);
          }
        }
        continue;
      }
      std::string By;
      for (PredDecl *U = Q; U && From[U]; U = From[U]) {
        if (!U->IsLambda) {
          By = U->Name + (By.empty() ? "" : ", " + By);
        }
      }
      LogErrorAt(M.File, Line,
                 "table " + P->Name + ": its answers are kept, so it must only compute; " +
                     (By.empty() ? "it " : "it reaches " + By + ", which ") + W);
      return;
    }
  }

  // ---- recursion through conditions --------------------------------------------

  std::map<PredDecl *, int> Component; // of the call graph
  std::set<int> Recursive;             // those with a tabled predicate
  std::map<PredDecl *, std::pair<int, int>> Seen;
  std::vector<PredDecl *> Stack;
  int Components = 0;

  int components(PredDecl *P) { // Tarjan; returns the low link
    int Ix = (int)Seen.size() + 1, Low = Ix;
    Seen[P] = {Ix, 1};
    Stack.push_back(P);
    for (PredDecl *Q : uses(P)) {
      auto It = Seen.find(Q);
      if (It == Seen.end()) {
        Low = std::min(Low, components(Q));
      } else if (It->second.second) {
        Low = std::min(Low, It->second.first);
      }
    }
    if (Low == Ix) {
      ++Components;
      for (PredDecl *Q = nullptr; Q != P;) {
        Q = Stack.back();
        Stack.pop_back();
        Seen[Q].second = 0;
        Component[Q] = Components;
      }
    }
    return Low;
  }

  TermP fresh(int Line) { return Term::var("Table__" + std::to_string(++Fresh), Line); }

  GoalP call(PredDecl *P, std::vector<TermP> Args, int Line) {
    GoalP G = Goal::make(Goal::Call, Line);
    G->Pred = P;
    G->Name = P->Name;
    G->Args = std::move(Args);
    return G;
  }
  GoalP call(const char *Name, std::vector<TermP> Args, int Line) {
    return call(Lib->findPred(Name, Args.size(), false), Args, Line);
  }
  static GoalP goal(Goal::Kind K, std::vector<GoalP> Sub, int Line) {
    GoalP G = Goal::make(K, Line);
    G->Sub = std::move(Sub);
    return G;
  }

  bool within(const std::vector<PredDecl *> &Ps, int C) {
    return std::any_of(Ps.begin(), Ps.end(), [&](PredDecl *P) {
      auto It = Component.find(P);
      return It != Component.end() && It->second == C;
    });
  }

  // (Cond -> Then ; Else), where Cond sees complete tables only
  GoalP guarded(GoalP Cond, GoalP Then, GoalP Else, int L) {
    TermP S = fresh(L);
    return goal(Goal::Conj,
                {call("table__begin", {S}, L),
                 goal(Goal::ITE,
                      {goal(Goal::Conj, {std::move(Cond), call("table__check", {S}, L)}, L), std::move(Then),
                       goal(Goal::Conj, {call("table__check", {S}, L), std::move(Else)}, L)},
                      L)},
                L);
  }

  // The conditions in G, a goal of P in the component C
  GoalP conditions(const GoalP &G, const PredDecl *P, const Clause &Cl, int C) {
    int L = G->Line ? G->Line : Cl.Line;
    bool Condition = (G->K == Goal::Not || G->K == Goal::ITE) && within(mentioned(G->Sub[0]), C);
    for (auto &S : G->Sub) {
      S = conditions(S, P, Cl, C);
    }
    if (Condition) {
      return G->K == Goal::Not ? guarded(G->Sub[0], Goal::make(Goal::Fail, L), Goal::make(Goal::True, L), L)
                               : guarded(G->Sub[0], G->Sub[1], G->Sub[2], L);
    }
    if (G->K != Goal::Call && G->K != Goal::HOCall && G->K != Goal::Unify) {
      return G;
    }
    // a closure that takes part in the recursion, given to somebody else
    std::vector<PredDecl *> Held;
    for (PredDecl *Q : mentioned(G)) {
      if (Q != G->Pred) {
        Held.push_back(Q);
      }
    }
    if (!within(Held, C)) {
      return G;
    }
    if (G->K == Goal::Call && !G->Pred->Foreign.empty()) { // findall, solutions
      return guarded(G, Goal::make(Goal::True, L), Goal::make(Goal::Fail, L), L);
    }
    LogErrorAt(Cl.File, L,
               "the recursion of a tabled predicate goes through a goal that is " +
                   (G->K == Goal::Call ? "given to " + G->Pred->Name : std::string("held in a term")) +
                   ": call it directly, or collect its solutions with findall");
    return G;
  }

  // ---- the new clauses ---------------------------------------------------------

  static TermP constructor(Ctor *C, std::vector<TermP> Args, int Line) {
    TermP T = Term::app(C->Name, std::move(Args), Line);
    T->R = Term::RCtor;
    T->Ct = C;
    return T;
  }

  static std::unique_ptr<PredDecl> like(const PredDecl &P, const char *Suffix) {
    auto Q = std::make_unique<PredDecl>();
    Q->Name = P.Name + Suffix;
    Q->Module = P.Module;
    Q->ArgTypes = P.ArgTypes;
    Q->File = P.File;
    Q->Line = P.Line;
    return Q;
  }

  static void clause(PredDecl &P, const PredDecl &Of, std::vector<TermP> Head, std::vector<GoalP> Body) {
    auto C = std::make_unique<Clause>();
    C->File = Of.File;
    C->Line = Of.Line;
    C->Head = std::move(Head);
    C->Body = goal(Goal::Conj, std::move(Body), Of.Line);
    P.Clauses.push_back(std::move(C));
  }

  void divide(Module &M, PredDecl *P) {
    int L = P->Line;
    auto T = like(*P, "$table"), G = like(*P, "$goal");
    T->IsFunc = P->IsFunc;
    T->Clauses = std::move(P->Clauses);
    G->TableGoal = true;
    G->ArgTypes.push_back(Type::con("list", {Type::var(0)}));
    std::vector<TermP> As;
    for (size_t I = 0; I < P->arity(); ++I) {
      As.push_back(Term::var("A__" + std::to_string(I), L));
    }
    auto All = [&] {
      TermP R = constructor(Nil, {}, L);
      for (size_t I = As.size(); I--;) {
        R = constructor(Cons, {As[I], R}, L);
      }
      return R;
    };
    TermP K = Term::var("K__", L), Answers = Term::var("L__", L);
    std::vector<TermP> Head = As;
    Head.push_back(K);
    GoalP Same = Goal::make(Goal::Unify, L);
    Same->A = K;
    Same->B = All();
    clause(*G, *P, Head, {call(T.get(), As, L), Same});
    TermP Closure = Term::app(G->Name, As, L);
    Closure->R = Term::RClosure;
    Closure->Fn = G.get();
    P->Clauses.clear();
    clause(*P, *P, As,
           {call("table__answers", {Term::string(P->id(), L), All(), Closure, Answers}, L),
            call("table__member", {All(), Answers}, L)});
    P->Table = T.get();
    M.Preds.push_back(std::move(T));
    M.Preds.push_back(std::move(G));
  }

  bool run() {
    std::vector<std::pair<Module *, PredDecl *>> Tabled;
    for (auto &M : Prog.Modules) {
      for (auto &P : M->Preds) {
        if (P->Tabled) {
          Tabled.push_back({M.get(), P.get()});
        }
      }
    }
    for (auto &[M, P] : Tabled) {
      int Line = P->Line;
      for (auto &N : M->Tabled) {
        Line = N.first == P->Name ? N.second : Line;
      }
      pure(*M, Line, P);
      if (!Seen.count(P)) {
        components(P);
      }
    }
    if (ErrorCount) {
      return false;
    }
    for (auto &[M, P] : Tabled) {
      Recursive.insert(Component[P]);
    }
    for (auto &[P, C] : Component) {
      if (Recursive.count(C)) {
        for (auto &Cl : P->Clauses) {
          Cl->Body = conditions(Cl->Body, P, *Cl, C);
        }
      }
    }
    for (auto &[M, P] : Tabled) {
      divide(*M, P);
    }
    return ErrorCount == 0;
  }
};

} // namespace

bool tabledProgram(Program &P) {
  std::map<std::string, const TypeDef *> Types;
  for (auto &M : P.Modules) {
    for (auto &T : M->Types) {
      Types[T->Name] = T.get();
    }
  }
  std::function<bool(const TypeP &)> Incomparable = [&](const TypeP &T) {
    auto It = Types.find(T->Name);
    return (T->K == Type::Con && It != Types.end() && It->second->Incomparable) ||
           std::any_of(T->Args.begin(), T->Args.end(), Incomparable);
  };
  for (auto &M : P.Modules) {
    for (auto &[Name, Line] : M->Tabled) {
      bool Found = false;
      for (auto &Q : M->Preds) {
        if (Q->Name != Name || Q->IsLambda) {
          continue;
        }
        Found = true;
        if (!Q->Foreign.empty() || Q->Extern >= 0) {
          LogErrorAt(M->File, Line, "table " + Name + ": it has no clauses, but is implemented in C");
        } else if (std::any_of(Q->ArgTypes.begin(), Q->ArgTypes.end(), holdsPredicate)) {
          LogErrorAt(M->File, Line,
                     "table " + Name + ": an argument is a predicate or a function, and calls with them cannot be compared");
        } else if (std::any_of(Q->ArgTypes.begin(), Q->ArgTypes.end(), Incomparable)) {
          LogErrorAt(M->File, Line, "table " + Name + ": the terms of the type of an argument are incomparable, and so are calls with them");
        } else {
          Q->Tabled = true;
        }
      }
      if (!Found) {
        LogErrorAt(M->File, Line, "table " + Name + ": no predicate or function of this name is defined in this module");
      }
    }
  }
  return ErrorCount == 0;
}

bool tableProgram(Program &P) {
  for (auto &M : P.Modules) {
    if (!M->Tabled.empty()) {
      return Tabler(P).run();
    }
  }
  return true;
}
