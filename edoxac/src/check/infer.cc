// Mode and determinism inference.
//
// Edoxa programs need not declare modes or determinism. Goals run left to
// right, as in lambdaProlog, and the compiler infers what it needs to compile
// them well. (A mode declaration, mode p (in, out) semidet., is only a promise:
// it is checked against what is inferred, at the end of run.)
//
//  1. Procedures. A predicate is compiled once per *call pattern*: the set
//     of its arguments that are ground when it is called. Starting from
//     main, every call creates (on demand) the procedure for its pattern;
//     closures use the generic procedure, where no argument is known to be
//     ground. Dynamic predicates (those that => may extend) are generic.
//
//  2. Groundness. For each procedure, the arguments that are ground when it
//     succeeds. A greatest fixpoint: it starts from "all of them", and what a
//     clause does not bear out is withdrawn. This is sound because a call that
//     succeeds has a finite derivation: the claim for a recursive call is
//     about a shorter one. (A least fixpoint would never find that a recursive
//     predicate such as append binds its result.) Nothing is claimed for
//     predicates that => may extend.
//
//  3. At most one solution. A greatest fixpoint: a procedure has at most one
//     solution when its clauses are mutually exclusive on some ground input
//     argument (different constructors or constants, at any depth), or call the same
//     procedure with at most one solution on the same ground inputs and test
//     its new result variable against different constructors, and each
//     clause body has at most one solution. Such procedures are compiled as direct calls
//     that commit to their solution; the others deliver every solution on
//     backtracking. The analysis is conservative, so committing never loses
//     a solution.
//
//  4. Cannot fail. A greatest fixpoint too: it starts from "no procedure can fail",
//     and what a clause does not bear out is withdrawn. A call that fails does so
//     after finitely many steps, so the claim for a recursive call is about a
//     shorter one. A call that never ends does not fail; so this says less than
//     "has a solution", which det promises and which is proven by a least fixpoint.
//     The claim holds for calls whose arguments that are not input are different
//     new variables: any other could be bound already, to something else.
//
// Builtins that need ground inputs (arithmetic) check them at run time and
// report an instantiation error otherwise.
#include "check/check.h"
#include "logger/logger.h"

#include <algorithm>
#include <deque>
#include <functional>
#include <map>
#include <set>

namespace {

using Pattern = std::vector<bool>;

struct Proc {
  PredDecl *P = nullptr;
  int Ix = 0;
  Pattern In;
  std::vector<bool> Out;
  bool AMO = true;
  bool ALO = false; // conservatively proven to have at least one solution (least fixpoint)
  bool NoFail = true; // a call with new variables for its results does not fail (greatest fixpoint)
  // At most one solution if the closures it calls through its parameters do:
  // Reqs, each a parameter and the pattern of the arguments it is called with
  bool AMOIf = true;
  std::set<std::pair<size_t, std::vector<bool>>> Reqs, NewReqs;
  std::vector<GoalP> Bodies;
  std::set<Proc *> Callers;
  bool Shadow = false; // only analysed, to learn what a closure returns
};

GoalP copyGoal(const GoalP &G) {
  auto N = std::make_shared<Goal>(*G);
  for (auto &S : N->Sub) {
    S = copyGoal(S);
  }
  for (auto &B : N->Branches) {
    B.Body = copyGoal(B.Body);
  }
  return N;
}

struct GState {
  bool Unreachable = false;
  std::set<std::string> Ground;
  std::set<std::string> Valued; // results of functions, of an incomparable type (see compares)
  std::vector<std::pair<std::string, std::vector<std::string>>> Deps;
};

class Inferer {
public:
  std::map<PredDecl *, std::map<Pattern, Proc *>> Procs;
  std::map<PredDecl *, std::map<Pattern, Proc *>> Shadows;
  std::vector<std::unique_ptr<Proc>> All, AllShadows;
  std::deque<Proc *> Work;
  std::set<Proc *> Queued;
  std::map<const Goal *, Proc *> CallProc;
  Proc *Current = nullptr;
  std::map<std::string, TypeDef *> Incomparable; // the incomparable types
  const Clause *CurClause = nullptr;
  // Calls of a closure parameter (HOCall goals), by goal: the parameter
  std::map<const Goal *, size_t> ParamCalls;
  // At a call of a procedure with Reqs, how each is met: by the procedure Sh
  // (the closure passed, in the pattern of the call), by a foreign closure,
  // by a closure parameter of the caller (then the caller has the Req), or not
  struct HOSite {
    enum Kind { ByProc, ByForeign, Inherited, Unmet } K;
    Proc *Sh = nullptr;
  };
  std::map<const Goal *, std::vector<HOSite>> HOSites;
  std::set<const Goal *> Committed; // calls already wrapped in a commit

  // V is a parameter of the current clause: a head argument by itself. (It
  // need not be ground: a closure counts as ground only if calling it binds
  // all its arguments. At the call, it is the value the caller passed.)
  int headParam(const std::string &V) const {
    if (!CurClause || !Current) {
      return -1;
    }
    for (size_t I = 0; I < CurClause->Head.size(); ++I) {
      if (CurClause->Head[I]->K == Term::Var && CurClause->Head[I]->Name == V) {
        return (int)I;
      }
    }
    return -1;
  }
  const std::set<std::string> Simple{intType()->Name, floatType()->Name, stringType()->Name, charType()->Name};

  void enqueue(Proc *P) {
    if (Queued.insert(P).second) {
      Work.push_back(P);
    }
  }

  // Shadow: for the analysis only. What such a procedure calls is also one,
  // unless it is compiled anyway.
  Proc *get(PredDecl *P, Pattern In, bool Shadow = false) {
    Shadow |= Current && Current->Shadow;
    if (Shadow && !P->Dynamic) {
      auto It = Procs.find(P);
      if (It == Procs.end() || !It->second.count(In)) {
        Proc *&R = Shadows[P][In];
        if (!R) {
          auto N = std::make_unique<Proc>();
          N->P = P;
          N->In = In;
          N->Out = Pattern(In.size(), true);
          N->Shadow = true;
          for (auto &C : P->Clauses) {
            N->Bodies.push_back(copyGoal(C->Body));
          }
          R = N.get();
          AllShadows.push_back(std::move(N));
          enqueue(R);
        }
        R->Callers.insert(Current);
        return R;
      }
    }
    if (P->Dynamic || (P->IsLambda && !Shadow)) {
      In.assign(P->arity(), false); // generic
    }
    auto &M = Procs[P];
    auto It = M.find(In);
    Proc *R;
    if (It != M.end()) {
      R = It->second;
    } else {
      auto N = std::make_unique<Proc>();
      N->P = P;
      N->In = In;
      N->Out = P->Dynamic ? In : Pattern(In.size(), true);
      N->Ix = (int)P->Modes.size();
      ProcMode PM;
      for (bool B : In) {
        PM.Args.push_back(Mode{B, nullptr});
      }
      PM.D = Det::Nondet;
      PM.Index = N->Ix;
      P->Modes.push_back(PM);
      for (auto &C : P->Clauses) {
        N->Bodies.push_back(copyGoal(C->Body));
      }
      R = N.get();
      M[In] = R;
      All.push_back(std::move(N));
      enqueue(R);
    }
    if (Current) {
      R->Callers.insert(Current);
    }
    return R;
  }

  // ---- higher-order calls ----------------------------------------------------
  //
  // map P (X :: Xs) (Y :: Ys) :- P X Y, map P Xs Ys.  map is compiled once
  // for each mode, and its callers pass it closures with any number of
  // solutions, so it stays nondet. But in mode (in, in, out) it has at most
  // one solution if P, called with its first argument input, has: a Req of
  // map. At a call that passes a closure, the closure is analysed in that
  // pattern; if it has at most one solution, so has the call, which then
  // commits to its first solution (an implicit once) and leaves no choice
  // point. A caller that passes on a closure parameter of its own takes over
  // the Req.

  void hoSites(const GoalP &G, Proc *Callee, const GState &S) {
    auto &Sites = HOSites[G.get()];
    Sites.clear();
    for (auto &[Param, Pat] : Callee->Reqs) {
      const TermP &A = G->Args[Param];
      HOSite Site{HOSite::Unmet};
      if (A->K == Term::Functor && A->R == Term::RClosure && A->Fn) {
        PredDecl &F = *A->Fn;
        if (!F.Foreign.empty()) {
          Site.K = !F.Modes.empty() && atMostOne(F.Modes[0].D) ? HOSite::ByForeign : HOSite::Unmet;
        } else if (!F.IsFunc && !F.FuncValue && A->Args.size() + Pat.size() == F.arity()) {
          Pattern In;
          for (auto &C : A->Args) {
            In.push_back(ground(C, S));
          }
          In.insert(In.end(), Pat.begin(), Pat.end());
          Site.K = HOSite::ByProc;
          Site.Sh = get(&F, In, true);
        }
      } else if (A->K == Term::Var) {
        int I = headParam(A->Name);
        if (I >= 0) {
          Current->NewReqs.insert({(size_t)I, Pat});
          Site.K = HOSite::Inherited;
        }
      }
      Sites.push_back(Site);
    }
  }

  // ---- groundness ------------------------------------------------------------

  // A value of a type without variables or functions has none inside
  static bool closedType(const TypeP &T) {
    return T->K == Type::Con && (T->Name == "channel" || std::all_of(T->Args.begin(), T->Args.end(), closedType));
  }

  // The closure T, whose captured arguments are ground: does it make the
  // others ground when it succeeds? (The result, if it is a function.) Only
  // such a closure is called ground, so that this holds for the values of
  // ground variables too.
  bool yieldsGround(const TermP &T) {
    PredDecl &F = *T->Fn;
    size_t Params = F.arity() - (F.IsFunc || F.FuncValue);
    if (!F.Foreign.empty()) {
      return Params < F.arity() ||
             std::all_of(F.ArgTypes.begin() + (std::ptrdiff_t)T->Args.size(), F.ArgTypes.end(), closedType);
    }
    Pattern In(F.arity(), false);
    for (size_t I = 0; I < F.arity(); ++I) {
      In[I] = I < T->Args.size() || (Params < F.arity() && I < Params);
    }
    const Pattern &Out = get(&F, In, true)->Out;
    return std::all_of(Out.begin(), Out.end(), [](bool B) { return B; });
  }

  bool ground(const TermP &T, const GState &S) {
    if (T->K == Term::Var) {
      return S.Ground.count(T->Name) > 0;
    }
    for (auto &A : T->Args) {
      if (!ground(A, S)) {
        return false;
      }
    }
    return T->K != Term::Functor || T->R != Term::RClosure || yieldsGround(T);
  }

  void groundVar(const std::string &V, GState &S) {
    if (!S.Ground.insert(V).second) {
      return;
    }
    for (size_t I = 0; I < S.Deps.size(); ++I) {
      auto D = S.Deps[I];
      if (S.Ground.count(D.first)) {
        continue;
      }
      bool AllG = true;
      for (auto &X : D.second) {
        AllG &= S.Ground.count(X) > 0;
      }
      if (AllG) {
        groundVar(D.first, S);
      }
    }
  }

  // The variables of a term outside its abstractions. Those captured by an
  // abstraction are not bound by matching it with a ground one: the other
  // abstraction may ignore them.
  static void plainVars(const TermP &T, std::vector<std::string> &Out) {
    if (T->K == Term::Var) {
      Out.push_back(T->Name);
    } else if (T->R != Term::RClosure) {
      for (auto &A : T->Args) {
        plainVars(A, Out);
      }
    }
  }

  void makeGround(const TermP &T, GState &S) {
    std::vector<std::string> Vs;
    plainVars(T, Vs);
    for (auto &V : Vs) {
      groundVar(V, S);
    }
  }

  // Closures in a term use the generic procedure of their predicate
  void closures(const TermP &T) {
    if (T->K != Term::Functor || Current->Shadow) {
      return;
    }
    if (T->R == Term::RClosure) {
      if (T->Fn->Foreign.empty()) {
        T->ProcIx = get(T->Fn, Pattern(T->Fn->arity(), false))->Ix;
      } else {
        T->ProcIx = 0;
      }
    }
    for (auto &A : T->Args) {
      closures(A);
    }
  }

  static void meet(GState &Into, const std::vector<GState> &All) {
    std::vector<const GState *> Live;
    for (auto &B : All) {
      if (!B.Unreachable) {
        Live.push_back(&B);
      }
    }
    if (Live.empty()) {
      Into.Unreachable = true;
      return;
    }
    std::set<std::string> G = Live[0]->Ground;
    for (size_t I = 1; I < Live.size(); ++I) {
      std::set<std::string> N;
      for (auto &V : G) {
        if (Live[I]->Ground.count(V)) {
          N.insert(V);
        }
      }
      G = N;
    }
    Into.Ground = G;
    std::set<std::string> Valued;
    for (auto &V : Live[0]->Valued) {
      if (std::all_of(Live.begin(), Live.end(), [&](const GState *B) { return B->Valued.count(V) || B->Ground.count(V); })) {
        Valued.insert(V);
      }
    }
    Into.Valued = Valued;
    // Every alternative must bear out a dependency. If they say different
    // things of a variable, it is ground when what any of them needs is.
    std::set<std::string> Seen;
    std::vector<std::pair<std::string, std::vector<std::string>>> Deps;
    for (const GState *B : Live) {
      for (auto &D : B->Deps) {
        if (G.count(D.first) || !Seen.insert(D.first).second) {
          continue;
        }
        std::set<std::string> Needs;
        bool All = true;
        for (const GState *C : Live) {
          auto It = std::find_if(C->Deps.begin(), C->Deps.end(), [&](auto &E) { return E.first == D.first; });
          if (It != C->Deps.end()) {
            Needs.insert(It->second.begin(), It->second.end());
          } else {
            All &= C->Ground.count(D.first) > 0;
          }
        }
        if (All) {
          Deps.push_back({D.first, {Needs.begin(), Needs.end()}});
        }
      }
    }
    for (auto &D : Live[0]->Deps) { // and those that all have in common
      if (!G.count(D.first) && std::all_of(Live.begin(), Live.end(), [&](const GState *C) {
            return std::count(C->Deps.begin(), C->Deps.end(), D) > 0;
          })) {
        Deps.push_back(D);
      }
    }
    Into.Deps = Deps;
  }

  // ---- equations between terms of incomparable types ---------------------------

  // Is there certainly a complete term? A function gives one, even where the
  // analysis cannot show that it is ground
  static bool valued(const TermP &T, const GState &S) {
    if (T->K == Term::Var) {
      return S.Ground.count(T->Name) || S.Valued.count(T->Name);
    }
    return std::all_of(T->Args.begin(), T->Args.end(), [&](const TermP &A) { return valued(A, S); });
  }

  static TypeP instance(const TypeP &T, const std::map<int, TypeP> &Sub) {
    if (T->K == Type::Var) {
      auto It = Sub.find(T->VarId);
      return It == Sub.end() ? T : It->second;
    }
    auto R = std::make_shared<Type>(*T);
    for (auto &A : R->Args) {
      A = instance(A, Sub);
    }
    return R;
  }

  // The incomparable type of which A = B certainly compares two complete terms,
  // or "". (What only may do so, such as L = M between lists, is left to the runtime.)
  std::string compares(const TermP &A, const TermP &B, const TypeP &T, const GState &S) {
    if (A->K == Term::Var && B->K == Term::Var && A->Name == B->Name) {
      return ""; // a term is equal to itself
    }
    if (T->K != Type::Con) {
      return "";
    }
    bool CA = A->K == Term::Functor && A->R == Term::RCtor && A->Ct;
    bool CB = B->K == Term::Functor && B->R == Term::RCtor && B->Ct;
    if (Incomparable.count(T->Name)) {
      // a constant is a pattern
      return !(CA && A->Args.empty()) && !(CB && B->Args.empty()) && valued(A, S) && valued(B, S) ? T->str() : "";
    }
    if (CA && CB && A->Ct == B->Ct && A->Args.size() == A->Ct->Args.size() && B->Args.size() == A->Args.size() &&
        A->Ct->Owner && A->Ct->Owner->Params.size() == T->Args.size()) {
      std::map<int, TypeP> Sub;
      for (size_t I = 0; I < T->Args.size(); ++I) {
        Sub[A->Ct->Owner->Params[I]] = T->Args[I];
      }
      for (size_t I = 0; I < A->Args.size(); ++I) {
        std::string R = compares(A->Args[I], B->Args[I], instance(A->Ct->Args[I], Sub), S);
        if (!R.empty()) {
          return R;
        }
      }
    }
    return "";
  }

  // The procedures that run: the analysis also makes some that turn out not to be called
  void reached(Proc *P, std::set<Proc *> &Seen) {
    if (!P || !Seen.insert(P).second) {
      return;
    }
    if (P->P->Table) {
      reached(clausesOf(P), Seen);
    }
    for (auto &C : P->P->Clauses) {
      for (auto &H : C->Head) {
        reachedBy(H, Seen);
      }
    }
    for (auto &B : P->Bodies) {
      reachedBy(B, Seen);
    }
  }
  void reachedBy(const TermP &T, std::set<Proc *> &Seen) {
    if (!T) {
      return;
    }
    if (T->R == Term::RClosure && T->Fn && T->Fn->Foreign.empty()) {
      for (auto &Q : Procs[T->Fn]) {
        if (Q.second->Ix == T->ProcIx) {
          reached(Q.second, Seen);
        }
      }
    }
    for (auto &A : T->Args) {
      reachedBy(A, Seen);
    }
  }
  void reachedBy(const GoalP &G, std::set<Proc *> &Seen) {
    auto It = CallProc.find(G.get());
    if (It != CallProc.end()) {
      reached(It->second, Seen);
    }
    reachedBy(G->A, Seen);
    reachedBy(G->B, Seen);
    for (auto &A : G->Args) {
      reachedBy(A, Seen);
    }
    for (auto &S : G->Sub) {
      reachedBy(S, Seen);
    }
    for (auto &B : G->Branches) {
      reachedBy(B.Chan, Seen);
      reachedBy(B.Msg, Seen);
      reachedBy(B.Body, Seen);
    }
    for (auto &A : G->Assumed) {
      reachedBy(A.Closure, Seen);
    }
  }

  void refuseComparisons(Program &Prog, const std::set<Proc *> &Roots,
                         std::map<Proc *, std::vector<std::pair<Proc *, const Goal *>>> &Sites) {
    std::set<Proc *> Seen;
    for (Proc *P : Roots) {
      reached(P, Seen);
    }
    std::set<std::pair<std::string, int>> Said;
    for (auto &P : All) {
      std::function<void(const GoalP &)> Look = [&](const GoalP &G) {
        if (!G->Compares.empty()) {
          Module *M = Prog.find(P->P->Module);
          if (M && Said.insert({M->File, G->Line}).second) {
            std::string Msg = "= cannot tell whether two terms of type " + G->Compares +
                              " are equal: the type is incomparable, and both sides have a value here";
            // a head argument that is known only because of a call
            std::string By = P->P->IsLambda ? "" : calledBy(P.get(), Sites[P.get()]);
            if (!By.empty() && std::count(P->In.begin(), P->In.end(), true)) {
              Msg += "\n  (" + P->P->id() + " is " + By + ")";
            }
            LogErrorAt(M->File, G->Line, Msg);
          }
        }
        for (auto &X : G->Sub) {
          Look(X);
        }
        for (auto &B : G->Branches) {
          Look(B.Body);
        }
      };
      if (Seen.count(P.get())) {
        for (auto &B : P->Bodies) {
          Look(B);
        }
      }
    }
  }

  void walk(const GoalP &G, GState &S) {
    switch (G->K) {
    case Goal::True:
    case Goal::NewVars:
      return;
    case Goal::Fail:
      S.Unreachable = true;
      return;
    case Goal::Unify: {
      closures(G->A);
      closures(G->B);
      bool GA = ground(G->A, S), GB = ground(G->B, S);
      G->GroundA = GA; // for the code (the last pass is the one that counts)
      G->GroundB = GB;
      if (!Incomparable.empty()) {
        G->Compares = G->EqType ? compares(G->A, G->B, G->EqType, S) : "";
        for (int Side = 0; Side < 2; ++Side) {
          if (valued(Side ? G->B : G->A, S)) {
            std::vector<std::string> Vs;
            plainVars(Side ? G->A : G->B, Vs);
            S.Valued.insert(Vs.begin(), Vs.end());
          }
        }
      }
      if (GA && !GB) {
        makeGround(G->B, S);
      } else if (GB && !GA) {
        makeGround(G->A, S);
      } else if (!GA && !GB) {
        // aliasing or a partial structure: each side becomes ground with the other
        std::vector<std::string> VA, VB;
        termVars(G->A, VA);
        termVars(G->B, VB);
        auto Depend = [&](const TermP &X, const std::vector<std::string> &VX, const TermP &Y,
                          const std::vector<std::string> &VY) {
          if (X->K == Term::Var) {
            S.Deps.push_back({X->Name, VY});
            std::vector<std::string> Parts;
            plainVars(Y, Parts);
            for (auto &P : Parts) {
              if (Y->K != Term::Var) {
                S.Deps.push_back({P, VX});
              }
            }
          }
        };
        Depend(G->A, VA, G->B, VB);
        Depend(G->B, VB, G->A, VA);
      }
      return;
    }
    case Goal::Call: {
      PredDecl *P = G->Pred;
      for (auto &A : G->Args) {
        if (A->K == Term::Functor && A->R == Term::RClosure && A->Fn->TableGoal) {
          if (!Current->Shadow) {
            // called by the runtime for this call only: what is ground stays known
            A = std::make_shared<Term>(*A); // the other modes share the term
            Pattern In;
            for (auto &C : A->Args) {
              In.push_back(ground(C, S));
            }
            In.push_back(false);
            A->ProcIx = get(A->Fn, In)->Ix;
          }
          continue;
        }
        closures(A);
      }
      if (!P) {
        return;
      }
      if (!P->Foreign.empty()) {
        // the first declared mode whose inputs are ground (else the first)
        int Chosen = 0;
        for (size_t M = 0; M < P->Modes.size(); ++M) {
          bool Ok = true;
          for (size_t I = 0; I < P->Modes[M].Args.size() && Ok; ++I) {
            Ok = !P->Modes[M].Args[I].In || ground(G->Args[I], S);
          }
          if (Ok) {
            Chosen = (int)M;
            break;
          }
        }
        G->ModeIx = Chosen;
        G->CallDet = P->Modes[Chosen].D;
        // A result can contain variables if an input does and the type lets it
        // pass them on (findall). A number or a string was used, so it is known.
        bool AllIn = true;
        for (size_t I = 0; I < G->Args.size(); ++I) {
          AllIn &= !P->Modes[Chosen].Args[I].In || ground(G->Args[I], S);
        }
        for (size_t I = 0; I < G->Args.size(); ++I) {
          const TypeP &T = P->ArgTypes[I];
          if (P->Modes[Chosen].Args[I].In ? T->K == Type::Con && Simple.count(T->Name) : AllIn || closedType(T)) {
            makeGround(G->Args[I], S);
          }
        }
        if (G->CallDet == Det::Erroneous || G->CallDet == Det::Failure) {
          S.Unreachable = true;
        }
        return;
      }
      Pattern Pat;
      for (auto &A : G->Args) {
        Pat.push_back(ground(A, S));
      }
      if (!Incomparable.empty() && P->IsFunc && Incomparable.count(P->ArgTypes.back()->Name)) {
        const TermP &X = G->Args.back();
        G->Compares = G->EqType && valued(X, S) ? P->ArgTypes.back()->str() : "";
        if (!G->Compares.empty()) {
          Pat.back() = false; // refused here, so not also in the function
        }
        if (X->K == Term::Var) {
          S.Valued.insert(X->Name);
        }
      }
      Proc *Callee = get(P, Pat);
      CallProc[G.get()] = Callee;
      G->ModeIx = Callee->Ix;
      hoSites(G, Callee, S);
      for (size_t I = 0; I < G->Args.size(); ++I) {
        if (Callee->Out[I]) {
          makeGround(G->Args[I], S);
        }
      }
      return;
    }
    case Goal::HOCall: {
      for (auto &A : G->Args) {
        closures(A);
      }
      if (G->Name == "$apply") {
        bool AllIn = true;
        for (size_t I = 0; I + 1 < G->Args.size(); ++I) {
          AllIn &= ground(G->Args[I], S);
        }
        if (AllIn) {
          makeGround(G->Args.back(), S);
        }
        G->CallDet = Det::Det;
      } else {
        if (G->Args[0]->K == Term::Var) {
          int I = headParam(G->Args[0]->Name);
          if (I >= 0) {
            Pattern Pat;
            for (size_t A = 1; A < G->Args.size(); ++A) {
              Pat.push_back(ground(G->Args[A], S));
            }
            ParamCalls[G.get()] = (size_t)I;
            Current->NewReqs.insert({(size_t)I, Pat});
          } else {
            ParamCalls.erase(G.get());
          }
        }
        if (ground(G->Args[0], S)) { // see yieldsGround
          for (auto &A : G->Args) {
            makeGround(A, S);
          }
        }
        G->CallDet = Det::Nondet;
      }
      return;
    }
    case Goal::Conj:
    case Goal::Some:
    case Goal::ParConj:
      for (auto &Sub : G->Sub) {
        walk(Sub, S);
      }
      return;
    case Goal::Pi:
      for (auto &V : G->Vars) {
        groundVar(V, S); // a new constant
      }
      walk(G->Sub[0], S);
      return;
    case Goal::Not: {
      GState T = S;
      walk(G->Sub[0], T);
      return;
    }
    case Goal::Disj: {
      std::vector<GState> Out;
      for (auto &B : G->Sub) {
        GState T = S;
        walk(B, T);
        Out.push_back(T);
      }
      meet(S, Out);
      return;
    }
    case Goal::ITE: {
      GState T1 = S;
      walk(G->Sub[0], T1);
      walk(G->Sub[1], T1);
      GState T2 = S;
      walk(G->Sub[2], T2);
      meet(S, {T1, T2});
      return;
    }
    case Goal::Assume:
      for (auto &A : G->Assumed) {
        if (A.Closure) {
          closures(A.Closure);
        }
      }
      walk(G->Sub[0], S);
      return;
    case Goal::Select: {
      std::vector<GState> Out;
      for (auto &B : G->Branches) {
        GState T = S;
        if (B.Chan) {
          closures(B.Chan);
          closures(B.Msg);
          if (B.K == SelectBranch::Recv) {
            makeGround(B.Msg, T); // messages are ground
          }
        }
        walk(B.Body, T);
        Out.push_back(T);
      }
      meet(S, Out);
      return;
    }
    }
  }

  void analyze(Proc *P) {
    Current = P;
    PredDecl &D = *P->P;
    std::vector<bool> Out(D.arity(), true);
    P->NewReqs.clear();
    for (size_t C = 0; C < D.Clauses.size(); ++C) {
      const Clause &Cl = *D.Clauses[C];
      CurClause = &Cl;
      GState S;
      for (size_t I = 0; I < Cl.Head.size(); ++I) {
        closures(Cl.Head[I]);
        if (P->In[I]) {
          makeGround(Cl.Head[I], S);
        }
      }
      walk(P->Bodies[C], S);
      if (S.Unreachable) {
        continue;
      }
      for (size_t I = 0; I < Cl.Head.size(); ++I) {
        Out[I] = Out[I] && ground(Cl.Head[I], S);
      }
    }
    if (D.Table) { // the answers are those of its clauses
      Out = get(D.Table, P->In)->Out;
    }
    for (size_t I = 0; I < Out.size(); ++I) {
      Out[I] = P->In[I] || (Out[I] && P->Out[I]);
    }
    if (Out != P->Out || P->NewReqs != P->Reqs) {
      P->Out = Out;
      P->Reqs = P->NewReqs;
      for (Proc *C : P->Callers) {
        enqueue(C);
      }
    }
    Current = nullptr;
    CurClause = nullptr;
  }

  // ---- at most one solution --------------------------------------------------

  static bool distinct(const TermP &A, const TermP &B) {
    if (A->K == Term::Var || B->K == Term::Var) {
      return false;
    }
    if (A->K != B->K) {
      return true;
    }
    switch (A->K) {
    case Term::Int:
      return A->I != B->I;
    case Term::Float:
      return A->F != B->F;
    case Term::String:
      return A->Name != B->Name;
    case Term::Functor:
      if (A->R == Term::RClosure || B->R == Term::RClosure) {
        return false;
      }
      if (A->Name != B->Name || A->Args.size() != B->Args.size()) {
        return true;
      }
      // the same constructor: distinct if some arguments are (no ground value
      // matches both). Only for constructors, not for terms still to be computed.
      if ((A->R != Term::RNone && A->R != Term::RCtor) || (B->R != Term::RNone && B->R != Term::RCtor)) {
        return false;
      }
      for (size_t I = 0; I < A->Args.size(); ++I) {
        if (distinct(A->Args[I], B->Args[I])) {
          return true;
        }
      }
      return false;
    default:
      return false;
    }
  }

  bool exclusive(const Clause &X, const Clause &Y, const Pattern &In) {
    for (size_t I = 0; I < In.size(); ++I) {
      if (In[I] && distinct(X.Head[I], Y.Head[I])) {
        return true;
      }
    }
    return false;
  }

  // ---- exclusive by the result of a call -------------------------------------
  //
  // Two clauses also exclude one another when each calls the same procedure,
  // which has at most one solution, on the same ground inputs, and tests its
  // result against different constructors:
  //
  //   val(M, S, P, D) :- kst(M, S, K), K = kstate(_, _, _, _, V), ...
  //   val(M, S, P, D) :- kst(M, S, K), K = mkstate(_, _, _, _, _, V), ...
  //
  // The same inputs give the same single result, which cannot match both. The
  // result must be a new variable at the call: kst(M, S, kstate(...)) passes the
  // pattern in, and a callee that commits (once) may then find another result.

  static bool mentions(const TermP &T, const std::string &V) {
    if (!T) {
      return false;
    }
    if (T->K == Term::Var) {
      return T->Name == V;
    }
    for (auto &A : T->Args) {
      if (mentions(A, V)) {
        return true;
      }
    }
    return false;
  }

  static bool mentions(const GoalP &G, const std::string &V) {
    if (G->K == Goal::Assume || G->K == Goal::NewVars ||
        std::find(G->Vars.begin(), G->Vars.end(), V) != G->Vars.end()) {
      return true; // conservatively
    }
    if (mentions(G->A, V) || mentions(G->B, V)) {
      return true;
    }
    for (auto &A : G->Args) {
      if (mentions(A, V)) {
        return true;
      }
    }
    for (auto &S : G->Sub) {
      if (mentions(S, V)) {
        return true;
      }
    }
    for (auto &B : G->Branches) {
      if (mentions(B.Chan, V) || mentions(B.Msg, V) || mentions(B.Body, V)) {
        return true;
      }
    }
    return false;
  }

  static std::vector<GoalP> topGoals(const GoalP &G) {
    if (G->K == Goal::Conj) {
      std::vector<GoalP> R;
      for (auto &S : G->Sub) {
        auto T = topGoals(S);
        R.insert(R.end(), T.begin(), T.end());
      }
      return R;
    }
    return {G};
  }

  // A and B, arguments of calls in the clauses X and Y, have the same ground
  // value: the same input argument of the heads, the same constant, or the same
  // constructor with equal arguments.
  static bool sameInput(const Clause &X, const TermP &A, const Clause &Y, const TermP &B, const Pattern &In) {
    if (!A || !B) {
      return false;
    }
    if (A->K == Term::Var && B->K == Term::Var) {
      for (size_t I = 0; I < In.size(); ++I) {
        if (In[I] && X.Head[I]->K == Term::Var && Y.Head[I]->K == Term::Var && X.Head[I]->Name == A->Name &&
            Y.Head[I]->Name == B->Name) {
          return true;
        }
      }
      return false;
    }
    if (A->K != B->K || A->Args.size() != B->Args.size()) {
      return false;
    }
    switch (A->K) {
    case Term::Int:
      return A->I == B->I;
    case Term::Float:
      return A->F == B->F;
    case Term::String:
      return A->Name == B->Name;
    case Term::Functor:
      if (A->Name != B->Name || A->R == Term::RClosure || B->R == Term::RClosure) {
        return false;
      }
      if (!A->Args.empty() &&
          ((A->R != Term::RNone && A->R != Term::RCtor) || (B->R != Term::RNone && B->R != Term::RCtor))) {
        return false;
      }
      for (size_t K = 0; K < A->Args.size(); ++K) {
        if (!sameInput(X, A->Args[K], Y, B->Args[K], In)) {
          return false;
        }
      }
      return true;
    default:
      return false;
    }
  }

  // In the goals Gs after the call at C, a test V = T (or T = V): T
  static TermP testOf(const std::vector<GoalP> &Gs, size_t C, const std::string &V) {
    for (size_t K = C + 1; K < Gs.size(); ++K) {
      const Goal &G = *Gs[K];
      if (G.K == Goal::Unify) {
        if (G.A->K == Term::Var && G.A->Name == V && !mentions(G.B, V)) {
          return G.B;
        }
        if (G.B->K == Term::Var && G.B->Name == V && !mentions(G.A, V)) {
          return G.A;
        }
      }
    }
    return nullptr;
  }

  // Expand variables inside T using subsequent V = U unifications (bounded depth)
  // so nested body tests (e.g. K = pair(A, _), A = true vs A = false) can be
  // compared by distinct().
  static TermP expandTests(const std::vector<GoalP> &Gs, size_t C, const TermP &T, int Depth = 4) {
    if (!T || Depth <= 0) {
      return T;
    }
    if (T->K == Term::Var && T->Name != "_") {
      if (TermP Sub = testOf(Gs, C, T->Name)) {
        return expandTests(Gs, C, Sub, Depth - 1);
      }
      return T;
    }
    if (T->K == Term::Functor && !T->Args.empty() && (T->R == Term::RNone || T->R == Term::RCtor)) {
      auto Copy = std::make_shared<Term>(*T);
      bool Changed = false;
      for (auto &Arg : Copy->Args) {
        TermP Next = expandTests(Gs, C, Arg, Depth - 1);
        if (Next.get() != Arg.get()) {
          Arg = Next;
          Changed = true;
        }
      }
      return Changed ? Copy : T;
    }
    return T;
  }

  // Is the I-th goal of Gs, in the clause Cl, a call whose arguments are each
  // an input (In of the callee) or a new variable? The new variables, by position.
  bool resultCall(const Clause &Cl, const std::vector<GoalP> &Gs, size_t I, std::vector<std::string> &New) {
    const GoalP &G = Gs[I];
    if (G->K != Goal::Call) {
      return false;
    }
    auto It = CallProc.find(G.get());
    if (It == CallProc.end() || !It->second->AMO) {
      return false;
    }
    Proc *C = It->second;
    New.assign(G->Args.size(), "");
    for (size_t A = 0; A < G->Args.size(); ++A) {
      if (C->In[A]) {
        continue;
      }
      const TermP &T = G->Args[A];
      if (T->K != Term::Var || !C->Out[A]) {
        return false;
      }
      for (auto &H : Cl.Head) {
        if (mentions(H, T->Name)) {
          return false;
        }
      }
      for (size_t K = 0; K < I; ++K) {
        if (mentions(Gs[K], T->Name)) {
          return false;
        }
      }
      for (size_t B = 0; B < A; ++B) {
        if (New[B] == T->Name) {
          return false;
        }
      }
      New[A] = T->Name;
    }
    return true;
  }

  bool bodyExclusive(Proc *P, size_t I, size_t J) {
    const Clause &X = *P->P->Clauses[I], &Y = *P->P->Clauses[J];
    auto Xs = topGoals(P->Bodies[I]), Ys = topGoals(P->Bodies[J]);
    std::vector<std::string> NX, NY;
    for (size_t A = 0; A < Xs.size(); ++A) {
      if (!resultCall(X, Xs, A, NX)) {
        continue;
      }
      for (size_t B = 0; B < Ys.size(); ++B) {
        Proc *C = CallProc.find(Xs[A].get())->second; // resultCall found it
        auto YC = CallProc.find(Ys[B].get());
        if (YC == CallProc.end() || YC->second != C || !resultCall(Y, Ys, B, NY)) {
          continue;
        }
        bool Same = true;
        for (size_t K = 0; K < C->In.size() && Same; ++K) {
          Same = !C->In[K] || sameInput(X, Xs[A]->Args[K], Y, Ys[B]->Args[K], P->In);
        }
        if (!Same) {
          continue;
        }
        for (size_t K = 0; K < C->In.size(); ++K) {
          if (C->In[K]) {
            continue;
          }
          TermP TX = expandTests(Xs, A, testOf(Xs, A, NX[K])), TY = expandTests(Ys, B, testOf(Ys, B, NY[K]));
          if (TX && TY && distinct(TX, TY)) {
            return true;
          }
        }
      }
    }
    return false;
  }

  // True if goal G1 in clause X and goal G2 in clause Y are the exact same
  // ground call (same predicate, same ground input/constant arguments).
  static bool sameGroundCall(const Clause &X, const GoalP &G1, const Clause &Y, const GoalP &G2, const Pattern &In) {
    if (!G1 || !G2 || G1->K != Goal::Call || G2->K != Goal::Call) {
      return false;
    }
    if (!G1->Pred || G1->Pred != G2->Pred || G1->Args.size() != G2->Args.size()) {
      return false;
    }
    for (size_t K = 0; K < G1->Args.size(); ++K) {
      if (!sameInput(X, G1->Args[K], Y, G2->Args[K], In)) {
        return false;
      }
    }
    return true;
  }

  // Two clauses exclude each other if one requires a ground call G and the
  // other requires not(G).
  bool guardExclusive(Proc *P, size_t I, size_t J) {
    const Clause &X = *P->P->Clauses[I], &Y = *P->P->Clauses[J];
    auto Xs = topGoals(P->Bodies[I]), Ys = topGoals(P->Bodies[J]);
    for (auto &GX : Xs) {
      for (auto &GY : Ys) {
        if (GX->K == Goal::Not && GX->Sub.size() == 1 && sameGroundCall(X, GX->Sub[0], Y, GY, P->In)) {
          return true;
        }
        if (GY->K == Goal::Not && GY->Sub.size() == 1 && sameGroundCall(X, GX, Y, GY->Sub[0], P->In)) {
          return true;
        }
      }
    }
    return false;
  }

  // The clauses I and J of P exclude one another
  bool pairExclusive(Proc *P, size_t I, size_t J) {
    return exclusive(*P->P->Clauses[I], *P->P->Clauses[J], P->In) || bodyExclusive(P, I, J) || guardExclusive(P, I, J);
  }

  // The Reqs of the procedure called by G are met at G
  bool sitesMet(const GoalP &G, bool Cond) {
    auto It = HOSites.find(G.get());
    if (It == HOSites.end()) {
      return true; // no Reqs
    }
    for (auto &Site : It->second) {
      bool Met = Site.K == HOSite::ByForeign || (Site.K == HOSite::ByProc && Site.Sh->AMO) ||
                 (Site.K == HOSite::Inherited && Cond);
      if (!Met) {
        return false;
      }
    }
    return true;
  }

  // Cond: for AMOIf, where the closure parameters count as having at most one
  // solution (their Reqs say so)
  bool goalAMO(const GoalP &G, bool Cond = false) {
    switch (G->K) {
    case Goal::True:
    case Goal::NewVars:
    case Goal::Fail:
    case Goal::Unify:
    case Goal::Not:
      return true;
    case Goal::Call: {
      if (G->Pred && !G->Pred->Foreign.empty()) {
        return atMostOne(G->CallDet);
      }
      auto It = CallProc.find(G.get());
      if (It == CallProc.end()) {
        return false;
      }
      return It->second->AMO || (It->second->AMOIf && sitesMet(G, Cond));
    }
    case Goal::HOCall:
      return G->Name == "$apply" || (Cond && ParamCalls.count(G.get()));
    case Goal::Conj:
    case Goal::Some:
    case Goal::Pi:
    case Goal::ParConj:
      for (auto &S : G->Sub) {
        if (!goalAMO(S, Cond)) {
          return false;
        }
      }
      return true;
    case Goal::Disj:
      return G->Sub.size() <= 1 && (G->Sub.empty() || goalAMO(G->Sub[0], Cond));
    case Goal::ITE:
      return goalAMO(G->Sub[1], Cond) && goalAMO(G->Sub[2], Cond);
    case Goal::Assume:
      return goalAMO(G->Sub[0], Cond);
    case Goal::Select:
      for (auto &B : G->Branches) {
        if (!goalAMO(B.Body, Cond)) {
          return false;
        }
      }
      return true;
    }
    return false;
  }

  // For a tabled predicate, the procedure of its clauses; else P
  Proc *clausesOf(Proc *P) { return P->P->Table ? get(P->P->Table, P->In, P->Shadow) : P; }

  bool procAMO(Proc *P, bool Cond = false) {
    PredDecl &D = *P->P;
    if (D.Table) {
      return Cond ? clausesOf(P)->AMOIf : clausesOf(P)->AMO;
    }
    if (D.Dynamic) {
      return false;
    }
    for (size_t I = 0; I < D.Clauses.size(); ++I) {
      for (size_t J = I + 1; J < D.Clauses.size(); ++J) {
        if (!pairExclusive(P, I, J)) {
          return false;
        }
      }
      if (!goalAMO(P->Bodies[I], Cond)) {
        return false;
      }
    }
    return true;
  }

  // ---- why a procedure may have several solutions (for --dump) ---------------

  static std::string modeStr(const Pattern &In) {
    std::string S;
    for (size_t I = 0; I < In.size(); ++I) {
      S += (I ? ", " : "") + std::string(In[I] ? "in" : "out");
    }
    return S;
  }

  // The first goal in G that may have several solutions, described; "" if
  // there is none. With Skip, calls of Skip itself are passed over, so that a
  // recursive call does not hide the cause.
  std::string whyGoal(const GoalP &G, int Line, Proc *Skip) {
    if (G->Line) {
      Line = G->Line;
    }
    // What, at its line, may have several solutions, and Detail
    auto At = [&](const std::string &What, const std::string &Detail = "") {
      return What + (Line ? " at line " + std::to_string(Line) : "") + " may have several solutions" +
             (Detail.empty() ? "" : " (" + Detail + ")");
    };
    switch (G->K) {
    case Goal::Call: {
      if (goalAMO(G)) {
        return "";
      }
      if (G->Pred && !G->Pred->Foreign.empty()) {
        return At("the call " + G->str(), std::string("declared ") + detName(G->CallDet));
      }
      auto It = CallProc.find(G.get());
      if (It == CallProc.end()) {
        return At("the call " + G->str());
      }
      if (It->second == Skip) {
        return "";
      }
      Proc *C = It->second;
      std::string Detail = C->P->id() + "(" + modeStr(C->In) + ") is nondet";
      auto Sites = HOSites.find(G.get());
      if (C->AMOIf && Sites != HOSites.end()) {
        // nondet only through a closure passed to it: which one
        size_t K = 0;
        for (auto &[Param, Pat] : C->Reqs) {
          const HOSite &Site = Sites->second[K++];
          std::string Arg = "argument " + std::to_string(Param + 1);
          if (Site.K == HOSite::ByProc && !Site.Sh->AMO) {
            return At("the call " + G->str(), Detail + " with its " + Arg + ", " + Site.Sh->P->id() + "(" +
                                                   modeStr(Site.Sh->In) + "), which is nondet");
          }
          if (Site.K == HOSite::Unmet || (Site.K == HOSite::Inherited)) {
            return At("the call " + G->str(), Detail + " unless its " + Arg +
                                                   " is a closure with at most one solution, written at the call");
          }
        }
      }
      return At("the call " + G->str(), Detail);
    }
    case Goal::HOCall:
      return goalAMO(G) ? "" : At("the call of the predicate value " + G->Args[0]->str());
    case Goal::Disj:
      if (G->Sub.size() > 1) {
        return At("the disjunction (;)", "one for each branch that succeeds");
      }
      return G->Sub.empty() ? "" : whyGoal(G->Sub[0], Line, Skip);
    case Goal::Conj:
    case Goal::Some:
    case Goal::Pi:
    case Goal::ParConj:
    case Goal::Assume:
      for (auto &S : G->Sub) {
        std::string W = whyGoal(S, Line, Skip);
        if (!W.empty()) {
          return W;
        }
      }
      return "";
    case Goal::ITE:
      for (int I : {1, 2}) {
        std::string W = whyGoal(G->Sub[I], Line, Skip);
        if (!W.empty()) {
          return W;
        }
      }
      return "";
    case Goal::Select:
      for (auto &B : G->Branches) {
        std::string W = whyGoal(B.Body, Line, Skip);
        if (!W.empty()) {
          return W;
        }
      }
      return "";
    default:
      return "";
    }
  }

  bool goalALO(const GoalP &G) {
    if (!G) return false;
    switch (G->K) {
    case Goal::True:
      return true;
    case Goal::Fail:
    case Goal::Not:
    case Goal::Select:
    case Goal::ParConj:
    case Goal::HOCall:
      return false;
    case Goal::Conj:
      for (auto &S : G->Sub) {
        if (!goalALO(S)) return false;
      }
      return true;
    case Goal::Disj:
      for (auto &S : G->Sub) {
        if (goalALO(S)) return true;
      }
      return false;
    case Goal::ITE:
      // Sound: either condition is ALO and then is ALO, or both then and else are ALO.
      if (G->Sub.size() < 3) return false;
      return (goalALO(G->Sub[0]) && goalALO(G->Sub[1])) || (goalALO(G->Sub[1]) && goalALO(G->Sub[2]));
    case Goal::Some:
    case Goal::Pi:
    case Goal::NewVars:
    case Goal::Assume:
      return !G->Sub.empty() && goalALO(G->Sub[0]);
    case Goal::Unify:
      // Unifying with an unbound side (not ground before the call) succeeds.
      return !G->GroundA || !G->GroundB;
    case Goal::Call: {
      if (!G->Pred) return false;
      if (!G->Pred->Foreign.empty()) {
        auto It = std::find_if(G->Pred->Modes.begin(), G->Pred->Modes.end(),
                               [&](const ProcMode &PM) { return PM.Index == G->ModeIx; });
        if (It != G->Pred->Modes.end()) {
          return It->D == Det::Det || It->D == Det::Multi;
        }
        return false;
      }
      auto It = CallProc.find(G.get());
      return It != CallProc.end() && It->second && It->second->ALO;
    }
    }
    return false;
  }

  // Conservative: a clause is unconditional iff every input head argument is a
  // distinct bare variable (no constructor match, no repeated variable).
  bool clauseUnconditional(const Clause &C, const Pattern &In) {
    std::set<std::string> Seen;
    for (size_t I = 0; I < C.Head.size() && I < In.size(); ++I) {
      if (!In[I]) continue;
      if (!C.Head[I] || C.Head[I]->K != Term::Var) return false;
      if (C.Head[I]->Name == "_") continue;
      if (!Seen.insert(C.Head[I]->Name).second) return false;
    }
    return true;
  }

  // Sound conservative check: true iff goal G can never succeed.
  bool goalAlwaysFails(const GoalP &G) {
    if (!G) return false;
    switch (G->K) {
    case Goal::Fail:
      return true;
    case Goal::Conj:
      for (auto &S : G->Sub) {
        if (goalAlwaysFails(S)) return true;
      }
      return false;
    case Goal::Disj:
      if (G->Sub.empty()) return true;
      for (auto &S : G->Sub) {
        if (!goalAlwaysFails(S)) return false;
      }
      return true;
    case Goal::ITE:
      if (G->Sub.size() < 3) return false;
      return (goalAlwaysFails(G->Sub[0]) && goalAlwaysFails(G->Sub[2])) ||
             (goalAlwaysFails(G->Sub[1]) && goalAlwaysFails(G->Sub[2]));
    case Goal::Some:
    case Goal::Pi:
    case Goal::NewVars:
    case Goal::Assume:
      return !G->Sub.empty() && goalAlwaysFails(G->Sub[0]);
    case Goal::Call:
      if (G->Pred && !G->Pred->Foreign.empty()) {
        return G->CallDet == Det::Failure || G->CallDet == Det::Erroneous;
      }
      return false;
    default:
      return false;
    }
  }

  bool procAlwaysFails(Proc *P) {
    if (!P || !P->P || P->P->Dynamic || !P->P->Foreign.empty()) return false;
    P = clausesOf(P);
    for (size_t I = 0; I < P->Bodies.size(); ++I) {
      if (!goalAlwaysFails(P->Bodies[I])) return false;
    }
    return true;
  }

  // True if clause C matches constructor Ct unconditionally at input ArgI,
  // with all other input arguments and Ct's sub-arguments being distinct vars.
  bool clauseMatchesCtor(const Clause &C, const Pattern &In, size_t ArgI, const Ctor &Ct) {
    if (ArgI >= C.Head.size() || !C.Head[ArgI]) return false;
    std::set<std::string> Seen;
    for (size_t I = 0; I < C.Head.size() && I < In.size(); ++I) {
      if (!In[I] || I == ArgI) continue;
      if (!C.Head[I] || C.Head[I]->K != Term::Var) return false;
      if (C.Head[I]->Name != "_" && !Seen.insert(C.Head[I]->Name).second) return false;
    }
    const TermP &T = C.Head[ArgI];
    if (T->K != Term::Functor || (T->R != Term::RNone && T->R != Term::RCtor)) return false;
    std::string TName = T->Name;
    if (auto Dot = TName.rfind('.'); Dot != std::string::npos) TName = TName.substr(Dot + 1);
    std::string CName = Ct.Name;
    if (auto Dot = CName.rfind('.'); Dot != std::string::npos) CName = CName.substr(Dot + 1);
    if (TName != CName || T->Args.size() != Ct.Args.size()) return false;
    for (const auto &Sub : T->Args) {
      if (!Sub || Sub->K != Term::Var) return false;
      if (Sub->Name != "_" && !Seen.insert(Sub->Name).second) return false;
    }
    return true;
  }

  bool procALO(Proc *P) {
    if (!P || !P->P || !P->P->Foreign.empty()) return false;
    if (P->P->Table) return clausesOf(P)->ALO;
    PredDecl &D = *P->P;
    for (size_t I = 0; I < D.Clauses.size() && I < P->Bodies.size(); ++I) {
      if (clauseUnconditional(*D.Clauses[I], P->In) && goalALO(P->Bodies[I])) {
        return true;
      }
    }
    // Exhaustive constructor coverage on any single input argument of a DU kind.
    for (size_t ArgI = 0; ArgI < P->In.size() && ArgI < D.ArgTypes.size(); ++ArgI) {
      if (!P->In[ArgI]) continue;
      TypeP Ty = expandType(D.ArgTypes[ArgI]);
      if (!Ty || Ty->K != Type::Con) continue;
      TypeDef *TD = typeDefByName(Ty->Name);
      if (!TD || TD->K != TypeDef::DU || TD->Ctors.empty()) continue;
      bool AllCovered = true;
      for (const auto &Ct : TD->Ctors) {
        bool Covered = false;
        for (size_t I = 0; I < D.Clauses.size() && I < P->Bodies.size(); ++I) {
          if (clauseMatchesCtor(*D.Clauses[I], P->In, ArgI, *Ct) && goalALO(P->Bodies[I])) {
            Covered = true;
            break;
          }
        }
        if (!Covered) {
          AllCovered = false;
          break;
        }
      }
      if (AllCovered) return true;
    }
    return false;
  }

  // ---- cannot fail ---------------------------------------------------------------

  // The variables of a clause that have been seen; any other is new, and unbound
  using Names = std::set<std::string>;
  static bool isNew(const TermP &T, const Names &Seen) {
    return T->K == Term::Var && (T->Name == "_" || !Seen.count(T->Name));
  }
  static void see(const TermP &T, Names &Seen) {
    if (!T) {
      return;
    }
    if (T->K == Term::Var) {
      Seen.insert(T->Name);
    }
    for (auto &A : T->Args) {
      see(A, Seen);
    }
  }
  static void see(const GoalP &G, Names &Seen) {
    if (!G) {
      return;
    }
    for (auto *T : {&G->A, &G->B}) {
      see(*T, Seen);
    }
    for (auto &A : G->Args) {
      see(A, Seen);
    }
    for (auto &S : G->Sub) {
      see(S, Seen);
    }
    for (auto &B : G->Branches) {
      see(B.Chan, Seen);
      see(B.Msg, Seen);
      see(B.Body, Seen);
    }
    for (auto &A : G->Assumed) {
      see(A.Closure, Seen);
      see(A.Head, Seen);
      see(A.Body, Seen);
      for (auto &K : A.Keys) {
        see(K, Seen);
      }
    }
  }
  // A pattern that every value of its type has: new variables, and constructors that are
  // the only one of their kind. Its variables are added to Seen
  static bool alwaysMatches(const TermP &T, Names &Seen) {
    if (isNew(T, Seen)) {
      see(T, Seen);
      return true;
    }
    return T->K == Term::Functor && T->R == Term::RCtor && T->Ct && T->Ct->Owner && T->Ct->Owner->K == TypeDef::DU &&
           T->Ct->Owner->Ctors.size() == 1 &&
           std::all_of(T->Args.begin(), T->Args.end(), [&](auto &A) { return alwaysMatches(A, Seen); });
  }
  bool matchesAnything(const TermP &T, const TermP &Other, const Names &Seen) {
    Names S = Seen;
    see(Other, S); // X = f X does not count
    return alwaysMatches(T, S);
  }

  // Does G certainly not fail, when the variables in Seen are not new? Then those of G are seen
  bool goalNoFail(const GoalP &G, Names &Seen) {
    if (!G) {
      return false;
    }
    bool Ok = noFail(G, Seen);
    see(G, Seen);
    return Ok;
  }
  // The arguments of a call that are not input are different new variables
  static bool newResults(const std::vector<TermP> &Args, const std::function<bool(size_t)> &In, const Names &Seen) {
    Names S = Seen;
    for (size_t I = 0; I < Args.size(); ++I) {
      if (In(I)) {
        see(Args[I], S);
      }
    }
    for (size_t I = 0; I < Args.size(); ++I) {
      if (!In(I)) {
        if (!isNew(Args[I], S)) {
          return false;
        }
        see(Args[I], S);
      }
    }
    return true;
  }
  bool noFail(const GoalP &G, const Names &Before) {
    Names Seen = Before;
    switch (G->K) {
    case Goal::True:
    case Goal::NewVars:
      return true;
    case Goal::Conj:
      return std::all_of(G->Sub.begin(), G->Sub.end(), [&](auto &S) { return goalNoFail(S, Seen); });
    case Goal::Disj: // what a branch has bound is undone before the next one
      return std::any_of(G->Sub.begin(), G->Sub.end(), [&](auto &S) { return noFail(S, Before); });
    case Goal::ITE: {
      if (G->Sub.size() < 3) {
        return false;
      }
      bool If = goalNoFail(G->Sub[0], Seen);
      return noFail(G->Sub[1], Seen) && (If || noFail(G->Sub[2], Before));
    }
    case Goal::Some:
    case Goal::Assume:
      if (G->K == Goal::Assume) {
        for (auto &A : G->Assumed) {
          see(A.Closure, Seen);
        }
      }
      return !G->Sub.empty() && noFail(G->Sub[0], Seen);
    case Goal::Unify:
      return matchesAnything(G->A, G->B, Before) || matchesAnything(G->B, G->A, Before);
    case Goal::Call: {
      if (!G->Pred) {
        return false;
      }
      if (!G->Pred->Foreign.empty()) {
        if (G->ModeIx < 0 || (size_t)G->ModeIx >= G->Pred->Modes.size()) {
          return false;
        }
        const ProcMode &PM = G->Pred->Modes[(size_t)G->ModeIx];
        return (PM.D == Det::Det || PM.D == Det::Multi || PM.D == Det::Erroneous) &&
               newResults(G->Args, [&](size_t I) { return PM.Args[I].In; }, Before);
      }
      auto It = CallProc.find(G.get());
      return It != CallProc.end() && It->second->NoFail &&
             newResults(G->Args, [&](size_t I) { return (bool)It->second->In[I]; }, Before);
    }
    case Goal::Fail:
    case Goal::Not:
    case Goal::Pi: // a new constant cannot be the value of an older variable
    case Goal::ParConj:
    case Goal::Select:
    case Goal::HOCall:
      return false;
    }
    return false;
  }

  // The variables of the head of a clause that are not new in its body: a result that is
  // a variable of its own is
  static Names headNames(const Proc *P, size_t Clause) {
    const auto &Head = P->P->Clauses[Clause]->Head;
    Names Seen, Twice;
    for (size_t A = 0; A < Head.size(); ++A) {
      if (P->In[A] || Head[A]->K != Term::Var) {
        see(Head[A], Seen);
      } else if (!Twice.insert(Head[A]->Name).second) {
        Seen.insert(Head[A]->Name);
      }
    }
    return Seen;
  }

  bool procNoFail(Proc *P) {
    PredDecl &D = *P->P;
    if (!D.Foreign.empty() || D.Dynamic || D.Table || D.Tabled) {
      return false;
    }
    std::vector<const Clause *> Good; // whose bodies do not fail
    for (size_t I = 0; I < D.Clauses.size() && I < P->Bodies.size(); ++I) {
      const Clause &C = *D.Clauses[I];
      if (noFail(P->Bodies[I], headNames(P, I))) {
        Good.push_back(&C);
      }
    }
    return coverAll(Good, P->In);
  }

  // ---- buffers: a goal that fails has changed nothing -----------------------------
  //
  // put changes a buffer in place, and failure does not undo it. So the compiler refuses
  // a program in which one could be told: where a goal fails after a change and another
  // goal, tried instead, finds the buffer changed. The other goal has the buffer only if
  // the buffer was made before the choice between the two. Hence, in each clause:
  //
  //  - After a change, no goal may fail, unless the failure leaves the scope of the
  //    buffer (of a with_buffer in this clause), or goes to an alternative that was
  //    there before the change, in a condition that makes no change itself.
  //  - No change may follow a goal, in the scope of the buffer, that may have several
  //    solutions, nor stand in a branch of ; or a clause that others can follow: a
  //    later failure would go back there.
  //
  // For a buffer that is an argument the scope is not known, so that a failure of the
  // clause counts. Buffers are in no term and in no closure (buffers.cc), so that all
  // the goals that have one are seen here.

  std::map<Proc *, std::set<size_t>> Writes; // the arguments that a procedure changes
  std::set<std::pair<std::string, int>> SaidWrites;

  struct Change {
    std::string By; // the call
    int Line;
  };
  using Changes = std::map<std::string, Change>; // by buffer
  struct BState {
    Changes Changed, Chosen; // Chosen: the goal with several solutions since the buffer is there
    std::set<std::string> Alive;
    Names Seen;
  };

  // The arguments that the call G changes
  std::set<size_t> writes(const GoalP &G) {
    if (G->K != Goal::Call || !G->Pred) {
      return {};
    }
    if (G->Pred->Foreign == "edoxa_buf_put" || G->Pred->Foreign == "edoxa_buf_load" ||
        G->Pred->Foreign == "edoxa_buf_of_big") {
      return {2};
    }
    auto It = CallProc.find(G.get());
    auto W = It == CallProc.end() ? Writes.end() : Writes.find(It->second);
    return W == Writes.end() ? std::set<size_t>{} : W->second;
  }
  void writesOf(const GoalP &G, std::set<std::string> &Out) {
    for (size_t I : writes(G)) {
      Out.insert(G->Args[I]->Name);
    }
    for (auto &S : G->Sub) {
      writesOf(S, Out);
    }
    for (auto &B : G->Branches) {
      writesOf(B.Body, Out);
    }
  }

  // Without the numbers that buffers.cc gives to variables: X$3
  static std::string shown(const std::string &S) {
    std::string R;
    for (size_t I = 0; I < S.size(); ++I) {
      if (S[I] == '$' && I + 1 < S.size() && isdigit((unsigned char)S[I + 1])) {
        while (I + 1 < S.size() && isdigit((unsigned char)S[I + 1])) {
          ++I;
        }
      } else {
        R += S[I];
      }
    }
    return R;
  }
  static std::string at(int Line) { return Line ? " at line " + std::to_string(Line) : ""; }

  // The first goal in G that may fail; but a call of Skip, which may fail because of
  // another goal, is passed over
  std::string whyFails(const GoalP &G, Names &Seen, int Line, Proc *Skip) {
    Line = G->Line ? G->Line : Line;
    auto It = CallProc.find(G.get());
    if (Skip && It != CallProc.end() && It->second == Skip) {
      return "";
    }
    if (G->K == Goal::Conj || G->K == Goal::Some || G->K == Goal::Assume) {
      for (auto &S : G->Sub) {
        if (!noFail(S, Seen)) {
          std::string W = whyFails(S, Seen, Line, Skip);
          if (!W.empty()) {
            return W;
          }
        }
        see(S, Seen);
      }
      return "";
    }
    if (G->K == Goal::ITE && G->Sub.size() == 3) {
      Names Then = Seen, Else = Seen;
      see(G->Sub[0], Then);
      std::string W = noFail(G->Sub[1], Then) ? "" : whyFails(G->Sub[1], Then, Line, Skip);
      return !W.empty() || noFail(G->Sub[2], Else) ? W : whyFails(G->Sub[2], Else, Line, Skip);
    }
    return (G->K == Goal::Fail ? "fail" : G->str()) + at(Line);
  }
  std::string whyFails(const GoalP &G, const Names &Seen) {
    auto It = CallProc.find(G.get());
    if (It == CallProc.end()) {
      return "";
    }
    Proc *P = It->second;
    if (P->NoFail) {
      return "a result of it could have a value already";
    }
    std::string Missing = P->P->Dynamic ? "" : missingCases(*P->P, P->In);
    if (!Missing.empty()) {
      return "it has no clause for " + Missing;
    }
    for (Proc *Skip : {P, (Proc *)nullptr}) {
      for (size_t I = 0; I < P->Bodies.size(); ++I) {
        Names S = headNames(P, I);
        std::string W = noFail(P->Bodies[I], S) ? "" : whyFails(P->Bodies[I], S, P->P->Clauses[I]->Line, Skip);
        if (!W.empty()) {
          return "in it, " + W + " may fail";
        }
      }
    }
    return "";
  }

  struct BufferCheck {
    const std::string &File;
    int Line = 0;
  };
  void refuse(const BufferCheck &K, int Line, const std::string &Msg) {
    if (SaidWrites.insert({K.File, Line}).second) {
      LogErrorAt(K.File, Line, shown(Msg) + (SaidWrites.size() > 1 ? "" : "\n  (a buffer keeps its changes when a goal fails, so no goal may "
                                                                           "fail after a change while the buffer is still in use)"));
    }
  }
  static std::string changed(const std::string &V, const Change &C) {
    return "the change of the buffer " + shown(V) + at(C.Line) + " (" + C.By + ")";
  }

  // The goal G, described by What, may fail
  void fails(const BufferCheck &K, const std::string &What, int Line, const std::string &Why, const BState &S,
             const std::set<std::string> &Outer) {
    for (auto &[V, C] : S.Changed) {
      if (Outer.count(V)) {
        refuse(K, Line, What + (What == "this goal" ? " fails after " : " may fail after ") + changed(V, C) + (Why.empty() ? "" : ":\n  " + Why));
        return;
      }
    }
  }
  static void chosen(const std::string &By, int Line, BState &S) {
    for (auto &V : S.Alive) {
      S.Chosen.insert({V, {By, Line}});
    }
  }

  // Outer: the buffers that exist where the program goes on if G fails
  void checkWrites(BufferCheck &K, const GoalP &G, BState &S, const std::set<std::string> &Outer) {
    int L = K.Line = G->Line ? G->Line : K.Line;
    switch (G->K) {
    case Goal::True:
    case Goal::NewVars:
      return;
    case Goal::Conj:
    case Goal::Assume:
      if (G->K == Goal::Assume) {
        for (auto &A : G->Assumed) {
          see(A.Closure, S.Seen);
        }
      }
      for (auto &X : G->Sub) {
        checkWrites(K, X, S, Outer);
      }
      return;
    case Goal::Pi:
      for (auto &X : G->Sub) {
        checkWrites(K, X, S, Outer);
      }
      fails(K, "pi", L, "the new constant could be the value of a variable from outside", S, Outer);
      return;
    case Goal::Some:
      for (auto &X : G->Sub) {
        checkWrites(K, X, S, Outer);
      }
      for (auto &V : G->Vars) { // the buffer is gone
        S.Alive.erase(V);
        S.Changed.erase(V);
        S.Chosen.erase(V);
      }
      return;
    case Goal::ITE: {
      BState Then = S;
      Then.Changed.clear(); // if the condition fails, only what it has changed matters
      checkWrites(K, G->Sub[0], Then, S.Alive);
      Then.Changed.insert(S.Changed.begin(), S.Changed.end());
      Then.Chosen = S.Chosen; // it is left with its first solution
      bool Always = noFail(G->Sub[0], S.Seen);
      checkWrites(K, G->Sub[1], Then, Outer);
      if (!Always) {
        checkWrites(K, G->Sub[2], S, Outer);
      }
      see(G, S.Seen);
      S.Changed.insert(Then.Changed.begin(), Then.Changed.end());
      S.Chosen.insert(Then.Chosen.begin(), Then.Chosen.end());
      return;
    }
    case Goal::Not: {
      BState In = S;
      In.Changed.clear();
      checkWrites(K, G->Sub[0], In, S.Alive);
      for (auto &[V, C] : In.Changed) {
        if (S.Alive.count(V)) {
          refuse(K, C.Line ? C.Line : L, changed(V, C) + " is in not, which goes on when its goal fails");
        }
      }
      fails(K, G->str(), L, "", S, Outer);
      see(G, S.Seen);
      return;
    }
    case Goal::Disj: {
      BState After = S;
      for (size_t I = 0; I < G->Sub.size(); ++I) {
        bool Last = I + 1 == G->Sub.size();
        BState B = S;
        if (!Last) {
          B.Changed.clear();
        }
        checkWrites(K, G->Sub[I], B, Last ? Outer : S.Alive);
        for (auto &[V, C] : B.Changed) {
          if (!Last && S.Alive.count(V)) {
            refuse(K, C.Line ? C.Line : L,
                   changed(V, C) + " is in a branch of (;), and a later failure would try the next one: write (C -> A ; B)");
          }
        }
        After.Changed.insert(B.Changed.begin(), B.Changed.end());
        After.Chosen.insert(B.Chosen.begin(), B.Chosen.end());
      }
      see(G, After.Seen);
      if (G->Sub.size() > 1) {
        chosen("(;)", L, After);
      }
      S = After;
      return;
    }
    case Goal::Select: {
      BState After = S;
      fails(K, "the choice of a message", L, "", S, Outer);
      for (auto &B : G->Branches) {
        BState T = S;
        see(B.Chan, T.Seen);
        see(B.Msg, T.Seen);
        checkWrites(K, B.Body, T, Outer);
        After.Changed.insert(T.Changed.begin(), T.Changed.end());
        After.Chosen.insert(T.Chosen.begin(), T.Chosen.end());
      }
      see(G, After.Seen);
      S = After;
      return;
    }
    case Goal::Fail:
      fails(K, "this goal", L, "", S, Outer);
      return;
    case Goal::Unify:
    case Goal::HOCall:
    case Goal::ParConj:
    case Goal::Call: {
      std::set<size_t> W = writes(G);
      if (!noFail(G, S.Seen)) {
        std::string Why = whyFails(G, S.Seen);
        fails(K, G->str(), L, Why, S, Outer);
        auto It = CallProc.find(G.get());
        if (!W.empty() && It != CallProc.end() &&
            !newResults(G->Args, [&](size_t I) { return (bool)It->second->In[I]; }, S.Seen)) {
          // its own check takes the results for new variables
          BState T = S;
          for (size_t I : W) {
            T.Changed.insert({G->Args[I]->Name, {G->str(), L}});
          }
          fails(K, G->str(), L, "a result of it could have a value already", T, Outer);
        }
      }
      if (!goalAMO(G)) {
        chosen(G->str(), L, S);
      }
      for (size_t I : W) {
        const std::string &V = G->Args[I]->Name;
        auto C = S.Chosen.find(V);
        if (C != S.Chosen.end()) {
          if (C->second.Line == L && C->second.By == G->str()) {
            refuse(K, L, G->str() + " changes the buffer " + V + " and may have several solutions: a later failure would go back into it");
          }
          refuse(K, L, "the buffer " + shown(V) + " is changed (" + G->str() + ") after a goal that may have several solutions, " +
                           C->second.By + at(C->second.Line) + ": a later failure would go back to it");
        }
        S.Changed.insert({V, {G->str(), L}});
      }
      see(G, S.Seen);
      if (G->Pred && G->Pred->Foreign == "edoxa_buf_new") {
        S.Alive.insert(G->Args[1]->Name);
      }
      return;
    }
    }
  }

  void checkBuffers(Program &Prog, const std::set<Proc *> &Roots) {
    for (bool More = true; More;) {
      More = false;
      for (auto &P : All) {
        for (size_t I = 0; I < P->Bodies.size(); ++I) {
          std::set<std::string> Vs;
          writesOf(P->Bodies[I], Vs);
          auto &Head = P->P->Clauses[I]->Head;
          for (size_t A = 0; !Vs.empty() && A < Head.size(); ++A) {
            if (Head[A]->K == Term::Var && Vs.count(Head[A]->Name)) {
              More |= Writes[P.get()].insert(A).second;
            }
          }
        }
      }
    }
    std::set<Proc *> Run;
    for (Proc *P : Roots) {
      reached(P, Run);
    }
    for (auto &P : All) {
      for (size_t I = 0; Run.count(P.get()) && I < P->Bodies.size(); ++I) {
        const Clause &C = *P->P->Clauses[I];
        std::set<std::string> Vs;
        writesOf(P->Bodies[I], Vs);
        if (Vs.empty()) {
          continue;
        }
        BufferCheck K{C.File, C.Line};
        BState S;
        S.Seen = headNames(P.get(), I);
        for (auto &H : C.Head) {
          if (H->K == Term::Var && Vs.count(H->Name)) {
            S.Alive.insert(H->Name);
          }
        }
        std::set<std::string> Outer = S.Alive;
        for (size_t J = I + 1; !Outer.empty() && J < P->Bodies.size(); ++J) {
          if (!pairExclusive(P.get(), I, J)) {
            refuse(K, C.Line, P->P->Name + " changes the buffer " + shown(*Outer.begin()) + " in this clause, and the clause at line " +
                                  std::to_string(P->P->Clauses[J]->Line) + " can match as well: a later failure would try it");
            break;
          }
        }
        checkWrites(K, P->Bodies[I], S, Outer);
      }
    }
  }

  // Why the procedure P, inferred nondet, may have several solutions
  std::string whyProc(Proc *P) {
    P = clausesOf(P);
    PredDecl &D = *P->P;
    if (D.Dynamic) {
      return "=> may add clauses to it";
    }
    std::string Overlap;
    int Pairs = 0;
    for (size_t I = 0; I < D.Clauses.size(); ++I) {
      for (size_t J = I + 1; J < D.Clauses.size(); ++J) {
        if (!pairExclusive(P, I, J)) {
          if (Pairs++ == 0) {
            Overlap = "the clauses at lines " + std::to_string(D.Clauses[I]->Line) + " and " +
                      std::to_string(D.Clauses[J]->Line) + " can both match";
          }
        }
      }
    }
    if (Pairs) {
      bool AnyIn = std::find(P->In.begin(), P->In.end(), true) != P->In.end();
      Overlap += AnyIn ? ": no input argument has different constants or constructors in them"
                       : ": no argument is input, so nothing tells them apart";
      if (Pairs > 1) {
        Overlap += " (and " + std::to_string(Pairs - 1) + " more pair" + (Pairs > 2 ? "s" : "") + " of clauses)";
      }
      return Overlap;
    }
    for (Proc *Skip : {P, (Proc *)nullptr}) {
      for (size_t I = 0; I < D.Clauses.size(); ++I) {
        std::string W = whyGoal(P->Bodies[I], D.Clauses[I]->Line, Skip);
        if (!W.empty()) {
          return W;
        }
      }
    }
    return "";
  }

  // ---- which mode would tell the clauses apart (for --dump) ------------------

  // Do the clauses of D exclude one another when the arguments In are input?
  // If not, the first pair that does not, in *I and *J.
  bool allExclusive(const PredDecl &D, const Pattern &In, size_t *I = nullptr, size_t *J = nullptr) {
    for (size_t A = 0; A < D.Clauses.size(); ++A) {
      for (size_t B = A + 1; B < D.Clauses.size(); ++B) {
        if (!exclusive(*D.Clauses[A], *D.Clauses[B], In)) {
          if (I) {
            *I = A, *J = B;
          }
          return false;
        }
      }
    }
    return true;
  }

  static std::string argList(const std::vector<size_t> &S) {
    std::string R = S.size() == 1 ? "argument " : "arguments ";
    for (size_t I = 0; I < S.size(); ++I) {
      R += (I == 0 ? "" : I + 1 == S.size() ? " and " : ", ") + std::to_string(S[I] + 1);
    }
    return R;
  }

  // For P, nondet because its clauses overlap: the fewest input arguments
  // that tell the clauses apart ("" when the clauses do not overlap). Only the
  // clause heads are looked at: the bodies may still have several solutions.
  std::string hintProc(Proc *P) {
    P = clausesOf(P);
    PredDecl &D = *P->P;
    size_t N = D.arity();
    if (D.Dynamic || N == 0) {
      return "";
    }
    bool Overlap = false;
    for (size_t I = 0; I < D.Clauses.size() && !Overlap; ++I) {
      for (size_t J = I + 1; J < D.Clauses.size() && !Overlap; ++J) {
        Overlap = !pairExclusive(P, I, J);
      }
    }
    if (!Overlap) {
      return "";
    }
    size_t I = 0, J = 0;
    if (!allExclusive(D, Pattern(N, true), &I, &J)) {
      return "no mode tells apart the heads of the clauses at lines " + std::to_string(D.Clauses[I]->Line) +
             " and " + std::to_string(D.Clauses[J]->Line) +
             ": no argument has different constants or constructors in them";
    }
    // subsets of up to three arguments, smallest first, in order
    for (size_t K = 1; K <= std::min<size_t>(3, N); ++K) {
      std::vector<std::vector<size_t>> Found;
      std::vector<size_t> S(K);
      for (size_t X = 0; X < K; ++X) {
        S[X] = X;
      }
      while (true) {
        Pattern In(N, false);
        for (size_t X : S) {
          In[X] = true;
        }
        if (allExclusive(D, In)) {
          Found.push_back(S);
        }
        // the next subset of size K
        size_t X = K;
        while (X > 0 && S[X - 1] == N - K + X - 1) {
          --X;
        }
        if (X == 0) {
          break;
        }
        ++S[X - 1];
        for (size_t Y = X; Y < K; ++Y) {
          S[Y] = S[Y - 1] + 1;
        }
      }
      if (!Found.empty()) {
        std::string R = "the clauses are told apart when ";
        for (size_t F = 0; F < Found.size(); ++F) {
          R += (F == 0 ? "" : ", or ") + argList(Found[F]) + (K == 1 ? " is input" : " are input");
        }
        return R;
      }
    }
    return "the clauses are told apart only when more than three arguments are input";
  }

  // The calls in G of procedures, by callee
  void callSites(Proc *Caller, const GoalP &G, std::map<Proc *, std::vector<std::pair<Proc *, const Goal *>>> &Sites) {
    if (G->K == Goal::Call) {
      auto It = CallProc.find(G.get());
      if (It != CallProc.end()) {
        Sites[It->second].push_back({Caller, G.get()});
      }
    }
    for (auto &S : G->Sub) {
      callSites(Caller, S, Sites);
    }
    for (auto &B : G->Branches) {
      callSites(Caller, B.Body, Sites);
    }
  }

  // The first call of P from another procedure, described
  static std::string calledBy(Proc *P, const std::vector<std::pair<Proc *, const Goal *>> &Sites) {
    std::vector<std::pair<Proc *, const Goal *>> Other;
    for (auto &S : Sites) {
      if (S.first != P) {
        Other.push_back(S);
      }
    }
    if (Other.empty()) {
      return "";
    }
    auto &[Q, G] = Other.front();
    std::string R = "called in this mode by " + G->str() + (G->Line ? " at line " + std::to_string(G->Line) : "") +
                    ", in " + Q->P->id();
    if (Other.size() > 1) {
      R += " (and " + std::to_string(Other.size() - 1) + " more call" + (Other.size() > 2 ? "s" : "") + ")";
    }
    return R;
  }

  // CallDet of user calls, once the procedures' determinism is known
  void annotate(const GoalP &G) {
    if (G->K == Goal::Call) {
      auto It = CallProc.find(G.get());
      if (It != CallProc.end()) {
        Proc *C = It->second;
        G->CallDet = C->AMO ? Det::Semidet : Det::Nondet;
        if (!C->AMO && !Committed.count(G.get()) && goalAMO(G)) {
          // nondet in general, at most one solution with these closures:
          // commit to it, as once(G) = (G -> true ; fail) does
          auto Inner = std::make_shared<Goal>(*G);
          CallProc[Inner.get()] = C;
          Committed.insert(Inner.get());
          HOSites[Inner.get()] = HOSites[G.get()];
          G->K = Goal::ITE;
          G->Sub = {Inner, Goal::make(Goal::True, G->Line), Goal::make(Goal::Fail, G->Line)};
          G->Args.clear();
          G->Pred = nullptr;
          G->Name.clear();
          CallProc.erase(G.get());
        }
      }
    }
    for (auto &S : G->Sub) {
      annotate(S);
    }
    for (auto &B : G->Branches) {
      annotate(B.Body);
    }
  }

  bool run(Program &Prog) {
    PredDecl *Main = nullptr;
    for (auto &P : Prog.Main->Preds) {
      if (P->Name == "main" && P->arity() == 0 && !P->IsFunc) {
        Main = P.get();
      }
    }
    if (!Main) {
      LogErrorAt(Prog.Main->File, 1, "the main module must define main (type main o.)");
      return false;
    }
    for (auto &M : Prog.Modules) {
      for (auto &P : M->Preds) {
        if (P->Foreign.empty()) {
          P->Modes.clear();
        }
      }
    }
    get(Main, {});
    for (auto &M : Prog.Modules) {
      for (auto &T : M->Types) {
        if (T->Incomparable) {
          Incomparable[T->Name] = T.get();
        }
      }
    }
    // declared modes: each is a procedure, used or not, checked below
    struct Declared {
      const Module::ModeDecl *MD;
      Module *M;
      Proc *P;
    };
    std::vector<Declared> Decls;
    for (auto &M : Prog.Modules) {
      for (auto &MD : M->ModeDecls) {
        std::string Id = MD.Name + "/" + std::to_string(MD.In.size());
        PredDecl *P = nullptr;
        for (auto &Q : M->Preds) {
          if (Q->Name == MD.Name && Q->arity() == MD.In.size() && !Q->IsLambda) {
            P = Q.get();
          }
        }
        if (!P) {
          std::string Other;
          for (auto &Q : M->Preds) {
            if (Q->Name == MD.Name && !Q->IsLambda) {
              Other = Q->Name + "/" + std::to_string(Q->arity());
            }
          }
          LogErrorAt(M->File, MD.Line,
                     "mode " + Id + ": " +
                         (Other.empty() ? "no predicate " + Id + " is defined in this module"
                                        : Other + " has " + Other.substr(Other.rfind('/') + 1) +
                                              " arguments: give in or out for each"));
          continue;
        }
        if (!P->Foreign.empty()) {
          LogErrorAt(M->File, MD.Line, "mode " + Id + ": a predicate implemented in C states its modes where it is declared");
          continue;
        }
        // All 8 Det values are now checked: det, semidet, multi, nondet,
        // cc_multi, cc_nondet, failure, erroneous.
        Decls.push_back({&MD, M.get(), get(P, MD.In)});
      }
    }
    while (!Work.empty()) {
      Proc *P = Work.front();
      Work.pop_front();
      Queued.erase(P);
      analyze(P);
    }
    // Greatest fixpoints, together: AMO depends on AMOIf (at calls that meet
    // their Reqs), and on the AMO of the closures passed (often shadows)
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (auto *L : {&All, &AllShadows}) {
        for (auto &P : *L) {
          if (P->AMOIf && !procAMO(P.get(), true)) {
            P->AMOIf = false;
            Changed = true;
          }
          if (P->AMO && !procAMO(P.get())) {
            P->AMO = false;
            Changed = true;
          }
        }
      }
    }
    // Least fixpoint for ALO (at least one solution), used by det/multi checks
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (auto &P : All) {
        if (!P->ALO && procALO(P.get())) {
          P->ALO = true;
          Changed = true;
        }
      }
    }
    for (bool Changed = true; Changed;) {
      Changed = false;
      for (auto &P : All) {
        if (P->NoFail && !procNoFail(P.get())) {
          P->NoFail = false;
          Changed = true;
        }
      }
    }
    for (auto &P : All) {
      if (P->P->Table && P->AMO) { // the one answer
        GoalP G = Goal::make(Goal::ITE, P->P->Line);
        G->Sub = {P->Bodies[0], Goal::make(Goal::True, G->Line), Goal::make(Goal::Fail, G->Line)};
        P->Bodies[0] = G;
      }
    }
    std::map<Proc *, std::vector<std::pair<Proc *, const Goal *>>> Sites;
    for (auto &P : All) {
      for (auto &B : P->Bodies) {
        callSites(P.get(), B, Sites);
      }
    }
    std::set<Proc *> Roots{get(Main, {})};
    for (auto &D : Decls) {
      Roots.insert(D.P);
    }
    if (Prog.find("buffers")) {
      checkBuffers(Prog, Roots);
    }
    if (!Incomparable.empty()) {
      refuseComparisons(Prog, Roots, Sites);
    }
    for (auto &P : All) {
      PredDecl &D = *P->P;
      D.Modes[P->Ix].D = P->AMO ? Det::Semidet : Det::Nondet;
      D.Modes[P->Ix].NoFail = P->NoFail;
      D.Modes[P->Ix].Why = P->AMO ? "" : whyProc(P.get());
      D.Modes[P->Ix].Hint = P->AMO ? "" : hintProc(P.get());
      if (!P->AMO) {
        D.Modes[P->Ix].CalledBy = calledBy(P.get(), Sites[P.get()]);
      }
      if (D.ModeBodies.size() < D.Modes.size()) {
        D.ModeBodies.resize(D.Modes.size());
      }
      D.ModeBodies[P->Ix] = P->Bodies;
    }
    for (auto &P : All) {
      for (auto &B : P->Bodies) {
        annotate(B);
      }
    }
    // Check declared modes against inferred AMO (at most one) and ALO (at least one):
    //   det     requires AMO && ALO
    //   semidet requires AMO
    //   multi   requires ALO
    //   nondet  accepts any determinism
    for (auto &D : Decls) {
      std::string Head = D.MD->Name + "/" + std::to_string(D.MD->In.size());
      if ((D.MD->D == Det::Semidet || D.MD->D == Det::Det) && !D.P->AMO) {
        ProcMode &PM = D.P->P->Modes[D.P->Ix];
        std::string Msg = Head + " is declared " + detName(D.MD->D) + ", but ";
        if (D.P->P->Dynamic) {
          LogErrorAt(D.M->File, D.MD->Line, Msg + "=> may add clauses to it, so it may have several solutions");
          continue;
        }
        Msg += "in mode (" + modeStr(D.MD->In) + ") it is nondet";
        if (!PM.Why.empty()) {
          Msg += ":\n  because " + PM.Why;
        }
        if (!PM.Hint.empty()) {
          Msg += "\n  hint: " + PM.Hint;
        }
        LogErrorAt(D.M->File, D.MD->Line, Msg);
      } else if ((D.MD->D == Det::Det || D.MD->D == Det::Multi || D.MD->D == Det::CcMulti) && !D.P->ALO) {
        std::string Msg = Head + " is declared " + detName(D.MD->D) + ", but in mode (" + modeStr(D.MD->In) +
                          ") it is not proven to always succeed (try semidet/nondet)";
        std::string Missing = D.P->P->Dynamic ? "" : missingCases(*D.P->P, D.MD->In);
        if (!Missing.empty()) {
          Msg += ":\n  because it has no clause for " + Missing;
        }
        LogErrorAt(D.M->File, D.MD->Line, Msg);
      } else if ((D.MD->D == Det::Failure || D.MD->D == Det::Erroneous) && !procAlwaysFails(D.P)) {
        std::string Msg = Head + " is declared " + detName(D.MD->D) + ", but in mode (" + modeStr(D.MD->In) +
                          ") it is not proven to never succeed";
        LogErrorAt(D.M->File, D.MD->Line, Msg);
      }
    }
    return ErrorCount == 0;
  }
};

} // namespace

bool inferProgram(Program &P) { return Inferer().run(P); }
