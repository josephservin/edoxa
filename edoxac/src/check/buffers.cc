// Buffers (lib/buffers.edoxa): numbers that are changed in place.
//
// with_buffer N (b\ G) makes a buffer for the goal G. This pass puts G where the call is:
//
//   sigma b\ (new_buffer N b, G)
//
// so that the later passes see what is done with b as they see any other goal. Then it makes
// sure that a buffer stays in its goal: a buffer can only be an argument of a predicate or a
// function that takes one. It cannot be in a list or another term, in a message, be held by
// an abstraction, or be given to something that takes values of any type. So whoever has a
// buffer got it from with_buffer, through calls that have not ended.
//
// That no goal fails after a change is looked at in infer.cc, where it is known what can fail.
#include "check/check.h"
#include "logger/logger.h"

#include <algorithm>
#include <functional>

namespace {

const TypeDef *Kind = nullptr; // buffer

bool isBuffer(const TypeP &T) {
  TypeP E = T ? expandType(T) : T;
  return E && E->K == Type::Con && typeDefByName(E->Name) == Kind;
}
bool holdsBuffer(const TypeP &T) {
  TypeP E = T ? expandType(T) : T;
  return E && (isBuffer(E) || std::any_of(E->Args.begin(), E->Args.end(), holdsBuffer));
}

// The name of a variable as it is written: with_buffer gives names such as X$3
std::string shown(const std::string &Name) { return Name.substr(0, Name.find('$')); }

using Names = std::map<std::string, std::string>;

TermP renamed(const TermP &T, const Names &New) {
  if (!T) {
    return T;
  }
  auto N = std::make_shared<Term>(*T);
  if (T->K == Term::Var) {
    auto It = New.find(T->Name);
    if (It != New.end()) {
      N->Name = It->second;
    }
  }
  for (auto &A : N->Args) {
    A = renamed(A, New);
  }
  return N;
}

GoalP renamed(const GoalP &G, const Names &New) {
  if (!G) {
    return G;
  }
  auto N = std::make_shared<Goal>(*G);
  N->A = renamed(G->A, New);
  N->B = renamed(G->B, New);
  for (auto &A : N->Args) {
    A = renamed(A, New);
  }
  for (auto &S : N->Sub) {
    S = renamed(S, New);
  }
  for (auto &V : N->Vars) {
    auto It = New.find(V);
    if (It != New.end()) {
      V = It->second;
    }
  }
  for (auto &B : N->Branches) {
    B.Chan = renamed(B.Chan, New);
    B.Msg = renamed(B.Msg, New);
    B.Body = renamed(B.Body, New);
  }
  for (auto &A : N->Assumed) {
    A.Closure = renamed(A.Closure, New);
    for (auto &K : A.Keys) {
      K = renamed(K, New);
    }
  }
  return N;
}

void variables(const GoalP &G, std::vector<std::string> &Out) {
  if (!G) {
    return;
  }
  auto Add = [&](const TermP &T) {
    if (T) {
      termVars(T, Out);
    }
  };
  Add(G->A);
  Add(G->B);
  for (auto &A : G->Args) {
    Add(A);
  }
  for (auto &S : G->Sub) {
    variables(S, Out);
  }
  Out.insert(Out.end(), G->Vars.begin(), G->Vars.end());
  for (auto &B : G->Branches) {
    Add(B.Chan);
    Add(B.Msg);
    variables(B.Body, Out);
  }
  for (auto &A : G->Assumed) {
    Add(A.Closure);
    for (auto &K : A.Keys) {
      Add(K);
    }
  }
}

struct Buffers {
  Program &Prog;
  Module *Lib;
  PredDecl *With, *New;
  Module *M = nullptr;
  PredDecl *P = nullptr;
  Clause *C = nullptr;
  int Count = 0;
  std::set<const PredDecl *> Placed; // abstractions whose goal stands in place of a call
  std::set<std::pair<std::string, int>> Said;

  explicit Buffers(Program &Prog)
      : Prog(Prog), Lib(Prog.find("buffers")), With(Lib ? Lib->findPred("with_buffer", 2, false) : nullptr),
        New(Lib ? Lib->findPred("new_buffer", 2, false) : nullptr) {}

  void error(int Line, const std::string &What) {
    const std::string &File = C ? C->File : P->File;
    Line = Line ? Line : C ? C->Line : P->Line;
    if (Said.insert({File, Line}).second) {
      LogErrorAt(File, Line, What);
    }
  }

  // ---- with_buffer ------------------------------------------------------------------

  GoalP make(PredDecl *Q, std::vector<TermP> Args, int Line) {
    GoalP G = Goal::make(Goal::Call, Line);
    G->Name = Q->Name;
    G->Pred = Q;
    G->Args = std::move(Args);
    return G;
  }

  GoalP placed(const GoalP &G, bool InPi) {
    int L = G->Line ? G->Line : C->Line;
    const TermP &F = G->Args[1];
    if (F->R != Term::RClosure || !F->Fn) {
      error(L, "with_buffer: write the goal that uses the buffer in the call, as in with_buffer 100 (b\\ fill 0 b)");
      return G;
    }
    PredDecl &Fn = *F->Fn;
    std::string B = "B$" + std::to_string(++Count);
    GoalP Body;
    std::vector<std::string> Own;
    if (Fn.IsLambda && Fn.Clauses.size() == 1 && Fn.Clauses[0]->Head.size() == F->Args.size() + 1 &&
        Fn.Clauses[0]->Head.back()->K == Term::Var) {
      const Clause &D = *Fn.Clauses[0];
      // What it takes from outside has the name that it has there. All others are its own,
      // and another abstraction of this clause may have some of the same name
      Names To;
      std::vector<std::string> Vs;
      variables(D.Body, Vs);
      const std::string &Param = D.Head.back()->Name;
      if (Param != "_") {
        B = shown(Param) + "$" + std::to_string(Count);
        To[Param] = B;
      }
      for (auto &V : Vs) {
        if (V != "_" && !To.count(V)) {
          To[V] = shown(V) + "$" + std::to_string(Count);
          Own.push_back(To[V]);
        }
      }
      for (size_t I = 0; I < F->Args.size(); ++I) {
        const std::string &V = D.Head[I]->Name, &W = F->Args[I]->Name;
        Own.erase(std::remove(Own.begin(), Own.end(), To.count(V) ? To[V] : ""), Own.end());
        To[V] = W;
      }
      for (auto &[V, W] : To) {
        auto It = D.VarTypes.find(V);
        if (It != D.VarTypes.end()) {
          C->VarTypes[W] = It->second;
        }
      }
      Body = renamed(D.Body, To);
      Placed.insert(&Fn);
    } else {
      std::vector<TermP> Args = F->Args;
      Args.push_back(Term::var(B, L));
      Body = make(&Fn, Args, L);
    }
    C->VarTypes[B] = Type::con(Kind->Name);
    GoalP S = Goal::make(Goal::Some, L), All = Goal::make(Goal::Conj, L);
    S->Vars = {B};
    if (InPi) { // they are made inside of its scope, as flatten.cc does
      GoalP N = Goal::make(Goal::NewVars, L);
      N->Vars = Own;
      N->Vars.push_back(B);
      All->Sub.push_back(N);
    }
    All->Sub.push_back(make(New, {G->Args[0], Term::var(B, L)}, L));
    All->Sub.push_back(place(Body, InPi));
    S->Sub = {All};
    return S;
  }

  // with_buffer N (b\ G) given as a goal, as in spawn (with_buffer ...): it gets a predicate of its own
  TermP place(const TermP &T, int Line) {
    if (!T || T->K != Term::Functor) {
      return T;
    }
    auto N = std::make_shared<Term>(*T);
    if (T->R != Term::RClosure || T->Fn != With) {
      for (auto &A : N->Args) {
        A = place(A, Line);
      }
      return N;
    }
    if (T->Args.size() != 2) {
      error(Line, "with_buffer: give it the size and the goal that uses the buffer");
      return T;
    }
    auto Q = std::make_unique<PredDecl>();
    Q->Name = P->Name + "__buffer" + std::to_string(++Count);
    Q->Module = M->Name;
    Q->IsLambda = true;
    Q->File = C->File;
    Q->Line = Line;
    auto D = std::make_unique<Clause>();
    D->File = C->File;
    D->Line = Line;
    D->VarTypes = C->VarTypes;
    D->Body = make(With, T->Args, Line);
    std::vector<std::string> Vs;
    termVars(T, Vs);
    ProcMode PM;
    N->Args.clear();
    std::set<std::string> Once;
    for (auto &V : Vs) {
      if (V == "_" || !Once.insert(V).second) {
        continue;
      }
      D->Head.push_back(Term::var(V, Line));
      N->Args.push_back(Term::var(V, Line));
      auto It = C->VarTypes.find(V);
      Q->ArgTypes.push_back(It != C->VarTypes.end() ? It->second : Type::var(0));
      PM.Args.push_back(Mode{true, nullptr});
    }
    PM.D = Det::Nondet;
    Q->Modes.push_back(PM);
    Q->Clauses.push_back(std::move(D));
    N->Name = Q->Name;
    N->Fn = Q.get();
    N->ProcIx = 0;
    M->Preds.push_back(std::move(Q)); // looked at later
    return N;
  }

  GoalP place(const GoalP &G, bool InPi) {
    if (!G) {
      return G;
    }
    if (G->K == Goal::Call && G->Pred == With) {
      return placed(G, InPi);
    }
    auto N = std::make_shared<Goal>(*G);
    int L = G->Line ? G->Line : C->Line;
    N->A = place(G->A, L);
    N->B = place(G->B, L);
    for (auto &A : N->Args) {
      A = place(A, L);
    }
    for (auto &S : N->Sub) {
      S = place(S, InPi || G->K == Goal::Pi);
    }
    for (auto &B : N->Branches) {
      B.Chan = place(B.Chan, L);
      B.Msg = place(B.Msg, L);
      B.Body = place(B.Body, InPi);
    }
    for (auto &A : N->Assumed) {
      A.Closure = place(A.Closure, L);
    }
    return N;
  }

  // ---- where a buffer may be ----------------------------------------------------------

  static constexpr const char *Only = ": a buffer can only be an argument of a predicate or function that takes a buffer";

  bool bufferVar(const std::string &V) const {
    auto It = C->VarTypes.find(V);
    return It != C->VarTypes.end() && holdsBuffer(It->second);
  }
  // The first buffer in T, or ""
  std::string bufferIn(const TermP &T) const {
    std::vector<std::string> Vs;
    if (T) {
      termVars(T, Vs);
    }
    for (auto &V : Vs) {
      if (bufferVar(V)) {
        return shown(V);
      }
    }
    return "";
  }

  // A term that is not a buffer as a whole
  void term(const TermP &T, int Line, const std::string &Where) {
    if (!T) {
      return;
    }
    if (T->K == Term::Var) {
      if (bufferVar(T->Name)) {
        const TypeP &Ty = C->VarTypes.at(T->Name);
        error(Line, (isBuffer(Ty) ? shown(T->Name) + " " + Where : shown(T->Name) + " has the type " + Ty->str() + ", which holds a buffer") + Only);
      }
      return;
    }
    if (T->R == Term::RClosure && T->Fn) {
      for (auto &A : T->Args) {
        std::string V = bufferIn(A);
        if (!V.empty()) {
          error(Line, "the goal " + (T->Fn->IsLambda ? "" : T->Fn->Name + " ") + "that is given as an argument uses the buffer " + V +
                          ", and could be run when the buffer has changed or is gone" + Only);
          return;
        }
      }
      const PredDecl &F = *T->Fn;
      for (size_t I = T->Args.size(); I < F.arity(); ++I) {
        bool Takes = holdsBuffer(F.ArgTypes[I]);
        if (F.IsLambda && F.Clauses.size() == 1 && F.Clauses[0]->Head[I]->K == Term::Var) {
          auto It = F.Clauses[0]->VarTypes.find(F.Clauses[0]->Head[I]->Name);
          Takes |= It != F.Clauses[0]->VarTypes.end() && holdsBuffer(It->second);
        }
        if (Takes) {
          error(Line, "a goal that takes a buffer can only be given to with_buffer");
          return;
        }
      }
    }
    for (auto &A : T->Args) {
      term(A, Line, "is in a term");
    }
  }

  void goal(const GoalP &G, std::set<std::string> &Known) {
    if (!G) {
      return;
    }
    int L = G->Line ? G->Line : C->Line;
    term(G->A, L, "stands beside =");
    term(G->B, L, "stands beside =");
    for (size_t I = 0; I < G->Args.size(); ++I) {
      const TermP &A = G->Args[I];
      bool Direct = G->K == Goal::Call && G->Pred && A->K == Term::Var && bufferVar(A->Name);
      if (Direct && isBuffer(G->Pred->ArgTypes[I])) {
        if (G->Pred == New) {
          Known.insert(A->Name);
        } else if (!Known.count(A->Name)) {
          error(L, shown(A->Name) + " is not a buffer yet: with_buffer makes one");
        }
        continue;
      }
      term(A, L, Direct ? "is given to " + G->Pred->Name + ", which takes values of any type" : "is given to a goal that is not known here");
    }
    if (G->K == Goal::ParConj) {
      std::vector<std::string> Vs;
      variables(G, Vs);
      for (auto &V : Vs) {
        if (bufferVar(V) && Known.count(V)) {
          error(L, "goals that run side by side (|) cannot use the buffer " + shown(V));
        }
      }
    }
    for (auto &S : G->Sub) {
      goal(S, Known);
    }
    for (auto &B : G->Branches) {
      term(B.Chan, L, "is sent or received");
      term(B.Msg, L, "is sent or received");
      goal(B.Body, Known);
    }
    for (auto &A : G->Assumed) {
      term(A.Closure, L, "is in a clause that => adds");
    }
  }

  void clause() {
    std::set<std::string> Known;
    for (size_t I = 0; I < C->Head.size(); ++I) {
      const TermP &H = C->Head[I];
      if (H->K == Term::Var && bufferVar(H->Name)) {
        if (!Known.insert(H->Name).second) {
          error(C->Line, shown(H->Name) + " stands twice in the head, and two buffers cannot be compared");
        }
        continue;
      }
      std::vector<std::string> Vs;
      termVars(H, Vs);
      for (auto &V : Vs) {
        if (bufferVar(V)) {
          error(C->Line, shown(V) + " is in a term" + Only);
        }
      }
    }
    goal(C->Body, Known);
    for (auto &T : C->Reason) {
      term(T, C->Line, "is in the text of because");
    }
  }

  void declaration() {
    C = nullptr;
    size_t N = P->ArgTypes.size();
    for (size_t I = 0; I < N; ++I) {
      const TypeP &T = P->ArgTypes[I];
      if (!holdsBuffer(T)) {
        continue;
      }
      bool Result = P->IsFunc && I + 1 == N;
      if (Result || !isBuffer(T)) {
        error(0, P->Name + ": the type " + T->str() + (Result ? " is that of its result" : " holds a buffer") + Only);
      } else if (!P->Foreign.empty() && P->Foreign.rfind("edoxa_buf_", 0) != 0) {
        error(0, P->Name + ": C code cannot take a buffer");
      } else if (P->Dynamic) {
        error(0, P->Name + " takes a buffer, so => cannot add clauses to it");
      } else if (std::any_of(M->Tabled.begin(), M->Tabled.end(), [&](auto &T) { return T.first == P->Name; })) {
        error(0, P->Name + " takes a buffer, so it cannot have a table: the buffer may have changed at the next call");
      }
    }
  }

  // ---------------------------------------------------------------------------------------

  void eachClause(const std::function<void()> &F) {
    for (auto &Mod : Prog.Modules) {
      M = Mod.get();
      for (size_t I = 0; I < M->Preds.size(); ++I) { // F may add some
        P = M->Preds[I].get();
        for (size_t K = 0; K < P->Clauses.size(); ++K) {
          C = P->Clauses[K].get();
          F();
        }
      }
    }
  }

  bool run() {
    Kind = Lib ? Lib->findType("buffer", 0) : nullptr;
    if (!With || !New || !Kind) {
      return ErrorCount == 0;
    }
    // Some are looked at twice: as a predicate, and where their goal is put
    eachClause([&] { C->Body = place(C->Body, false); });
    for (auto &Mod : Prog.Modules) {
      auto &Ps = Mod->Preds;
      Ps.erase(std::remove_if(Ps.begin(), Ps.end(), [&](auto &Q) { return Placed.count(Q.get()) > 0; }), Ps.end());
    }
    for (auto &Mod : Prog.Modules) {
      M = Mod.get();
      for (auto &T : M->Types) {
        for (auto &K : T->Ctors) {
          if (std::any_of(K->Args.begin(), K->Args.end(), holdsBuffer)) {
            LogErrorAt(T->File, T->Line, K->Name + " would hold a buffer" + Only);
          }
        }
      }
      for (auto &Q : M->Preds) {
        P = Q.get();
        if (M != Lib && !P->IsLambda) {
          declaration();
        }
      }
    }
    if (ErrorCount) {
      return false;
    }
    eachClause([&] { clause(); });
    return ErrorCount == 0;
  }
};

} // namespace

bool buffersProgram(Program &P) { return Buffers(P).run(); }
