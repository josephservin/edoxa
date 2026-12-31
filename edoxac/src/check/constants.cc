// Constant expressions, such as 1/4 where a rational is expected, 2 ^ 100 or big 5: computed once, when they are first
// reached, and then kept. Each becomes a function of its own without arguments (PredDecl::Constant), of which the generated
// code keeps the result (constantCall in codegen.cc). So a division by zero is still an error only where and when the program
// gets there, and what is never reached is never computed.
//
// The numbers are those of Kept below. They are made of literals by functions of the runtime that only compute, and by the
// functions that a type has declared for its literals. These are looked into: a literal of the type precise depends on the
// number of bits of the run, so it is not a constant.
#include "check/check.h"

#include <functional>

namespace {

const std::set<std::string> Kept = {"integer", "rational", "creal"};

// The function of the runtime gives the same for the same arguments, and an equal term is as good as a new one
bool sameAlways(const std::string &F) {
  for (const char *Prefix : {"edoxa_int_", "edoxa_big_", "edoxa_rat_", "edoxa_creal_", "edoxa_str_"}) {
    if (F.rfind(Prefix, 0) == 0) {
      return true;
    }
  }
  return F == "edoxa_node_new" || F == "edoxa_error";
}

struct Constants {
  Program &P;
  std::set<const PredDecl *> LiteralFns;
  std::map<const PredDecl *, bool> Pure;
  std::map<std::string, PredDecl *> Made; // by what they compute, so that each is there once
  std::map<std::string, int> Uses;        // of each variable in the clause
  struct Def {
    GoalP G;
    std::vector<std::string> From; // the constants among its arguments
    std::string Text;
    size_t Inside = 1; // how often its variable occurs in calls that are constant
  };

  explicit Constants(Program &Prog) : P(Prog) {
    for (auto &M : P.Modules) {
      for (auto &L : M->Literals) {
        for (auto &Q : M->Preds) {
          if (Q->IsFunc && Q->Name == L.first) {
            LiteralFns.insert(Q.get());
          }
        }
      }
    }
  }

  bool pureGoal(const GoalP &G) {
    switch (G->K) {
    case Goal::True:
    case Goal::Fail:
      return true;
    case Goal::Unify:
      return plain(G->A) && plain(G->B);
    case Goal::Conj:
    case Goal::ITE:
      for (auto &S : G->Sub) {
        if (!pureGoal(S)) {
          return false;
        }
      }
      return true;
    case Goal::Call:
      for (auto &A : G->Args) {
        if (!plain(A)) {
          return false;
        }
      }
      return G->Pred && pure(G->Pred);
    default:
      return false;
    }
  }
  bool plain(const TermP &T) { // no closure in it
    if (T->R == Term::RClosure || T->R == Term::RLambda) {
      return false;
    }
    for (auto &A : T->Args) {
      if (!plain(A)) {
        return false;
      }
    }
    return true;
  }
  bool pure(const PredDecl *Q) {
    auto It = Pure.find(Q);
    if (It != Pure.end()) {
      return It->second;
    }
    Pure[Q] = false; // not one that calls itself
    bool Ok = !Q->Dynamic && !Q->Tabled && !Q->Table && Q->Extern < 0;
    if (!Q->Foreign.empty()) {
      Ok = Ok && sameAlways(Q->Foreign);
    } else {
      Ok = Ok && !Q->Clauses.empty();
      for (auto &C : Q->Clauses) {
        Ok = Ok && pureGoal(C->Body);
      }
    }
    return Pure[Q] = Ok;
  }

  void count(const TermP &T) {
    if (!T) {
      return;
    }
    if (T->K == Term::Var) {
      ++Uses[T->Name];
    }
    for (auto &A : T->Args) {
      count(A);
    }
  }
  void count(const GoalP &G) {
    if (!G) {
      return;
    }
    count(G->A);
    count(G->B);
    for (auto &A : G->Args) {
      count(A);
    }
    for (auto &S : G->Sub) {
      count(S);
    }
    for (auto &V : G->Vars) {
      ++Uses[V];
    }
    for (auto &A : G->Assumed) {
      count(A.Head);
      count(A.Body);
      count(A.Closure);
      for (auto &T : A.Keys) {
        count(T);
      }
    }
    for (auto &B : G->Branches) {
      count(B.Chan);
      count(B.Msg);
      count(B.Body);
    }
  }

  // Is G a call that gives a constant? Defs: the variables that are constants here
  bool constant(const GoalP &G, const std::map<std::string, Def> &Defs, Def &D) {
    const PredDecl *Q = G->Pred;
    if (G->K != Goal::Call || !Q || !Q->IsFunc || Q->Constant || G->Args.empty() || G->Args.back()->K != Term::Var ||
        G->Args.back()->Name == "_" || Defs.count(G->Args.back()->Name)) {
      return false;
    }
    TypeP T = expandType(Q->ArgTypes.back());
    if (T->K != Type::Con || !Kept.count(T->Name) || (Q->Foreign.empty() && !LiteralFns.count(Q)) || !pure(Q)) {
      return false;
    }
    D.G = G;
    D.Text = Q->Module + "." + Q->Name + (Q->Foreign.empty() ? "" : ":" + Q->Foreign) + "(";
    for (size_t I = 0; I + 1 < G->Args.size(); ++I) {
      const TermP &A = G->Args[I];
      if (A->K == Term::Var) {
        auto It = Defs.find(A->Name);
        if (It == Defs.end()) {
          return false;
        }
        D.From.push_back(A->Name);
        D.Text += It->second.Text + ",";
      } else if (A->K == Term::Int || A->K == Term::String) {
        D.Text += A->str() + ",";
      } else {
        return false;
      }
    }
    D.Text += ")";
    return true;
  }

  PredDecl *make(Module &M, const Clause &C, const std::map<std::string, Def> &Defs, const std::string &V) {
    const Def &D = Defs.at(V);
    PredDecl *&Q = Made[D.Text];
    if (Q) {
      return Q;
    }
    auto N = std::make_unique<PredDecl>();
    N->Name = "constant__" + std::to_string(Made.size());
    N->Module = M.Name;
    N->IsFunc = true;
    N->Constant = true;
    N->File = C.File;
    N->Line = D.G->Line;
    N->ArgTypes = {D.G->Pred->ArgTypes.back()};
    auto Cl = std::make_unique<Clause>();
    Cl->File = C.File;
    Cl->Line = D.G->Line;
    Cl->Head = {Term::var(V, D.G->Line)};
    Cl->VarTypes = C.VarTypes;
    Cl->Body = Goal::make(Goal::Conj, D.G->Line);
    std::set<std::string> Seen;
    std::function<void(const std::string &)> Add = [&](const std::string &X) {
      if (Seen.insert(X).second) {
        for (auto &F : Defs.at(X).From) {
          Add(F);
        }
        Cl->Body->Sub.push_back(std::make_shared<Goal>(*Defs.at(X).G));
      }
    };
    Add(V);
    N->Clauses.push_back(std::move(Cl));
    Q = N.get();
    New.push_back(std::move(N));
    return Q;
  }
  std::vector<std::unique_ptr<PredDecl>> New;

  static void flat(const GoalP &G, std::vector<GoalP> &Out) {
    if (G->K != Goal::Conj) {
      Out.push_back(G);
      return;
    }
    for (auto &S : G->Sub) {
      flat(S, Out);
    }
  }

  // Puts T in place of the argument V of a call. So S < 0 binds no variable, and as a condition it needs nothing to be undone
  static bool putInto(std::vector<GoalP> &Gs, size_t From, const std::string &V, const TermP &T) {
    for (size_t I = From; I < Gs.size(); ++I) {
      for (size_t K = 0; Gs[I]->K == Goal::Call && K < Gs[I]->Args.size(); ++K) {
        if (Gs[I]->Args[K]->K == Term::Var && Gs[I]->Args[K]->Name == V) {
          Gs[I] = std::make_shared<Goal>(*Gs[I]);
          Gs[I]->Args[K] = T;
          return true;
        }
      }
    }
    return false;
  }

  void goal(Module &M, const Clause &C, GoalP &G) {
    if (!G) {
      return;
    }
    if (G->K != Goal::Conj && G->K != Goal::Call) {
      for (auto &S : G->Sub) {
        goal(M, C, S);
      }
      for (auto &B : G->Branches) {
        goal(M, C, B.Body);
      }
      return; // the clauses that are assumed are predicates of their own
    }
    std::vector<GoalP> Gs, Out;
    flat(G, Gs);
    std::map<std::string, Def> Defs;
    std::vector<std::string> Of(Gs.size());
    for (size_t I = 0; I < Gs.size(); ++I) {
      Def D;
      if (constant(Gs[I], Defs, D)) {
        for (auto &V : D.From) {
          ++Defs.at(V).Inside;
        }
        Of[I] = Gs[I]->Args.back()->Name;
        Defs[Of[I]] = D;
      }
    }
    if (Defs.empty()) {
      if (G->K == Goal::Conj) {
        for (auto &S : G->Sub) {
          goal(M, C, S);
        }
      }
      return;
    }
    for (size_t I = 0; I < Gs.size(); ++I) {
      if (Of[I].empty()) {
        goal(M, C, Gs[I]);
        Out.push_back(Gs[I]);
        continue;
      }
      const Def &D = Defs.at(Of[I]);
      // One that only other constants use is a part of them
      if (D.Inside > 1 && Uses.at(Of[I]) == (int)D.Inside) {
        continue;
      }
      // An integer that fits in 64 bits is the cell of an int (runtime/bigint.cc): nothing to compute, nothing to keep
      if (D.G->Pred->Foreign == "edoxa_big_of_int" && D.G->Args[0]->K == Term::Int) {
        if (Uses.at(Of[I]) == 2 && putInto(Gs, I + 1, Of[I], D.G->Args[0])) {
          continue;
        }
        GoalP U = Goal::make(Goal::Unify, Gs[I]->Line);
        U->A = Gs[I]->Args.back();
        U->B = D.G->Args[0];
        Out.push_back(U);
        continue;
      }
      GoalP N = std::make_shared<Goal>(*Gs[I]);
      N->Pred = make(M, C, Defs, Of[I]);
      N->Name = N->Pred->Name;
      N->Args = {Gs[I]->Args.back()};
      N->ModeIx = -1;
      Out.push_back(N);
    }
    if (Out.size() == 1) {
      G = Out[0];
      return;
    }
    G = Goal::make(Goal::Conj, G->Line);
    G->Sub = Out;
  }

  void run() {
    for (auto &M : P.Modules) {
      for (auto &Q : M->Preds) {
        for (auto &C : Q->Clauses) {
          Uses.clear();
          for (auto &H : C->Head) {
            count(H);
          }
          count(C->Body);
          for (auto &T : C->Reason) {
            count(T);
          }
          for (auto &G : C->ReasonGoals) {
            count(G);
          }
          goal(*M, *C, C->Body);
        }
      }
      for (auto &N : New) {
        M->Preds.push_back(std::move(N));
      }
      New.clear();
    }
  }
};

} // namespace

void constantsProgram(Program &P) { Constants(P).run(); }
