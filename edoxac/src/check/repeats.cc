// repeats p: p runs the goals that it is given several times.
//
// approximate (precise_reals) runs its goal again with more bits until they
// suffice. A goal that prints would print again in each run, and one that reads
// would find the next line. So these goals must only compute: they may not reach
// functions of the runtime that do more, nor hold a channel from outside. They
// may have processes and channels of their own, and C code in extern c is taken
// at its word.
//
// A predicate that passes a goal on to p, such as
//
//   near G :- approximate G (ratio 1 100) = R, print R.
//
// repeats it as well, and the goals given to near are looked at. Not seen are
// goals that come out of a data structure or from a channel, and clauses that =>
// adds outside of the goal.
#include "check/check.h"
#include "logger/logger.h"

#include <algorithm>
#include <deque>
#include <functional>
#include <map>
#include <set>

namespace {

bool takesArguments(const TypeP &T) { return T->K == Type::Pred || T->K == Type::Func; }

bool holdsChannel(const TypeP &T) {
  return !takesArguments(T) &&
         ((T->K == Type::Con && T->Name == "channel") || std::any_of(T->Args.begin(), T->Args.end(), holdsChannel));
}

struct Repeater {
  const Program &Prog;
  std::map<const PredDecl *, std::set<size_t>> Repeated; // the arguments that are run several times
  bool Changed = false, Report = false;
  std::set<std::pair<int, const PredDecl *>> Said;

  explicit Repeater(const Program &P) : Prog(P) {}

  // ---- the goals of a clause ----------------------------------------------------

  // Visit each predicate with the arguments that G gives to it, directly or in a closure
  using Visit = std::function<void(const PredDecl *, const std::vector<TermP> &, int)>;
  static void terms(const TermP &T, int Line, const Visit &F) {
    if (!T) {
      return;
    }
    if (T->R == Term::RClosure && T->Fn) {
      F(T->Fn, T->Args, T->Line ? T->Line : Line);
    }
    for (auto &A : T->Args) {
      terms(A, Line, F);
    }
  }
  static void goals(const GoalP &G, const Visit &F) {
    if (!G) {
      return;
    }
    if (G->Pred) {
      F(G->Pred, G->Args, G->Line);
    }
    terms(G->A, G->Line, F);
    terms(G->B, G->Line, F);
    for (auto &A : G->Args) {
      terms(A, G->Line, F);
    }
    for (auto &S : G->Sub) {
      goals(S, F);
    }
    for (auto &B : G->Branches) {
      terms(B.Chan, G->Line, F);
      terms(B.Msg, G->Line, F);
      goals(B.Body, F);
    }
    for (auto &A : G->Assumed) {
      terms(A.Closure, G->Line, F);
    }
  }

  static void equations(const GoalP &G, std::vector<const Goal *> &Out) {
    if (!G) {
      return;
    }
    if (G->K == Goal::Unify) {
      Out.push_back(G.get());
    }
    for (auto &S : G->Sub) {
      equations(S, Out);
    }
    for (auto &B : G->Branches) {
      equations(B.Body, Out);
    }
  }

  // ---- what is given to a predicate that repeats ----------------------------------

  // T is run several times by By, in the clause C of P
  void given(const PredDecl &P, const Clause &C, const TermP &T, const PredDecl *By, int Line, std::set<std::string> &Seen) {
    if (T->K == Term::Var) {
      if (!Seen.insert(T->Name).second) {
        return;
      }
      for (size_t I = 0; I < C.Head.size(); ++I) {
        if (C.Head[I]->K == Term::Var && C.Head[I]->Name == T->Name && Repeated[&P].insert(I).second) {
          Changed = true;
        }
      }
      std::vector<const Goal *> Eqs;
      equations(C.Body, Eqs);
      for (const Goal *E : Eqs) {
        for (int Side = 0; Side < 2; ++Side) {
          const TermP &X = Side ? E->B : E->A;
          if (X->K == Term::Var && X->Name == T->Name) {
            given(P, C, Side ? E->A : E->B, By, Line, Seen);
          }
        }
      }
      return;
    }
    if (T->R != Term::RClosure || !T->Fn) {
      return;
    }
    if (Report) {
      onlyComputes(C, T, By, Line);
    }
    for (size_t I = 0; I < T->Args.size(); ++I) { // the goals that it holds
      if (takesArguments(T->Fn->ArgTypes[I])) {
        given(P, C, T->Args[I], By, Line, Seen);
      }
    }
  }

  void onlyComputes(const Clause &C, const TermP &T, const PredDecl *By, int Line) {
    auto Error = [&](const std::string &What) {
      if (Said.insert({Line, T->Fn}).second) {
        LogErrorAt(C.File, Line, By->Name + " runs its goal several times, so the goal must only compute; " + What);
      }
    };
    for (size_t I = 0; I < T->Args.size(); ++I) {
      if (holdsChannel(T->Fn->ArgTypes[I])) {
        Error("it uses a channel from outside" + (T->Args[I]->K == Term::Var ? ", " + shown(T->Args[I]->Name) : ""));
        return;
      }
    }
    std::map<const PredDecl *, const PredDecl *> From{{T->Fn, nullptr}};
    std::deque<const PredDecl *> Queue{T->Fn};
    while (!Queue.empty()) {
      const PredDecl *Q = Queue.front();
      Queue.pop_front();
      if (Q->Extern >= 0 || (!Q->Foreign.empty() && computes(Q->Foreign))) {
        continue;
      }
      if (Q->Foreign.empty()) {
        for (const PredDecl *U : mentioned(Q)) {
          if (From.insert({U, Q}).second) {
            Queue.push_back(U);
          }
        }
        continue;
      }
      std::string Way;
      for (const PredDecl *U = Q; U; U = From[U]) {
        if (!U->IsLambda) {
          Way = U->Name + (Way.empty() ? "" : ", " + Way);
        }
      }
      Error("it reaches " + Way + ", which does more than compute");
      return;
    }
  }

  // The name of a variable as it is written: abstractions get names such as C$3
  static std::string shown(const std::string &Name) { return Name.substr(0, Name.find('$')); }

  // -------------------------------------------------------------------------------

  void look() {
    for (auto &M : Prog.Modules) {
      for (auto &P : M->Preds) {
        for (auto &C : P->Clauses) {
          goals(C->Body, [&](const PredDecl *Q, const std::vector<TermP> &Args, int Line) {
            auto It = Repeated.find(Q);
            if (It == Repeated.end()) {
              return;
            }
            std::set<size_t> Which = It->second; // given may add to it
            for (size_t I : Which) {
              if (I < Args.size()) {
                std::set<std::string> Seen;
                given(*P, *C, Args[I], Q, Line ? Line : C->Line, Seen);
              }
            }
          });
        }
      }
    }
  }

  bool run() {
    for (auto &M : Prog.Modules) {
      for (auto &[Name, Line] : M->Repeats) {
        bool Found = false;
        for (auto &P : M->Preds) {
          for (size_t I = 0; P->Name == Name && I < P->ArgTypes.size(); ++I) {
            if (takesArguments(P->ArgTypes[I])) {
              Repeated[P.get()].insert(I);
              Found = true;
            }
          }
        }
        if (!Found) {
          LogErrorAt(M->File, Line, "repeats " + Name + ": no predicate of this name in this module takes a goal");
        }
      }
    }
    if (Repeated.empty()) {
      return ErrorCount == 0;
    }
    do {
      Changed = false;
      look();
    } while (Changed);
    Report = true;
    look();
    return ErrorCount == 0;
  }
};

} // namespace

bool repeatsProgram(const Program &P) { return Repeater(P).run(); }
