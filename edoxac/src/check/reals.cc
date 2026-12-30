// The real numbers of the language: creal, and rcons, rtail, rtest and rlimit of LRT.
//
// A program that uses one of these names needs no accumulate: useReals gives it the module
// creals, unless something that it sees declares the name. A program without them does not
// load it. The type checker makes the goal of rcons [A, B] M (typecheck.cc), and boundsProgram
// checks the bounds that are written out.
#include "check/check.h"
#include "logger/logger.h"

#include <algorithm>

bool isRealName(const std::string &N) {
  static const std::set<std::string> Names = {"creal", "creal_ratio", "creal_pi", "rcons", "rtail", "rtest", "rlimit"};
  return Names.count(N);
}

static bool declares(const Module &M, const std::string &N, bool Itself) {
  auto Is = [&](auto &D) { return D.Name == N && (Itself || !D.Private); };
  return std::any_of(M.Types.begin(), M.Types.end(), [&](auto &T) { return Is(*T); }) ||
         std::any_of(M.Preds.begin(), M.Preds.end(), [&](auto &P) { return Is(*P); }) ||
         std::any_of(M.Constants.begin(), M.Constants.end(), Is);
}

bool useReals(Program &P) {
  bool Used = false;
  for (auto &M : P.Modules) {
    if (M->Reals.empty() || M->IsLibrary) {
      continue;
    }
    std::vector<Module *> Seen = visibleModules(P, M.get());
    bool Unknown = std::any_of(M->Reals.begin(), M->Reals.end(), [&](const std::string &N) {
      return std::none_of(Seen.begin(), Seen.end(), [&](Module *X) { return declares(*X, N, X == M.get()); });
    });
    if (Unknown) {
      M->Imports.push_back("creals");
      Used = true;
    }
  }
  return Used;
}

namespace {

struct Fraction { // D > 0
  __int128 N = 0, D = 1;
};

// Numbers that are written out, and what + - * / make of them. False: not known here
struct Bounds {
  std::string File;

  static bool reduce(Fraction &X) {
    if (!X.D) {
      return false; // an error when it runs
    }
    __int128 A = X.N < 0 ? -X.N : X.N, B = X.D < 0 ? -X.D : X.D;
    while (B) {
      __int128 R = A % B;
      A = B;
      B = R;
    }
    A = X.D < 0 ? -A : A;
    X.N /= A;
    X.D /= A;
    const __int128 Most = (__int128)1 << 62; // so that no product of two is too long
    return X.N < Most && X.N > -Most && X.D < Most;
  }

  static bool value(const TermP &T, Fraction &X) {
    if (T->isInt()) {
      X = {T->I, 1};
      return reduce(X);
    }
    if (T->K != Term::Functor || T->R != Term::RFunc || !T->Fn) {
      return false;
    }
    const std::string &F = T->Fn->Foreign;
    if (T->Fn->Module == "rationals" && T->Fn->Name == "decimal" && T->Args.size() == 2 && T->Args[0]->K == Term::String) {
      long long E = T->Args[1]->I;
      const std::string &S = T->Args[0]->Name;
      if (S.size() > 18 || E < -18 || E > 18) {
        return false;
      }
      X = {S.empty() ? 0 : std::stoll(S), 1};
      for (; E; E += E < 0 ? 1 : -1) {
        (E < 0 ? X.D : X.N) *= 10;
      }
      return reduce(X);
    }
    if (T->Fn->Module == "rationals" && T->Fn->Name == "whole") {
      return value(T->Args[0], X);
    }
    Fraction Y;
    if (T->Args.empty() || T->Args.size() > 2 || !value(T->Args[0], X) || (T->Args.size() == 2 && !value(T->Args[1], Y))) {
      return false;
    }
    if (F == "edoxa_rat_neg" || F == "edoxa_int_neg") {
      X.N = -X.N;
    } else if (F == "edoxa_rat_of_ints" || F == "edoxa_rat_div") {
      X = {X.N * Y.D, X.D * Y.N};
    } else if (F == "edoxa_rat_mul" || F == "edoxa_int_mul") {
      X = {X.N * Y.N, X.D * Y.D};
    } else if (F == "edoxa_rat_add" || F == "edoxa_int_add" || F == "edoxa_rat_sub" || F == "edoxa_int_sub") {
      Fraction A{X.N * Y.D, 1}, B{Y.N * X.D, 1};
      X = {F.find("add") != std::string::npos ? A.N + B.N : A.N - B.N, X.D * Y.D};
    } else {
      return false;
    }
    return reduce(X);
  }

  static std::string str(const Fraction &X) {
    return std::to_string((long long)X.N) + (X.D == 1 ? "" : "/" + std::to_string((long long)X.D));
  }
  static int compare(const Fraction &X, const Fraction &Y) {
    __int128 A = X.N * Y.D, B = Y.N * X.D;
    return A < B ? -1 : A > B;
  }

  void call(const PredDecl *P, const std::vector<TermP> &Args, int Line) {
    if (!P) {
      return;
    }
    const std::string &N = P->Name, &M = P->Module;
    Fraction A, B;
    if (N == "rtest" && (M == "creals" || M == "precise_reals" || M == "lrt") && Args.size() >= 2) {
      if (value(Args[0], A) && value(Args[1], B) && compare(A, B) >= 0) {
        LogErrorAt(File, Line, "rtest: the first bound must be below the second, but " + str(A) + (compare(A, B) ? " > " : " = ") + str(B));
      }
      return;
    }
    bool Unit = N == "rcons" || N == "rtail";
    if (M != "creals" || Args.empty() || (!Unit && N != "cut" && N != "inverse")) {
      return;
    }
    std::vector<TermP> Ends;
    if (!listElements(Args[0], Ends)) {
      return;
    }
    if (Ends.size() != 2) {
      LogErrorAt(File, Line, N + ": an interval is [A, B], not a list of " + std::to_string(Ends.size()));
      return;
    }
    bool HasA = value(Ends[0], A), HasB = value(Ends[1], B);
    const Fraction One{1, 1}, Least{-1, 1};
    bool Bad = HasA && HasB && compare(A, B) > (N == "rcons" ? 0 : -1);
    Bad |= Unit && ((HasA && (compare(A, Least) < 0 || compare(A, One) > 0)) || (HasB && (compare(B, Least) < 0 || compare(B, One) > 0)));
    if (Bad) {
      LogErrorAt(File, Line, N + ": an interval is [A, B] with " + (Unit ? "-1 =< " : "") + "A " + (N == "rcons" ? "=<" : "<") + " B" +
                                 (Unit ? " =< 1" : "") + ", not [" + (HasA ? str(A) : "A") + ", " + (HasB ? str(B) : "B") + "]");
    }
  }

  void term(const TermP &T, int Line) {
    if (!T) {
      return;
    }
    Line = T->Line ? T->Line : Line;
    if (T->R == Term::RFunc || T->R == Term::RClosure) {
      call(T->Fn, T->Args, Line);
    }
    for (auto &A : T->Args) {
      term(A, Line);
    }
    if (T->Lam && (T->R == Term::RLambda || T->R == Term::RIte)) {
      for (auto &A : T->Lam->Params) {
        term(A, Line);
      }
      goal(T->Lam->Body, Line);
    }
  }

  void goal(const GoalP &G, int Line) {
    if (!G) {
      return;
    }
    Line = G->Line ? G->Line : Line;
    call(G->Pred, G->Args, Line);
    term(G->A, Line);
    term(G->B, Line);
    for (auto &A : G->Args) {
      term(A, Line);
    }
    for (auto &S : G->Sub) {
      goal(S, Line);
    }
    for (auto &B : G->Branches) {
      term(B.Chan, Line);
      term(B.Msg, Line);
      goal(B.Body, Line);
    }
    for (auto &A : G->Assumed) {
      term(A.Head, Line);
      goal(A.Body, Line);
    }
  }
};

} // namespace

bool boundsProgram(const Program &P) {
  for (auto &M : P.Modules) {
    if (M->IsLibrary) {
      continue;
    }
    for (auto &Pd : M->Preds) {
      for (auto &C : Pd->Clauses) {
        Bounds B{C->File};
        for (auto &H : C->Head) {
          B.term(H, C->Line);
        }
        B.goal(C->Body, C->Line);
      }
    }
  }
  return ErrorCount == 0;
}
