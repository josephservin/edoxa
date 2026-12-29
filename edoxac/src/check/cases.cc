// Forgotten cases: constructors that no clause has.
//
// In a logic language a goal without a clause fails, and that may be meant.
// So the compiler warns only where the clauses are written by cases:
//
//  - a function has a value for each input: every combination of patterns
//    that no equation has is reported (the usual algorithm on the matrix of
//    patterns, after Maranget, "Warnings for pattern matching", 2007);
//  - a predicate, only with --warn-cases, if some argument that is input in a
//    compiled mode has a constructor in every clause, at least two take part and
//    at least one of them has arguments. A table of facts (likes ada logic.) and
//    a predicate about one constructor (cons (_ :: _).) are not reported. Not by
//    default: in the 232 programs at hand (2026-12-27) such omissions were meant.
//
// A mode declaration says how many solutions are meant, and silences the
// warning: mode head (in, out) semidet. Under det a missing case is an error,
// which infer.cc reports with the text of missingCases.
//
// The analysis looks at the heads only: a clause with a test in its body counts
// as a case that is there. A head that is not a pattern counts as a variable.
#include "check/check.h"
#include "logger/logger.h"

#include <algorithm>
#include <set>

namespace {

using Row = std::vector<TermP>; // null: anything
using Texts = std::vector<std::string>;

const size_t MaxShown = 3;
const int MaxSteps = 20000; // the problem is exponential in the worst case

bool isCtor(const TermP &T) { return T && T->K == Term::Functor && T->R == Term::RCtor && T->Ct && T->Ct->Owner; }
bool isLiteral(const TermP &T) {
  return T && (T->K == Term::Int || T->K == Term::Float || T->K == Term::String);
}

std::string written(const std::string &Name, const Texts &Args) {
  if (Name == "::" && Args.size() == 2) {
    return "(" + Args[0] + " :: " + Args[1] + ")";
  }
  std::string S = Name;
  for (auto &A : Args) {
    S += " " + A;
  }
  return Args.empty() ? S : "(" + S + ")";
}

// What a module can say of a constructor that is private in another one
bool hidden(const Ctor &C, const std::string &From) { return C.Private && C.Module != From; }
std::string hiddenText(const Ctor &C) { return "(a value that " + C.Module + " keeps private)"; }

struct Matrix {
  int Steps = 0;
  std::string From; // the module of the clauses

  // The rows whose first column admits C (or the literal L), with its
  // arguments in place of that column
  static std::vector<Row> specialize(const std::vector<Row> &Rows, const Ctor *C, const TermP &L) {
    std::vector<Row> R;
    for (auto &W : Rows) {
      Row N;
      if (C && isCtor(W[0])) {
        if (W[0]->Ct != C) {
          continue;
        }
        N = W[0]->Args;
      } else if (L && isLiteral(W[0])) {
        if (W[0]->str() != L->str()) {
          continue;
        }
      } else if (C) {
        N.assign(C->Args.size(), nullptr);
      }
      N.insert(N.end(), W.begin() + 1, W.end());
      R.push_back(std::move(N));
    }
    return R;
  }

  // What no row matches, at most MaxShown + 1 of them, each N patterns
  std::vector<Texts> missing(const std::vector<Row> &Rows, size_t N) {
    if (++Steps > MaxSteps) {
      return {};
    }
    if (N == 0) {
      return Rows.empty() ? std::vector<Texts>{{}} : std::vector<Texts>{};
    }
    std::vector<Texts> Found;
    auto Add = [&](Texts T) {
      if (Found.size() <= MaxShown) {
        Found.push_back(std::move(T));
      }
    };
    TypeDef *Kind = nullptr;
    std::set<const Ctor *> Here;
    std::vector<TermP> Literals;
    std::vector<Row> Default;
    for (auto &W : Rows) {
      if (isCtor(W[0])) {
        Kind = W[0]->Ct->Owner;
        Here.insert(W[0]->Ct);
      } else if (isLiteral(W[0])) {
        if (std::none_of(Literals.begin(), Literals.end(), [&](auto &L) { return L->str() == W[0]->str(); })) {
          Literals.push_back(W[0]);
        }
      } else {
        Default.push_back(Row(W.begin() + 1, W.end()));
      }
    }
    if (Kind) {
      std::set<std::string> Told;
      for (auto &C : Kind->Ctors) {
        bool Known = Here.count(C.get()) > 0; // also a hidden one, by a macro of its module
        if (!Known && hidden(*C, From) && !Told.insert(C->Module).second) {
          continue; // once for all of them
        }
        size_t A = Known ? C->Args.size() : 0;
        auto Sub = Known ? missing(specialize(Rows, C.get(), nullptr), A + N - 1) : missing(Default, N - 1);
        for (auto &T : Sub) {
          Texts Args = Known ? Texts(T.begin(), T.begin() + (std::ptrdiff_t)A) : Texts(C->Args.size(), "_");
          Texts R{hidden(*C, From) ? hiddenText(*C) : written(C->Name, Args)};
          R.insert(R.end(), T.begin() + (std::ptrdiff_t)A, T.end());
          Add(std::move(R));
        }
      }
      return Found;
    }
    for (auto &L : Literals) {
      for (auto &T : missing(specialize(Rows, nullptr, L), N - 1)) {
        T.insert(T.begin(), L->str());
        Add(std::move(T));
      }
    }
    std::string Other = Literals.empty()                      ? "_"
                        : Literals[0]->K == Term::String ? "(another string)"
                                                         : "(another number)";
    for (auto &T : missing(Default, N - 1)) {
      T.insert(T.begin(), Other);
      Add(std::move(T));
    }
    return Found;
  }
};

std::string listed(const Texts &Ts) {
  std::string S;
  for (size_t I = 0; I < Ts.size() && I < MaxShown; ++I) {
    S += (I ? ", " : "") + Ts[I];
  }
  return Ts.size() > MaxShown ? S + ", ..." : S;
}

// The constructors that an argument of a predicate written by cases lacks
Texts missingCtors(const PredDecl &P, size_t Arg) {
  std::set<const Ctor *> Here;
  bool Structured = false;
  TypeDef *Kind = nullptr;
  for (auto &C : P.Clauses) {
    const TermP &T = C->Head[Arg];
    if (!isCtor(T)) {
      return {};
    }
    Here.insert(T->Ct);
    Kind = T->Ct->Owner;
    Structured |= !T->Args.empty();
  }
  if (Here.size() < 2 || !Structured) {
    return {};
  }
  Texts R;
  for (auto &C : Kind->Ctors) {
    if (!Here.count(C.get())) {
      std::string S = hidden(*C, P.Module) ? hiddenText(*C) : written(C->Name, Texts(C->Args.size(), "_"));
      if (std::find(R.begin(), R.end(), S) == R.end()) {
        R.push_back(S);
      }
    }
  }
  return R;
}

} // namespace

std::string missingCases(const PredDecl &Of, const std::vector<bool> &In) {
  const PredDecl &P = Of.Table ? *Of.Table : Of; // table p moves the clauses
  std::vector<Row> Rows;
  for (auto &C : P.Clauses) {
    Row R;
    for (size_t I = 0; I < C->Head.size(); ++I) {
      if (In[I]) {
        R.push_back(C->Head[I]);
      }
    }
    Rows.push_back(std::move(R));
  }
  Matrix M;
  M.From = Of.Module;
  Texts Ts;
  for (auto &T : M.missing(Rows, (size_t)std::count(In.begin(), In.end(), true))) {
    size_t K = 0;
    std::string S = Of.Name;
    for (size_t I = 0; I < In.size(); ++I) {
      if (I + 1 < In.size() || !P.IsFunc) {
        S += " " + (In[I] ? T[K++] : std::string("_"));
      }
    }
    Ts.push_back(S);
  }
  return M.Steps > MaxSteps ? "" : listed(Ts);
}

// Is T a pattern that Matrix reads exactly: constructors, literals, and variables that
// occur once in the inputs?
static bool plain(const TermP &T, std::set<std::string> &Seen) {
  if (!T) {
    return false;
  }
  if (T->K == Term::Var) {
    return T->Name == "_" || Seen.insert(T->Name).second;
  }
  return isLiteral(T) || (isCtor(T) && std::all_of(T->Args.begin(), T->Args.end(), [&](auto &A) { return plain(A, Seen); }));
}

bool coverAll(const std::vector<const Clause *> &Cs, const std::vector<bool> &In) {
  Matrix M;
  std::vector<Row> Rows;
  for (auto *C : Cs) {
    Row R;
    std::set<std::string> Seen;
    bool Plain = true;
    for (size_t I = 0; I < C->Head.size() && Plain; ++I) {
      if (In[I]) {
        Plain = plain(C->Head[I], Seen);
        R.push_back(C->Head[I]);
      }
    }
    if (Plain) {
      Rows.push_back(std::move(R));
    }
  }
  bool All = M.missing(Rows, (size_t)std::count(In.begin(), In.end(), true)).empty();
  return All && M.Steps <= MaxSteps;
}

void warnCases(const Program &Prog, bool Predicates) {
  for (auto &M : Prog.Modules) {
    if (M->IsLibrary) {
      continue;
    }
    for (auto &Of : M->Preds) {
      const PredDecl *P = Of->Table ? Of->Table : Of.get();
      const std::string &Name = Of->Name;
      if (Name.find('$') != std::string::npos || P->Clauses.empty() || P->IsLambda || P->Dynamic || !P->Foreign.empty() || P->arity() == 0 ||
          std::any_of(M->ModeDecls.begin(), M->ModeDecls.end(),
                      [&](auto &D) { return D.Name == Name && D.In.size() == P->arity(); })) {
        continue;
      }
      int Line = P->Clauses[0]->Line;
      if (P->IsFunc) {
        std::vector<bool> In(P->arity(), true);
        In.back() = false;
        std::string S = missingCases(*Of, In);
        if (!S.empty()) {
          LogWarningAt(P->Clauses[0]->File, Line, "the function " + Name + " has no equation for " + S);
        }
        continue;
      }
      for (size_t I = 0; Predicates && I < P->arity(); ++I) {
        if (std::none_of(P->Modes.begin(), P->Modes.end(), [&](auto &PM) { return PM.Args[I].In; })) {
          continue;
        }
        Texts Ts = missingCtors(*P, I);
        if (!Ts.empty()) {
          LogWarningAt(P->Clauses[0]->File, Line,
                       Name + " has no clause for " + listed(Ts) + " (argument " + std::to_string(I + 1) + ")");
        }
      }
    }
  }
}
