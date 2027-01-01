// Type checking.
//
// Every predicate and function has a declared type. Clauses are checked
// against fresh rigid instances of the declaration; calls and constructors
// use fresh instances of their (polymorphic) types. A name may denote several
// constructors, functions or predicates (overloading); the checker carries a
// set of type assignments, one per consistent combination of choices, and
// requires exactly one to survive. The nearest name wins: a name that is written in
// the module means the module's own declaration, if that fits, before an accumulated one; a
// name in a macro means first what it means in the module of the macro.
#include "check/check.h"
#include "front/front.h"
#include "logger/logger.h"

#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <set>

namespace {

struct Decision {
  Term::Res R = Term::RNone;
  Ctor *C = nullptr;
  PredDecl *P = nullptr;
  PredDecl *Conv = nullptr; // the value is converted by this function
  bool operator==(const Decision &O) const { return R == O.R && C == O.C && P == O.P && Conv == O.Conv; }
  bool operator!=(const Decision &O) const { return !(*this == O); }
};

struct Env {
  std::map<int, TypeP> Sub;
  std::map<std::string, TypeP> Vars;
  std::map<const Term *, Decision> Terms;
  std::map<const Goal *, PredDecl *> Calls;
  std::map<const Goal *, TypeP> Eqs; // equations: the type of both sides
  std::map<const Term *, TypeP> Reps; // $typerep terms: the type they describe
  int Made = 0; // literals read as numbers of a type that has declared them (literal)
  int Converted = 0; // values converted to another type (conversion)
};

using Envs = std::vector<Env>;

const size_t MaxAssignments = 4096;

class Checker {
public:
  const Scope &S;
  std::string File;
  std::string LastFail;
  int LastLine = 0;
  const Term *NoValue = nullptr; // a term that is no value where one is needed, and why (partial)
  std::string WhyNoValue;
  std::set<const Term *> Closed; // terms that some reading takes as predicates or functions
  bool Reported = false;

  explicit Checker(const Scope &S) : S(S) {}

  struct Error {
    std::string File;
    int Line;
    std::string Msg;
  };
  std::vector<Error> Errors; // of the clause
  void report(const std::string &F, int Line, const std::string &Msg) { Errors.push_back({F, Line, Msg}); }

  // ---- the nearest name ------------------------------------------------------

  // How near a declaration is to a name: 0 for an accumulated one, 1 for one of the module.
  // For a name from a macro of another module: 2 for a declaration of that module, 1 for one
  // that is visible there, 0 for one that is visible only here
  template <typename N, typename T> int rank(const N &Name, const T *D) const {
    if (!D) {
      return 0;
    }
    if (Name.Of) {
      const Scope *O = scopeNamed(*Name.Of);
      return D->Module == *Name.Of ? 2 : O && O->Modules.count(D->Module) ? 1 : 0;
    }
    return Name.Written && D->Module == S.M->Name;
  }

  // The declarations that a name may mean: Look gives those of a scope
  template <typename N, typename F> auto seen(const N &Name, F Look) const {
    auto Out = Look(S);
    const Scope *O = Name.Of ? scopeNamed(*Name.Of) : nullptr;
    if (O && O != &S) {
      auto There = Look(*O);
      for (auto *D : Out) {
        if (std::find(There.begin(), There.end(), D) == There.end()) {
          There.push_back(D);
        }
      }
      return There;
    }
    return Out;
  }
  template <typename N> std::vector<PredDecl *> preds(const N &Of, size_t A) const {
    return seen(Of, [&](const Scope &X) { return X.preds(Of.Name, A); });
  }
  template <typename N> std::vector<PredDecl *> funcs(const N &Of, size_t A) const {
    return seen(Of, [&](const Scope &X) { return X.funcs(Of.Name, A); });
  }
  template <typename N> std::vector<Ctor *> ctors(const N &Of, size_t A) const {
    return seen(Of, [&](const Scope &X) { return X.ctors(Of.Name, A); });
  }

  static bool sameType(const TypeP &A, const TypeP &B, std::map<int, int> &To, std::map<int, int> &From) {
    if (A->K != B->K || A->Name != B->Name || A->Args.size() != B->Args.size()) {
      return false;
    }
    if (A->K == Type::Var) {
      return To.insert({A->VarId, B->VarId}).first->second == B->VarId &&
             From.insert({B->VarId, A->VarId}).first->second == A->VarId;
    }
    for (size_t I = 0; I < A->Args.size(); ++I) {
      if (!sameType(A->Args[I], B->Args[I], To, From)) {
        return false;
      }
    }
    return true;
  }

  static TypeP typeOf(const PredDecl *P) { return P->IsFunc ? Type::func(P->ArgTypes) : Type::pred(P->ArgTypes); }
  static TypeP typeOf(const Ctor *C) {
    std::vector<TypeP> Ts = C->Args, Ps;
    for (int Id : C->Owner->Params) {
      Ps.push_back(Type::var(Id));
    }
    Ts.push_back(Type::con(C->Owner->Name, Ps));
    return Type::func(Ts);
  }

  // Without the declarations that have the type of a nearer one: they could never be
  // taken, and each would double the number of assignments. Where the types differ,
  // prefer() decides when the whole clause is known
  template <typename N, typename T> std::vector<T *> nearest(const N &Name, std::vector<T *> Ds) const {
    if (Ds.size() < 2 || (!Name.Written && !Name.Of)) {
      return Ds;
    }
    std::vector<T *> Out;
    for (T *D : Ds) {
      if (std::none_of(Ds.begin(), Ds.end(), [&](T *O) {
            std::map<int, int> To, From;
            return rank(Name, O) > rank(Name, D) && sameType(typeOf(O), typeOf(D), To, From);
          })) {
        Out.push_back(D);
      }
    }
    return Out;
  }

  // Keep the assignments that take the nearest declarations: E goes if another one takes a
  // declaration at least as near at every name, and a nearer one somewhere
  void prefer(Envs &Es) const {
    using Taken = std::set<std::pair<const void *, int>>; // a name, and 1 up to the rank
    std::map<Taken, std::vector<size_t>> By;
    for (size_t I = 0; I < Es.size(); ++I) {
      Taken Own;
      for (auto &D : Es[I].Terms) {
        for (int R = std::max(rank(*D.first, D.second.C), rank(*D.first, D.second.P)); R > 0; --R) {
          Own.insert({D.first, R});
        }
      }
      for (auto &D : Es[I].Calls) {
        for (int R = rank(*D.first, D.second); R > 0; --R) {
          Own.insert({D.first, R});
        }
      }
      By[Own].push_back(I);
    }
    if (By.size() < 2) {
      return;
    }
    std::vector<size_t> Kept;
    for (auto &A : By) {
      if (std::none_of(By.begin(), By.end(), [&](auto &B) {
            return B.first.size() > A.first.size() &&
                   std::includes(B.first.begin(), B.first.end(), A.first.begin(), A.first.end());
          })) {
        Kept.insert(Kept.end(), A.second.begin(), A.second.end());
      }
    }
    std::sort(Kept.begin(), Kept.end());
    Envs Out;
    for (size_t I : Kept) {
      Out.push_back(std::move(Es[I]));
    }
    Es = std::move(Out);
  }

  TypeP deref(TypeP T, const Env &E) {
    for (;;) {
      if (T->K == Type::Var) {
        auto It = E.Sub.find(T->VarId);
        if (It == E.Sub.end()) {
          return T;
        }
        T = It->second;
        continue;
      }
      if (T->K == Type::Con) {
        TypeP X = expandType(T);
        if (X != T) {
          T = X;
          continue;
        }
      }
      return T;
    }
  }

  // Fully apply the substitution (for messages and the final result)
  TypeP resolve(const TypeP &T, const Env &E) {
    TypeP D = deref(T, E);
    if (D->Args.empty()) {
      return D;
    }
    auto X = std::make_shared<Type>(*D);
    for (auto &A : X->Args) {
      A = resolve(A, E);
    }
    return X;
  }

  bool occurs(int Id, const TypeP &T, const Env &E) {
    TypeP D = deref(T, E);
    if (D->K == Type::Var) {
      return D->VarId == Id;
    }
    for (auto &A : D->Args) {
      if (occurs(Id, A, E)) {
        return true;
      }
    }
    return false;
  }

  bool unify(const TypeP &A0, const TypeP &B0, Env &E) {
    TypeP A = deref(A0, E), B = deref(B0, E);
    if (A->K == Type::Var && B->K == Type::Var && A->VarId == B->VarId) {
      return true;
    }
    if (A->K == Type::Var) {
      if (occurs(A->VarId, B, E)) {
        return false;
      }
      E.Sub[A->VarId] = B;
      return true;
    }
    if (B->K == Type::Var) {
      return unify(B, A, E);
    }
    if (A->K != B->K || A->Args.size() != B->Args.size()) {
      return false;
    }
    if (A->K == Type::Con && A->Name != B->Name) {
      return false;
    }
    for (size_t I = 0; I < A->Args.size(); ++I) {
      if (!unify(A->Args[I], B->Args[I], E)) {
        return false;
      }
    }
    return true;
  }

  // Rename the type variables of a declaration consistently
  std::vector<TypeP> instantiate(const std::vector<TypeP> &Ts, bool Rigid = false) {
    std::map<int, TypeP> Ren;
    std::function<TypeP(const TypeP &)> Go = [&](const TypeP &T) -> TypeP {
      if (T->K == Type::Var) {
        auto It = Ren.find(T->VarId);
        if (It != Ren.end()) {
          return It->second;
        }
        int Id = freshTypeVarIdForCheck();
        TypeP N = Rigid ? Type::con("'T" + std::to_string(Id)) : Type::var(Id);
        Ren[T->VarId] = N;
        return N;
      }
      if (T->Args.empty()) {
        return T;
      }
      auto X = std::make_shared<Type>(*T);
      for (auto &A : X->Args) {
        A = Go(A);
      }
      return X;
    };
    std::vector<TypeP> Out;
    for (auto &T : Ts) {
      Out.push_back(Go(T));
    }
    return Out;
  }

  std::vector<TypeP> instantiateCall(PredDecl *P, Env &, const void *, bool, int) {
    return instantiate(P->ArgTypes);
  }

  static int freshTypeVarIdForCheck();

  void fail(int Line, const std::string &Msg) {
    LastFail = Msg;
    LastLine = Line;
  }

  std::string show(const TypeP &T, const Env &E) { return resolve(T, E)->str(); }

  // ---- descriptions of types -----------------------------------------------
  //
  // An argument of type typerep A describes the type A to the runtime, which
  // checks with it the terms that it receives. If a call leaves out such an
  // argument, when it is the last one, the compiler supplies it.

  static bool wantsRep(const PredDecl *P) {
    size_t N = P->arity() - (P->IsFunc ? 1 : 0);
    return N && P->ArgTypes[N - 1]->K == Type::Con && P->ArgTypes[N - 1]->Name == "typerep";
  }

  static bool addRep(const std::vector<PredDecl *> &Ps, std::vector<TermP> &Args, int Line) {
    if (Ps.empty() || !std::all_of(Ps.begin(), Ps.end(), wantsRep)) {
      return false;
    }
    Args.push_back(Term::atom("$typerep", Line));
    return true;
  }

  // The description: for each type (the first is T itself) i, r, s, or
  // d<number of constructors>; (D if the type is incomparable) and per constructor
  // <length>:<name><arity>,<type>,<type>...;
  // If some type has no description, Bad is that type
  std::string describe(const TypeP &T, TypeP &Bad) {
    std::vector<TypeP> Ts;
    std::map<std::string, size_t> Ids;
    std::function<std::string(const Type &)> Key = [&](const Type &X) {
      std::string K = std::to_string(X.K) + X.Name + std::to_string(X.VarId) + "(";
      for (auto &A : X.Args) {
        K += Key(*A);
      }
      return K + ")";
    };
    auto Id = [&](const TypeP &X) {
      auto R = Ids.insert({Key(*X), Ts.size()});
      if (R.second) {
        Ts.push_back(X);
      }
      return R.first->second;
    };
    Env None;
    Id(T);
    std::string Out;
    for (size_t I = 0; I < Ts.size(); ++I) {
      TypeP X = Ts[I];
      TypeDef *D = X->K == Type::Con ? typeDefByName(X->Name) : nullptr;
      if (X->K == Type::Con && (X->Name == "int" || X->Name == "real" || X->Name == "string")) {
        Out += X->Name[0];
      } else if (X->K == Type::Con && X->Name == "{}") {
        Out += "d1;2:{}" + std::to_string(X->Args.size());
        for (auto &A : X->Args) {
          Out += "," + std::to_string(Id(resolve(A, None)));
        }
        Out += ";";
      } else if (D && D->K == TypeDef::DU && !D->Ctors.empty() && Ts.size() < 1000) {
        for (size_t P = 0; P < D->Params.size(); ++P) {
          None.Sub[D->Params[P]] = X->Args[P];
        }
        Out += (D->Incomparable ? "D" : "d") + std::to_string(D->Ctors.size()) + ";";
        for (auto &C : D->Ctors) {
          Out += std::to_string(C->Name.size()) + ":" + C->Name + std::to_string(C->Args.size());
          for (auto &A : C->Args) {
            Out += "," + std::to_string(Id(resolve(A, None)));
          }
          Out += ";";
        }
        for (int P : D->Params) {
          None.Sub.erase(P);
        }
      } else {
        Bad = X;
        return "";
      }
    }
    return Out;
  }

  // ---- literals --------------------------------------------------------------
  //
  // 4 is an int and 0.1 a real. Where a type is expected that has declared "literals f, g", they are
  // f 4 and g "1" (~ 1). A reading that does this counts only if there is none without it.

  bool HaveLiterals = false; // in some type of the program

  static PredDecl *maker(const Term &T, const TypeDef &Of) { // of a number of this type, from the literal T
    if (T.K == Term::Int) {
      return T.isInt() ? Of.OfInt : Of.OfDigits ? Of.OfDigits : Of.OfDecimal;
    }
    return T.K == Term::Float && !T.Name.empty() ? Of.OfDecimal : nullptr;
  }
  static std::vector<TermP> literalArgs(const Term &T, const PredDecl &P) {
    if (T.isInt()) {
      return {Term::integer(T.I, T.Line)};
    }
    if (T.K == Term::Int) {
      std::vector<TermP> As = {Term::string(T.Name, T.Line), Term::integer(0, T.Line)};
      As.resize(P.arity() - 1);
      return As;
    }
    std::string Digits;
    long long Exp = 0;
    size_t I = 0;
    for (bool Point = false; I < T.Name.size() && T.Name[I] != 'e' && T.Name[I] != 'E'; ++I) {
      if (T.Name[I] == '.') {
        Point = true;
      } else {
        Digits += T.Name[I];
        Exp -= Point;
      }
    }
    if (I < T.Name.size()) {
      Exp += std::max(-1000000000000LL, std::min(1000000000000LL, strtoll(T.Name.c_str() + I + 1, nullptr, 10)));
    }
    return {Term::string(Digits, T.Line), Term::integer(Exp, T.Line)};
  }

  bool literal(const TermP &T, const TypeP &L, const TypeP &Expected, Env &E) {
    Decision D;
    if ((T->K == Term::Int && !T->isInt()) || !unify(L, Expected, E)) {
      TypeP X = deref(Expected, E);
      TypeDef *Of = X->K == Type::Con ? typeDefByName(X->Name) : nullptr;
      D.P = Of ? maker(*T, *Of) : nullptr;
      if (!D.P) {
        return false;
      }
      D.R = Term::RFunc;
      ++E.Made;
    }
    // The same term may stand in two places (an argument of a macro)
    return !HaveLiterals || E.Terms.insert({T.get(), D}).first->second == D;
  }

  // From From on, Out has the readings of one term or goal, before which Made literals had been made
  static bool hasPlain(const Envs &Out, size_t From, int Made) {
    return std::any_of(Out.begin() + (ptrdiff_t)From, Out.end(), [&](const Env &E) { return E.Made == Made; });
  }
  static void onlyPlain(Envs &Out, size_t From, int Made) {
    Out.erase(std::remove_if(Out.begin() + (ptrdiff_t)From, Out.end(), [&](const Env &E) { return E.Made > Made; }), Out.end());
  }

  static bool severalResults(const std::vector<PredDecl *> &Fs) { // ratio has two versions, but both make a rational
    return std::any_of(Fs.begin(), Fs.end(), [&](PredDecl *F) {
      const TypeP &A = Fs[0]->ArgTypes.back(), &B = F->ArgTypes.back();
      return A->K != Type::Con || B->K != Type::Con || A->Name != B->Name;
    });
  }
  // A number, or a function of such terms with versions for several types: nothing in it says of which type it is
  bool onlyLiterals(const TermP &T) {
    if (T->K != Term::Functor) {
      return T->K == Term::Int || T->K == Term::Float;
    }
    size_t N = T->Args.size();
    return N && T->R == Term::RNone && std::all_of(T->Args.begin(), T->Args.end(), [&](auto &A) { return onlyLiterals(A); }) &&
           ctors(*T, N).empty() && funcs(*T, N).size() > 1 && severalResults(funcs(*T, N));
  }

  // ---- conversions -----------------------------------------------------------
  //
  // If a type has declared "conversions f", f: s -> t, a value of the type s may stand where one of the type t is needed, and
  // is f of it. A clause is read so only if it has no types without this. Only values are converted: what a function gives,
  // and a variable as an argument of a function or as its result. Elsewhere a variable may get its value from there

  bool HaveConversions = false; // in some type of the program
  bool Converting = false;      // in this reading of the clause

  PredDecl *conversion(const TypeP &Own, const TypeP &Expected, Env &E) {
    if (!Converting) {
      return nullptr;
    }
    TypeP A = deref(Own, E), B = deref(Expected, E);
    if (A->K != Type::Con || !A->Args.empty() || B->K != Type::Con || !B->Args.empty()) {
      return nullptr;
    }
    const TypeDef *Of = typeDefByName(B->Name);
    if (!Of) {
      return nullptr;
    }
    auto It = Of->From.find(A->Name);
    return It == Of->From.end() ? nullptr : It->second;
  }
  // From From on, keep the readings of one term that convert least. Of the same number of them, one that converts the value of
  // T itself, so that what can be computed in the simpler type is
  static void fewestConversions(const Term *T, Envs &Out, size_t From) {
    auto outside = [&](const Env &E) {
      auto It = E.Terms.find(T);
      return It != E.Terms.end() && It->second.Conv;
    };
    std::pair<int, bool> Best{INT_MAX, true};
    for (size_t I = From; I < Out.size(); ++I) {
      Best = std::min(Best, {Out[I].Converted, !outside(Out[I])});
    }
    Out.erase(std::remove_if(Out.begin() + (ptrdiff_t)From, Out.end(),
                             [&](const Env &E) { return std::make_pair(E.Converted, !outside(E)) != Best; }),
              Out.end());
  }

  // ---- rcons -----------------------------------------------------------------
  //
  // rcons [A, B] M stands for a number, and M is computed when more than [A, B] is asked for, as in LRT.
  // The function has a goal there, and rcons [A, B] M is rcons [A, B] (x\ x = M)

  static bool byName(const PredDecl *P) { return P && P->IsFunc && P->Name == "rcons" && P->Module == "creals"; }

  int Delayed = 0;
  void delay(Term &T, Clause &C) {
    TermP &M = T.Args[1];
    const TypeP &Real = T.Fn->ArgTypes.back();
    std::string X = "Rcons$" + std::to_string(++Delayed);
    auto Lam = std::make_shared<Lambda>();
    Lam->Line = T.Line;
    Lam->Decided = true;
    Lam->Params.push_back(Term::var(X, T.Line));
    Lam->Modes.push_back(Mode{true, nullptr});
    Lam->Body = Goal::make(Goal::Unify, T.Line);
    Lam->Body->A = Lam->Params[0];
    Lam->Body->B = M;
    Lam->Body->EqType = Real;
    C.VarTypes[X] = Real;
    M = Term::app("$lambda", {}, T.Line);
    M->R = Term::RLambda;
    M->Lam = Lam;
  }

  // ---- terms ---------------------------------------------------------------

  Envs args(const std::vector<TermP> &As, size_t From, const std::vector<TypeP> &Ts, Envs In, bool Value = false) {
    for (int Last = 0; Last <= HaveLiterals; ++Last) { // literals last: in [1, X], X says what 1 is
      for (size_t I = 0; I < Ts.size() && !In.empty(); ++I) {
        if (!HaveLiterals || onlyLiterals(As[From + I]) == (bool)Last) {
          In = term(As[From + I], Ts[I], std::move(In), Value);
        }
      }
    }
    return In;
  }

  // Why T, whose name is no constructor or function with these arguments, is not a value here:
  // it is one of Ps without all its arguments, and that does not fit
  static std::string partial(const TermP &T, const std::vector<PredDecl *> &Ps) {
    size_t N = T->Args.size();
    auto Missing = [&](const PredDecl *P) { return P->arity() - (P->IsFunc ? 1 : 0) - N; };
    const PredDecl *P = *std::min_element(Ps.begin(), Ps.end(), [&](auto *A, auto *B) { return Missing(A) < Missing(B); });
    size_t M = Missing(P);
    if (P->IsFunc) {
      return "the function " + T->Name + " needs " + std::to_string(M) + " more argument" + (M > 1 ? "s" : "") + " here";
    }
    std::string Why = T->Name + " is a predicate, not a function";
    if (M != 1) { // 0: a goal in the place of a value
      return Why + (M ? ", and has " + std::to_string(N + M) + " arguments" : ": it has no value");
    }
    std::vector<std::string> Vs;
    termVars(T, Vs);
    std::string X = "X", Call = T->Name;
    for (int I = 1; std::find(Vs.begin(), Vs.end(), X) != Vs.end(); ++I) {
      X = "X" + std::to_string(I);
    }
    for (auto &A : T->Args) {
      std::string S = A->str();
      Call += " " + (S.size() > 40 || S.find('$') != std::string::npos ? "..." : S);
    }
    return Why + ": write the goal " + Call + " " + X + " before, and " + X + " here";
  }

  // In a goal such as p _, _ is a variable of the goal, not of the clause
  static bool hasAnonymous(const TermP &T) {
    std::vector<std::string> Vs;
    termVars(T, Vs);
    return std::any_of(Vs.begin(), Vs.end(), [](const std::string &V) { return V[0] == '_'; });
  }

  // Value: a variable here has its value already, as an argument of a function
  Envs term(const TermP &T, const TypeP &Expected, Envs In, bool Value = false) {
    Envs Out;
    switch (T->K) {
    case Term::Var:
      for (auto &E : In) {
        auto It = E.Vars.find(T->Name);
        PredDecl *Conv = nullptr;
        // The same term may stand in two places (an argument of a macro)
        auto same = [&] { return !Converting || E.Terms.insert({T.get(), Decision{Term::RNone, nullptr, nullptr, Conv}}).first->second.Conv == Conv; };
        if (It == E.Vars.end()) {
          E.Vars[T->Name] = Expected;
          Out.push_back(std::move(E));
        } else if (unify(It->second, Expected, E)) {
          if (same()) {
            Out.push_back(std::move(E));
          }
        } else if (Value && (Conv = conversion(It->second, Expected, E)) && same()) {
          ++E.Converted;
          Out.push_back(std::move(E));
        } else {
          TypeP Own = deref(It->second, E), X = deref(Expected, E);
          bool Partial = Own->K == Type::Pred && !Own->Args.empty() && X->K == Type::Con;
          fail(T->Line, "variable " + T->Name + " has type " + show(It->second, E) +
                            (Partial ? " (a predicate, with arguments left out)" : "") +
                            " but is expected to have type " + show(Expected, E));
        }
      }
      return Out;
    case Term::Int:
    case Term::Float:
    case Term::String: {
      TypeP L = T->K == Term::Int ? intType() : T->K == Term::Float ? floatType() : stringType();
      for (auto &E : In) {
        if (literal(T, L, Expected, E)) {
          Out.push_back(std::move(E));
        } else {
          TypeP X = deref(Expected, E);
          if (T->K == Term::Int && !T->isInt() && (X->K == Type::Var || X->Name == L->Name)) {
            fail(T->Line, "the number " + T->str() + " does not fit an int, which has 64 bits");
            continue;
          }
          fail(T->Line, T->str() + " has type " + L->str() + " but is expected to have type " +
                            show(Expected, E));
        }
      }
      return Out;
    }
    case Term::Functor:
      break;
    }

    // A goal as an argument of type o: an abstraction without parameters
    if (T->Raw && T->R == Term::RNone && !In.empty()) {
      TypeP X = deref(Expected, In[0]);
      if (X->K == Type::Pred && X->Args.empty() && (isGoalForm(T->Raw) || hasAnonymous(T->Raw))) {
        auto Lam = std::make_shared<Lambda>();
        Lam->Line = T->Line;
        Lam->Decided = true;
        Lam->Body = bodyGoal(T->Raw, File);
        T->Name = "$lambda";
        T->Args.clear();
        T->R = Term::RLambda;
        T->Lam = Lam;
      }
    }
    if (T->R == Term::RLambda) {
      return lambda(T, Expected, std::move(In));
    }
    if (T->R == Term::RIte) {
      In = goal(T->Lam->Body, std::move(In));
      In = term(T->Lam->Params[0], Expected, std::move(In), Value);
      return term(T->Lam->Params[1], Expected, std::move(In), Value);
    }

    if (ctors(*T, T->Args.size()).empty() && funcs(*T, T->Args.size()).empty()) {
      addRep(funcs(*T, T->Args.size() + 1), T->Args, T->Line);
    }
    size_t N = T->Args.size();
    if (T->isAtom("$typerep")) {
      for (auto &E : In) {
        TypeP V = Type::var(freshTypeVarIdForCheck());
        if (unify(Type::con("typerep", {V}), Expected, E)) {
          E.Reps[T.get()] = V;
          Out.push_back(std::move(E));
        }
      }
      return Out;
    }
    // Tuples {A, B, ...}
    if (T->Name == "{}" && N > 0) {
      for (auto &E0 : In) {
        Env E = E0;
        std::vector<TypeP> Ts;
        for (size_t I = 0; I < N; ++I) {
          Ts.push_back(Type::var(freshTypeVarIdForCheck()));
        }
        if (!unify(Type::con("{}", Ts), Expected, E)) {
          fail(T->Line, "tuple " + T->str() + " is expected to have type " + show(Expected, E));
          continue;
        }
        E.Terms[T.get()] = Decision{Term::RCtor, nullptr, nullptr};
        for (auto &R : args(T->Args, 0, Ts, {E})) {
          Out.push_back(std::move(R));
        }
      }
      return Out;
    }

    std::vector<Ctor *> Cs = nearest(*T, ctors(*T, N));
    std::vector<PredDecl *> Fs = nearest(*T, funcs(*T, N));
    std::vector<PredDecl *> Closures;
    for (PredDecl *P : seen(*T, [&](const Scope &X) { return X.callables(T->Name, N); })) {
      size_t A = P->IsFunc ? P->arity() - 1 : P->arity();
      if (P->IsFunc ? A > N : A >= N) {
        Closures.push_back(P);
      }
    }
    Closures = nearest(*T, Closures);
    bool Apply = T->Name == "call" && N >= 1;
    if (Cs.empty() && Fs.empty() && Closures.empty() && !Apply) {
      if (!Reported) {
        report(File, T->Line, S.missing("symbol", T->Name, N));
        Reported = true;
      }
      return {};
    }

    for (auto &E0 : In) {
      size_t Before = Out.size();
      const Term *Other = NoValue; // of a term beside this one, or of another version
      std::string WhyOther = WhyNoValue;
      NoValue = nullptr;
      for (Ctor *C : Cs) {
        Env E = E0;
        std::vector<TypeP> Scheme = C->Args;
        std::vector<TypeP> Params;
        for (int Id : C->Owner->Params) {
          Params.push_back(Type::var(Id));
        }
        Scheme.push_back(Type::con(C->Owner->Name, Params));
        std::vector<TypeP> Inst = instantiate(Scheme);
        if (!unify(Inst.back(), Expected, E)) {
          fail(T->Line, "constructor " + T->Name + "/" + std::to_string(N) + " has type " +
                            show(Inst.back(), E) + " but is expected to have type " +
                            show(Expected, E));
          continue;
        }
        E.Terms[T.get()] = Decision{Term::RCtor, C, nullptr};
        Inst.pop_back();
        for (auto &R : args(T->Args, 0, Inst, {E})) {
          Out.push_back(std::move(R));
        }
      }
      for (PredDecl *F : Fs) {
        Env E = E0;
        std::vector<TypeP> Inst = instantiateCall(F, E, T.get(), false, T->Line);
        if (byName(F)) {
          Inst[1] = Inst.back(); // an expression, of which delay makes the goal
        }
        PredDecl *Conv = nullptr;
        if (!unify(Inst.back(), Expected, E) && !(Conv = conversion(Inst.back(), Expected, E))) {
          fail(T->Line, "function " + T->Name + "/" + std::to_string(N) + " returns " +
                            show(Inst.back(), E) + " but " + show(Expected, E) + " is expected");
          continue;
        }
        E.Converted += Conv != nullptr;
        E.Terms[T.get()] = Decision{Term::RFunc, nullptr, F, Conv};
        Inst.pop_back();
        for (auto &R : args(T->Args, 0, Inst, {E}, true)) {
          Out.push_back(std::move(R));
        }
      }
      if (Converting) {
        fewestConversions(T.get(), Out, Before);
      }
      // A closure is a fallback: it is considered only when no constructor
      // or function reading of the term fits the expected type
      for (PredDecl *P : (hasPlain(Out, Before, E0.Made) ? std::vector<PredDecl *>{} : Closures)) {
        Env E = E0;
        std::vector<TypeP> Inst = instantiateCall(P, E, T.get(), false, T->Line);
        std::vector<TypeP> Rest(Inst.begin() + N, Inst.end());
        TypeP CT = P->IsFunc ? Type::func(Rest) : Type::pred(Rest);
        if (!unify(CT, Expected, E)) {
          TypeP X = deref(Expected, E0);
          if (Cs.empty() && Fs.empty() && X->K != Type::Pred && X->K != Type::Func) {
            NoValue = T.get();
            fail(T->Line, WhyNoValue = partial(T, Closures));
          } else if (Cs.empty() && Fs.empty()) {
            fail(T->Line, T->str() + " has type " + show(CT, E0) + " but is expected to have type " + show(Expected, E0));
          }
          continue;
        }
        E.Terms[T.get()] = Decision{Term::RClosure, nullptr, P};
        Closed.insert(T.get());
        Inst.resize(N);
        for (auto &R : args(T->Args, 0, Inst, {E})) {
          Out.push_back(std::move(R));
        }
      }
      if (Apply) {
        // F(X1, ..., Xn): F : func(T1, ..., Tn) = Expected
        Env E = E0;
        std::vector<TypeP> Ts;
        for (size_t I = 1; I < N; ++I) {
          Ts.push_back(Type::var(freshTypeVarIdForCheck()));
        }
        std::vector<TypeP> FT = Ts;
        FT.push_back(Expected);
        Envs R = term(T->Args[0], Type::func(FT), {E});
        for (auto &E1 : R) {
          E1.Terms[T.get()] = Decision{Term::RApply, nullptr, nullptr};
        }
        for (auto &E2 : args(T->Args, 1, Ts, R)) {
          Out.push_back(std::move(E2));
        }
      }
      // 1 + 2 alone, where any type may stand, does not become the number of some type
      if (HaveLiterals && (hasPlain(Out, Before, E0.Made) ||
                           (deref(Expected, E0)->K == Type::Var && onlyLiterals(T)))) {
        onlyPlain(Out, Before, E0.Made);
      }
      // An overloaded symbol none of whose versions fits: name them all
      if (Out.size() == Before && NoValue && !Closed.count(NoValue)) {
        fail(NoValue->Line, WhyNoValue); // whatever the version
      } else if (Out.size() == Before && Cs.size() + Fs.size() > 1) {
        std::string Vs;
        for (Ctor *C : Cs) {
          std::vector<TypeP> Sc = C->Args;
          std::vector<TypeP> Ps;
          for (int Id : C->Owner->Params) {
            Ps.push_back(Type::var(Id));
          }
          Sc.push_back(Type::con(C->Owner->Name, Ps));
          Vs += (Vs.empty() ? "" : ", ") + Type::func(Sc)->str();
        }
        for (PredDecl *F : Fs) {
          Vs += (Vs.empty() ? "" : ", ") + Type::func(F->ArgTypes)->str();
        }
        fail(T->Line, "no version of " + T->Name + " fits " + T->str() + " (its versions: " + Vs + ")");
      }
      if (Out.size() > Before || !NoValue) {
        NoValue = Other;
        WhyNoValue = WhyOther;
      }
    }
    if (Out.size() > MaxAssignments) {
      if (!Reported) {
        report(File, T->Line, "too many possible types for " + T->str() + "; add type qualifications");
        Reported = true;
      }
      Out.resize(MaxAssignments);
    }
    return Out;
  }

  // Is the body of an abstraction a goal (a predicate) or a term (a function)?
  bool looksLikeGoal(const TermP &T) {
    static const std::set<std::string> GoalOps = {
        ",", ";", "&", "|", "->", "not", "=", "\\=", "is", "<", ">", "=<", ">=", "!", "?",
        "pi", "sigma", "exists", "nu", "true", "fail", "forall", "once", "=>", "spawn", "bang",
        "tau", "stop", "else", "if"};
    if (T->K == Term::Var) {
      return true;
    }
    if (T->K != Term::Functor) {
      return false;
    }
    if (GoalOps.count(T->Name)) {
      return true;
    }
    if (T->Name == "call") {
      return true;
    }
    return !preds(*T, T->Args.size()).empty() && ctors(*T, T->Args.size()).empty() && funcs(*T, T->Args.size()).empty();
  }

  // x\ B where B may be a goal or a term
  static bool isOpenLambda(const TermP &T) { return T->R == Term::RLambda && !T->Lam->Decided; }

  void decide(Lambda &L, const TypeP &Expected, Env &E) {
    if (L.Decided) {
      return;
    }
    TypeP X = deref(Expected, E);
    bool IsPred = X->K == Type::Pred ? true : X->K == Type::Func ? false : looksLikeGoal(L.BodyTerm);
    L.Decided = true;
    L.IsFunc = !IsPred;
    if (IsPred) {
      L.Body = bodyGoal(L.BodyTerm, File);
    } else {
      L.Params.push_back(bodyTerm(L.BodyTerm, File));
      L.Modes.push_back(Mode{false, nullptr});
      L.Body = Goal::make(Goal::True, L.Line);
    }
  }

  Envs lambda(const TermP &T, const TypeP &Expected, Envs In) {
    Lambda &L = *T->Lam;
    Envs Out;
    for (auto &E0 : In) {
      Env E = E0;
      decide(L, Expected, E);
      std::vector<TypeP> Ts;
      for (size_t I = 0; I < L.Params.size(); ++I) {
        Ts.push_back(Type::var(freshTypeVarIdForCheck()));
      }
      TypeP LT = L.IsFunc ? Type::func(Ts) : Type::pred(Ts);
      if (!unify(LT, Expected, E)) {
        fail(T->Line, "lambda expression has type " + show(LT, E) + " but " + show(Expected, E) +
                          " is expected");
        continue;
      }
      E.Terms[T.get()] = Decision{Term::RLambda, nullptr, nullptr};
      Envs R = args(L.Params, 0, Ts, {E});
      R = goal(L.Body, std::move(R));
      for (auto &X : R) {
        Out.push_back(std::move(X));
      }
    }
    return Out;
  }

  // ---- goals ---------------------------------------------------------------

  // Errors are not reported here: one alternative failing inside a lambda
  // or a candidate is normal. The clause reports when the clause-wide set of
  // assignments becomes empty (see clause()).
  Envs goal(const GoalP &G, Envs In) {
    if (In.empty()) {
      return In;
    }
    Envs Out = goal1(G, std::move(In));
    if (Out.size() > MaxAssignments) {
      if (!Reported) {
        report(File, G->Line, "too many possible typings of " + G->str() +
                                      "; qualify overloaded names with their module");
        Reported = true;
      }
      Out.resize(MaxAssignments);
    }
    return Out;
  }

  bool HaveIncomparable = false; // a type of the program

  // Why X < Y has no types, if X or Y is of an incomparable type
  void incomparable(const Goal &G, const Env &E) {
    if (!HaveIncomparable || G.Args.size() != 2 || (G.Name != "<" && G.Name != ">" && G.Name != "=<" && G.Name != ">=")) {
      return;
    }
    std::string Fail = LastFail;
    int Line = LastLine;
    for (auto &A : G.Args) {
      TypeP X = Type::var(freshTypeVarIdForCheck());
      for (auto &R : term(A, X, {E})) {
        TypeP T = deref(X, R);
        const TypeDef *D = T->K == Type::Con ? typeDefByName(T->Name) : nullptr;
        if (D && D->Incomparable) {
          fail(G.Line, A->str() + " has type " + T->str() + ", and " + G.Name + " is not defined for it" +
                           (T->Name != "creal" ? ""
                                               : ", since whether two real numbers are equal cannot be decided; surely_above, surely_below, "
                                                 "rtest, rtest_between and compare_within tell what can be known"));
          return;
        }
      }
    }
    fail(Line, Fail);
  }

  Envs goal1(const GoalP &G, Envs In) {
    switch (G->K) {
    case Goal::True:
    case Goal::Fail:
    case Goal::NewVars:
      return In;
    case Goal::Conj:
    case Goal::ParConj:
    case Goal::Disj:
    case Goal::ITE:
    case Goal::Not:
    case Goal::Some:
    case Goal::Pi:
      // All subgoals are typed under one assignment, whatever the control flow
      for (auto &S : G->Sub) {
        In = goal(S, std::move(In));
      }
      return In;
    case Goal::Unify: {
      Envs Out;
      for (auto &E : In) {
        TypeP T = Type::var(freshTypeVarIdForCheck());
        // An equation between two abstractions is between functions:
        // predicates cannot be compared
        if (isOpenLambda(G->A) && isOpenLambda(G->B)) {
          std::vector<TypeP> Ts;
          for (size_t I = 0; I <= G->A->Lam->Params.size(); ++I) {
            Ts.push_back(Type::var(freshTypeVarIdForCheck()));
          }
          T = Type::func(Ts);
        }
        bool Last = HaveLiterals && onlyLiterals(G->A); // 1 = X: X says what 1 is
        // f X = R :- G  is f X Result$ :- G, Result$ = R
        bool Value = G->A->K == Term::Var && G->A->Name == "Result$";
        Envs R = term(Last ? G->B : G->A, T, {E});
        R = term(Last ? G->A : G->B, T, std::move(R), Value);
        if (R.empty() && Converting) { // the other side says which type
          R = term(Last ? G->A : G->B, T, {E});
          R = term(Last ? G->B : G->A, T, std::move(R));
        }
        for (auto &X : R) {
          X.Eqs[G.get()] = T;
          Out.push_back(std::move(X));
        }
      }
      return Out;
    }
    case Goal::Call: {
      std::vector<PredDecl *> Ps = preds(*G, G->Args.size());
      if (Ps.empty()) {
        std::vector<PredDecl *> Longer = preds(*G, G->Args.size() + 1);
        if (addRep(Longer, G->Args, G->Line)) {
          Ps = Longer;
        }
      }
      if (Ps.empty()) {
        if (!Reported) {
          std::string Msg = S.missing("predicate", G->Name, G->Args.size());
          if (!funcs(*G, G->Args.size() - (G->Args.empty() ? 0 : 1)).empty()) {
            Msg += " (" + G->Name + " is a function; use it in an expression)";
          }
          report(File, G->Line, Msg);
          Reported = true;
        }
        return {};
      }
      Ps = nearest(*G, Ps);
      Envs Out;
      for (auto &E0 : In) {
        size_t Before = Out.size();
        for (PredDecl *P : Ps) {
          Env E = E0;
          E.Calls[G.get()] = P;
          std::vector<TypeP> Inst = instantiateCall(P, E, G.get(), true, G->Line);
          for (auto &R : args(G->Args, 0, Inst, {E})) {
            Out.push_back(std::move(R));
          }
        }
        if (Converting) {
          fewestConversions(nullptr, Out, Before);
        }
        if (HaveLiterals && hasPlain(Out, Before, E0.Made)) {
          onlyPlain(Out, Before, E0.Made);
        }
      }
      if (Out.empty() && !In.empty()) {
        incomparable(*G, In[0]);
      }
      return Out;
    }
    case Goal::HOCall: {
      Envs Out;
      for (auto &E : In) {
        std::vector<TypeP> Ts;
        for (size_t I = 1; I < G->Args.size(); ++I) {
          Ts.push_back(Type::var(freshTypeVarIdForCheck()));
        }
        Envs R = term(G->Args[0], Type::pred(Ts), {E});
        for (auto &X : args(G->Args, 1, Ts, R)) {
          Out.push_back(std::move(X));
        }
      }
      return Out;
    }
    case Goal::Assume: {
      for (auto &A : G->Assumed) {
        std::vector<PredDecl *> Ps = preds(*A.Head, A.Head->Args.size());
        if (Ps.empty()) {
          if (!Reported) {
            std::string Msg = S.missing("predicate", A.Head->Name, A.Head->Args.size());
            report(File, G->Line, (Msg.rfind("undefined", 0) == 0 ? "assumed clause for " : "") + Msg);
            Reported = true;
          }
          return {};
        }
        A.Pred = Ps[0];
        A.Head->Name = Ps[0]->Name;
        Ps[0]->Dynamic = true;
        Envs Next;
        for (auto &E : In) {
          std::vector<TypeP> Inst = instantiate(Ps[0]->ArgTypes);
          for (auto &X : args(A.Head->Args, 0, Inst, {E})) {
            Next.push_back(std::move(X));
          }
        }
        In = goal(A.Body, std::move(Next));
      }
      return goal(G->Sub[0], std::move(In));
    }
    case Goal::Select: {
      for (auto &B : G->Branches) {
        if (B.Chan) {
          Envs Next;
          for (auto &E : In) {
            TypeP T = Type::var(freshTypeVarIdForCheck());
            Envs R = term(B.Chan, Type::con("channel", {T}), {E});
            for (auto &X : term(B.Msg, T, R)) {
              Next.push_back(std::move(X));
            }
          }
          In = std::move(Next);
        } else if (B.Msg) {
          In = term(B.Msg, Type::con("int"), std::move(In));
        }
        In = goal(B.Body, std::move(In));
      }
      return In;
    }
    }
    return In;
  }

  // ---- clauses ---------------------------------------------------------------

  void clause(PredDecl &P, Clause &C) {
    Errors.clear();
    Converting = false;
    if (!typed(P, C) && HaveConversions) {
      Errors.clear(); // what is wrong with the conversions too comes now
      Converting = true;
      typed(P, C);
    }
    for (auto &E : Errors) {
      LogErrorAt(E.File, E.Line, E.Msg);
    }
  }

  // false if the clause has no types; then nothing is decided
  bool typed(PredDecl &P, Clause &C) {
    File = C.File;
    Reported = false;
    LastFail.clear();
    NoValue = nullptr;
    Closed.clear();
    std::vector<TypeP> HeadTypes = instantiate(P.ArgTypes, /*Rigid=*/true);
    Envs Es{Env{}};
    for (size_t I = 0; I < C.Head.size() && !Es.empty(); ++I) {
      bool Was = Converting;
      Converting = false; // the arguments are patterns; the result of a function is computed in the body
      Es = term(C.Head[I], HeadTypes[I], std::move(Es));
      Converting = Was;
      if (Es.empty() && !Reported) {
        report(File, C.Line, "type error in argument " + std::to_string(I + 1) + " of the head of " +
                                     P.Name + ": " + LastFail);
        Reported = true;
      }
    }
    // Check the top-level conjuncts one by one to locate an error
    std::vector<GoalP> Conjuncts;
    if (C.Body->K == Goal::Conj) {
      Conjuncts = C.Body->Sub;
    } else {
      Conjuncts.push_back(C.Body);
    }
    for (auto &G : Conjuncts) {
      if (Es.empty()) {
        break;
      }
      LastFail.clear();
      Es = goal(G, std::move(Es));
      if (Es.empty() && !Reported) {
        if (LastFail.empty()) {
          report(File, G->Line, "type error in " + G->str());
        } else {
          report(File, LastLine ? LastLine : G->Line, "type error: " + LastFail);
        }
        Reported = true;
      }
    }
    for (auto &T : C.Reason) { // of any type
      Es = term(T, Type::var(freshTypeVarIdForCheck()), std::move(Es));
    }
    if (Es.empty()) {
      if (!Reported) {
        report(File, C.Line, "type error in clause for " + P.Name);
      }
      return false;
    }
    // Prefer function calls and constructors to closures: keep only the
    // assignments that create the fewest closures
    if (Converting) {
      fewestConversions(nullptr, Es, 0);
    }
    if (hasPlain(Es, 0, 0)) {
      onlyPlain(Es, 0, 0);
    }
    if (Es.size() > 1) {
      auto closures = [](const Env &E) {
        int N = 0;
        for (auto &D : E.Terms) {
          N += D.second.R == Term::RClosure;
        }
        return N;
      };
      int Min = closures(Es[0]);
      for (auto &E : Es) {
        Min = std::min(Min, closures(E));
      }
      Envs Kept;
      for (auto &E : Es) {
        if (closures(E) == Min) {
          Kept.push_back(std::move(E));
        }
      }
      Es = std::move(Kept);
      prefer(Es);
    }
    // All surviving assignments must make the same choices
    for (size_t I = 1; I < Es.size(); ++I) {
      for (auto &D : Es[0].Terms) {
        auto It = Es[I].Terms.find(D.first);
        if (It != Es[I].Terms.end() && It->second != D.second) {
          report(File, D.first->Line, "ambiguous overloading of " + (D.first->K == Term::Functor ? D.first->Name + "/" + std::to_string(D.first->Args.size()) : D.first->str()) +
                                              "; qualify it with its module or add type information");
          return true;
        }
      }
      for (auto &D : Es[0].Calls) {
        auto It = Es[I].Calls.find(D.first);
        if (It != Es[I].Calls.end() && It->second != D.second) {
          report(File, D.first->Line, "ambiguous call to " + D.first->Name +
                                              "; qualify it with its module");
          return true;
        }
      }
    }
    Env &E = Es[0];
    for (auto &D : E.Terms) {
      Term *T = const_cast<Term *>(D.first);
      if (T->K != Term::Functor) {
        if (D.second.Conv) {
          convert(*T, D.second.Conv);
          continue;
        }
        if (!D.second.P) {
          continue;
        }
        T->Args = literalArgs(*T, *D.second.P);
        T->K = Term::Functor;
        T->Name = D.second.P->Name;
      }
      T->R = D.second.R;
      T->Ct = D.second.C;
      T->Fn = D.second.P;
      if (T->Qualified && (T->Ct || T->Fn)) { // from here on its declaration counts
        T->Name = T->Ct ? T->Ct->Name : T->Fn->Name;
      }
      if (T->R == Term::RFunc && byName(T->Fn)) {
        delay(*T, C);
      }
      if (D.second.Conv) {
        convert(*T, D.second.Conv);
      }
    }
    std::vector<std::pair<int, std::string>> Bads; // in the order of the text, not of the addresses
    for (auto &D : E.Reps) {
      Term *T = const_cast<Term *>(D.first);
      TypeP X = resolve(D.second, E);
      TypeP Bad;
      T->K = Term::String;
      T->Name = describe(X, Bad);
      if (Bad) {
        Bads.push_back({T->Line, Bad->K == Type::Var || Bad->Name[0] == '\''
                                      ? "the type of a term to be sent or read is not known here; let the enclosing "
                                        "predicate have a last argument of type typerep A, and pass it on"
                                      : "terms of type " + X->str() + " cannot be sent or read: " + Bad->str() +
                                            " has no constructors"});
      }
    }
    std::sort(Bads.begin(), Bads.end());
    for (auto &B : Bads) {
      report(File, B.first, B.second);
    }
    for (auto &D : E.Calls) {
      Goal *G = const_cast<Goal *>(D.first);
      G->Pred = D.second;
      G->Name = D.second->Name;
    }
    for (auto &D : E.Eqs) {
      const_cast<Goal *>(D.first)->EqType = resolve(D.second, E);
    }
    for (auto &V : E.Vars) {
      C.VarTypes[V.first] = resolve(V.second, E);
    }
    return true;
  }

  static void convert(Term &T, PredDecl *F) { // T becomes F T
    TermP Call = Term::app(F->Name, {std::make_shared<Term>(T)}, T.Line);
    Call->R = Term::RFunc;
    Call->Fn = F;
    T = *Call;
  }
};

int Checker::freshTypeVarIdForCheck() { return freshTypeVarId(); }

} // namespace

// freshTypeVarId lives in the front end
int freshTypeVarId();

bool typecheckProgram(Program &P) {
  bool Literals = std::any_of(P.Modules.begin(), P.Modules.end(), [](auto &M) { return !M->Literals.empty(); });
  bool Incomparable = std::any_of(P.Modules.begin(), P.Modules.end(), [](auto &M) { return !M->Incomparable.empty(); });
  bool Conversions = std::any_of(P.Modules.begin(), P.Modules.end(), [](auto &M) { return !M->Conversions.empty(); });
  for (auto &M : P.Modules) {
    Checker C(scopeOf(M.get()));
    C.HaveLiterals = Literals;
    C.HaveConversions = Conversions;
    C.HaveIncomparable = Incomparable;
    for (auto &Pd : M->Preds) {
      for (auto &Cl : Pd->Clauses) {
        C.clause(*Pd, *Cl);
      }
    }
  }
  return ErrorCount == 0;
}
