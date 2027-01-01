// Name resolution: the scopes of modules, the kinds and their constructors.
//
// A kind is a type constructor (kind tree type -> type). A constant declared
// with a type whose result is a kind is a constructor of that kind
// (type node tree A -> A -> tree A -> tree A). If two modules of the program
// declare public kinds of one name, each has the name module.kind in the table
// of kinds, as a private kind has. A module sees its own declarations and those of every module it
// accumulates, transitively (lambdaProlog's accumulate), except the private ones.
#include "check/check.h"
#include "logger/logger.h"

#include <algorithm>
#include <functional>
#include <iterator>

static std::map<std::string, TypeDef *> TypeTable;
static std::map<std::string, std::vector<TypeDef *>> Shared; // the names of public kinds of several modules
static std::map<const Module *, Scope> Scopes;

TypeDef *typeDefByName(const std::string &Q) {
  auto It = TypeTable.find(Q);
  return It == TypeTable.end() ? nullptr : It->second;
}

const Scope &scopeOf(const Module *M) { return Scopes.at(M); }

const Scope *scopeNamed(const std::string &Module) {
  for (auto &S : Scopes) {
    if (S.first->Name == Module) {
      return &S.second;
    }
  }
  return nullptr;
}

static std::string key(const std::string &N, size_t A) { return N + "/" + std::to_string(A); }

// module.name: false if N has no module
static bool splitName(const std::string &N, std::string &Mod, std::string &Name) {
  size_t P = N.rfind('.');
  if (P == std::string::npos || P == 0 || P + 1 == N.size()) {
    return false;
  }
  Mod = N.substr(0, P);
  Name = N.substr(P + 1);
  return true;
}

template <typename T>
static std::vector<T *> lookupIn(const std::map<std::string, std::vector<T *>> &Map,
                                 const std::string &Name, size_t Arity) {
  auto It = Map.find(key(Name, Arity));
  if (It != Map.end()) {
    return It->second;
  }
  std::vector<T *> Out;
  std::string Mod, Plain;
  if (splitName(Name, Mod, Plain) && (It = Map.find(key(Plain, Arity))) != Map.end()) {
    std::copy_if(It->second.begin(), It->second.end(), std::back_inserter(Out),
                 [&](T *D) { return D->Module == Mod; });
  }
  return Out;
}

static std::string privateIn(const std::string &Name, const std::string &Module, const std::string &File, int Line) {
  return Name + " is private in " + Module + " (" + File.substr(File.rfind('/') + 1) + ":" + std::to_string(Line) + ")";
}

std::string Scope::missing(const std::string &What, const std::string &Name, size_t Arity) const {
  std::string Mod, Plain = Name;
  bool Split = splitName(Name, Mod, Plain);
  if (auto It = Hidden.find(Plain); It != Hidden.end()) {
    for (auto &H : It->second) {
      if (H.Arity >= Arity && (!Split || H.Module == Mod)) { // with fewer arguments: a closure
        return privateIn(Plain, H.Module, H.File, H.Line);
      }
    }
  }
  std::string Msg = "undefined " + What + " " + Name + "/" + std::to_string(Arity);
  if (Split) {
    Msg += Modules.count(Mod) ? " (the module " + Mod + " has none that fits)"
                              : " (the module " + Mod + " is not accumulated here)";
  }
  return Msg;
}

std::vector<PredDecl *> Scope::preds(const std::string &Name, size_t Arity) const {
  return lookupIn<PredDecl>(Preds, Name, Arity);
}

std::vector<PredDecl *> Scope::funcs(const std::string &Name, size_t Arity) const {
  return lookupIn<PredDecl>(Funcs, Name, Arity);
}

std::vector<Ctor *> Scope::ctors(const std::string &Name, size_t Arity) const {
  return lookupIn<Ctor>(Ctors, Name, Arity);
}

std::vector<PredDecl *> Scope::callables(const std::string &Name, size_t MinArity) const {
  std::vector<PredDecl *> Out;
  std::string Mod, Plain;
  bool Split = splitName(Name, Mod, Plain);
  for (auto *Map : {&Preds, &Funcs}) {
    for (auto &E : *Map) {
      for (PredDecl *P : E.second) {
        size_t A = P->IsFunc ? P->arity() - 1 : P->arity();
        if ((P->Name == Name || (Split && P->Name == Plain && P->Module == Mod)) && A >= MinArity &&
            std::find(Out.begin(), Out.end(), P) == Out.end()) {
          Out.push_back(P);
        }
      }
    }
  }
  return Out;
}

std::vector<Module *> visibleModules(const Program &P, Module *M) {
  std::vector<Module *> Out{M};
  for (size_t I = 0; I < Out.size(); ++I) {
    for (auto &N : Out[I]->Imports) {
      Module *X = Out[I] == M || !Out[I]->Hides.count(N) ? P.find(N) : nullptr;
      if (X && std::find(Out.begin(), Out.end(), X) == Out.end()) {
        Out.push_back(X);
      }
    }
  }
  return Out;
}

TypeP expandType(const TypeP &T) {
  TypeP Cur = T;
  for (int Depth = 0; Depth < 64 && Cur->K == Type::Con; ++Depth) {
    TypeDef *D = typeDefByName(Cur->Name);
    if (!D || D->K != TypeDef::Equiv || !D->EquivTo) {
      return Cur;
    }
    std::map<int, TypeP> Sub;
    for (size_t I = 0; I < D->Params.size() && I < Cur->Args.size(); ++I) {
      Sub[D->Params[I]] = Cur->Args[I];
    }
    std::function<TypeP(const TypeP &)> Apply = [&](const TypeP &X) -> TypeP {
      if (X->K == Type::Var) {
        auto It = Sub.find(X->VarId);
        return It == Sub.end() ? X : It->second;
      }
      auto Y = std::make_shared<Type>(*X);
      for (auto &A : Y->Args) {
        A = Apply(A);
      }
      return Y;
    };
    Cur = Apply(D->EquivTo);
  }
  return Cur;
}

namespace {

class Resolver {
public:
  Program &P;
  std::map<const Ctor *, std::pair<const Module *, int>> CtorModule; // and the line
  explicit Resolver(Program &P) : P(P) {}

  bool checkType(const TypeP &T, const std::string &File, int Line) {
    bool Ok = true;
    for (auto &A : T->Args) {
      Ok &= checkType(A, File, Line);
    }
    if (T->K != Type::Con) {
      return Ok;
    }
    TypeDef *D = typeDefByName(T->Name);
    if (!D) {
      LogErrorAt(File, Line, "undefined kind " + T->Name);
      return false;
    }
    if (D->Params.size() != T->Args.size()) {
      LogErrorAt(File, Line, "kind " + T->Name + " takes " + std::to_string(D->Params.size()) +
                                 " arguments, not " + std::to_string(T->Args.size()));
      return false;
    }
    return Ok;
  }

  // The kinds in T, a type of the module M. A private kind has the name module.kind in the
  // table, and is meant by its name alone in its module and in the macros of the module; a.shape is
  // the kind shape, if the module a declares it and is visible. A public kind whose name other modules
  // have too is meant by its name alone in its module, and where no other of them is visible
  void kinds(const TypeP &T, const Module &M, const std::string &File, int Line) {
    for (auto &A : T->Args) {
      kinds(A, M, File, Line);
    }
    if (T->K != Type::Con) {
      return;
    }
    if (typeDefByName(M.Name + "." + T->Name) && (T->Written || !typeDefByName(T->Name))) {
      T->Name = M.Name + "." + T->Name;
      return;
    }
    std::set<std::string> Modules = Scopes[&M].Modules;
    if (T->Of) {
      if (typeDefByName(*T->Of + "." + T->Name)) {
        T->Name = *T->Of + "." + T->Name;
        return;
      }
      if (const Scope *S = scopeNamed(*T->Of)) {
        Modules.insert(S->Modules.begin(), S->Modules.end());
      }
    }
    std::string Mod, Plain, Why;
    bool Split = splitName(T->Name, Mod, Plain);
    TypeDef *D = typeDefByName(T->Name);
    if (auto It = Shared.find(T->Name); It != Shared.end()) {
      const Scope *Macro = T->Of ? scopeNamed(*T->Of) : nullptr; // a macro means what its module sees
      std::vector<std::string> Seen, All;
      for (TypeDef *X : It->second) {
        All.push_back(X->Name);
        if ((Macro ? Macro->Modules : Modules).count(X->Module)) {
          Seen.push_back(X->Name);
        }
      }
      if (Seen.size() == 1) {
        T->Name = Seen[0];
        return;
      }
      std::string Which;
      for (auto &N : Seen.empty() ? All : Seen) {
        Which += (Which.empty() ? "" : " or ") + N;
      }
      Why = Seen.empty() ? "undefined kind " + T->Name + " (" + Which + ": not accumulated here)"
                         : "ambiguous kind " + T->Name + ": " + Which;
    } else if (D && Split && !D->Private && !Modules.count(Mod)) {
      Why = "undefined kind " + T->Name + " (the module " + Mod + " is not accumulated here)";
    } else if (D && (!D->Private || D->Module == M.Name || (T->Of && D->Module == *T->Of))) {
      return;
    } else if (D) {
      Why = privateIn(Plain, Mod, D->File, D->Line);
    } else if (Split) {
      D = typeDefByName(Plain);
      if (Modules.count(Mod) && D && D->Module == Mod) {
        T->Name = Plain;
        return;
      }
      Why = "undefined kind " + T->Name +
            (Modules.count(Mod) ? " (the module " + Mod + " has none that fits)"
                                : " (the module " + Mod + " is not accumulated here)");
    } else {
      for (auto &X : Modules) {
        if ((D = typeDefByName(X + "." + T->Name))) {
          Why = privateIn(T->Name, X, D->File, D->Line);
          break;
        }
      }
      if (Why.empty()) {
        return; // checkType reports it
      }
    }
    LogErrorAt(File, Line, Why);
    T->Name = "int"; // one error is enough
    T->Args.clear();
  }

  // A private kind in T, also behind an abbreviation
  static const TypeDef *closed(const TypeP &T) {
    for (auto &A : T->Args) {
      if (const TypeDef *D = closed(A)) {
        return D;
      }
    }
    TypeDef *D = T->K == Type::Con ? typeDefByName(T->Name) : nullptr;
    return !D || !D->Private ? nullptr : D->EquivTo ? closed(D->EquivTo) : D;
  }

  // What is public cannot mention what is private: nobody else could use it
  void open(const std::string &Name, const std::vector<TypeP> &Ts, const std::string &File, int Line) {
    for (auto &T : Ts) {
      if (const TypeDef *D = closed(T)) {
        std::string Kind = D->Name.substr(D->Name.rfind('.') + 1);
        LogErrorAt(File, Line, Name + " is public, but its type mentions the kind " + Kind +
                                   (D->File == File ? ", which is private (line " + std::to_string(D->Line) + ")"
                                                    : ": " + privateIn(Kind, D->Module, D->File, D->Line)));
        return;
      }
    }
  }

  // Attach a constant declaration to its kind as a constructor
  void constant(Module &M, const ConstDecl &C) {
    std::vector<TypeP> Args;
    TypeP Result = C.Ty;
    if (C.Ty->K == Type::Func) {
      Args.assign(C.Ty->Args.begin(), C.Ty->Args.end() - 1);
      Result = C.Ty->Args.back();
    }
    if (Result->K != Type::Con) {
      LogErrorAt(C.File, C.Line, "the type of constant " + C.Name +
                                     " must end in a kind (or in o, for a predicate)");
      return;
    }
    TypeDef *D = typeDefByName(Result->Name);
    if (!D || D->K != TypeDef::DU) {
      LogErrorAt(C.File, C.Line, (D ? "cannot add constructors to the type abbreviation "
                                    : "undefined kind ") +
                                     Result->Name);
      return;
    }
    if (D->Params.size() != Result->Args.size()) {
      LogErrorAt(C.File, C.Line, "kind " + Result->Name + " takes " +
                                     std::to_string(D->Params.size()) + " arguments");
      return;
    }
    // The result's arguments must be distinct type variables; they become the
    // kind's parameters
    std::map<int, TypeP> Sub;
    for (size_t I = 0; I < Result->Args.size(); ++I) {
      const TypeP &A = Result->Args[I];
      if (A->K != Type::Var || Sub.count(A->VarId)) {
        LogErrorAt(C.File, C.Line, "constructor " + C.Name + ": the arguments of " + Result->Name +
                                       " in its result must be distinct type variables");
        return;
      }
      Sub[A->VarId] = Type::var(D->Params[I]);
    }
    bool Ok = true;
    std::function<TypeP(const TypeP &)> Apply = [&](const TypeP &X) -> TypeP {
      if (X->K == Type::Var) {
        auto It = Sub.find(X->VarId);
        if (It == Sub.end()) {
          Ok = false;
          return X;
        }
        return It->second;
      }
      auto Y = std::make_shared<Type>(*X);
      for (auto &A : Y->Args) {
        A = Apply(A);
      }
      return Y;
    };
    auto Ct = std::make_unique<Ctor>();
    Ct->Name = C.Name;
    Ct->Owner = D;
    Ct->Module = M.Name;
    Ct->Private = C.Private;
    Ct->Index = (int)D->Ctors.size();
    for (auto &A : Args) {
      checkType(A, C.File, C.Line);
      Ct->Args.push_back(Apply(A));
      Ct->Fields.push_back("");
    }
    if (!Ok) {
      LogErrorAt(C.File, C.Line, "constructor " + C.Name +
                                     " uses a type variable that is not a parameter of its kind " +
                                     Result->Name);
      return;
    }
    CtorModule[Ct.get()] = {&M, C.Line};
    D->Ctors.push_back(std::move(Ct));
  }

  std::vector<Module *> closure(Module *M) { return visibleModules(P, M); }

  // incomparable t, u.
  void incomparable(Module &M) {
    for (auto &[Name, Line] : M.Incomparable) {
      auto It = std::find_if(M.Types.begin(), M.Types.end(),
                             [&, N = Name](auto &T) { return T->Name == N || T->Name == M.Name + "." + N; });
      if (It == M.Types.end()) {
        LogErrorAt(M.File, Line, "incomparable " + Name + ": no kind of this name is declared in this module");
      } else if ((*It)->EquivTo) {
        LogErrorAt(M.File, Line, "incomparable " + Name + ": it is another name of a type; declare that type incomparable, in its module");
      } else if ((*It)->Ctors.empty()) {
        LogErrorAt(M.File, Line, "incomparable " + Name + ": the kind has no constructors");
      } else if (!(*It)->Incomparable) {
        (*It)->Incomparable = true;
        for (auto &C : (*It)->Ctors) {
          C->Index += IncomparableIndex;
        }
      }
    }
  }

  // literals f, g, h.   f: int -> t is for 4, g: string -> int -> t for 0.25, as g "25" (~ 2), and h: string -> t for whole
  // numbers that do not fit an int; without an h, g "..." 0 is for these too
  void literals(Module &M) {
    for (auto &[Name, Line] : M.Literals) {
      PredDecl *F = nullptr;
      TypeDef *Of = nullptr;
      PredDecl *TypeDef::*For = nullptr;
      bool Found = false;
      for (auto &Pd : M.Preds) {
        if (Pd->Name != Name || !Pd->IsFunc) {
          continue;
        }
        Found = true;
        auto Is = [&](size_t I, const TypeP &T) { return Pd->ArgTypes[I]->K == Type::Con && Pd->ArgTypes[I]->Name == T->Name; };
        size_t N = Pd->arity() - 1;
        const TypeP &R = Pd->ArgTypes[N];
        auto T = R->K == Type::Con && R->Args.empty() ? TypeTable.find(R->Name) : TypeTable.end();
        bool Own = T != TypeTable.end() && !T->second->EquivTo &&
                   std::any_of(M.Types.begin(), M.Types.end(), [&](auto &X) { return X.get() == T->second; });
        PredDecl *TypeDef::*Use = N == 1 && Is(0, intType())                           ? &TypeDef::OfInt
                    : N == 1 && Is(0, stringType())                        ? &TypeDef::OfDigits
                    : N == 2 && Is(0, stringType()) && Is(1, intType()) ? &TypeDef::OfDecimal
                                                                           : nullptr;
        if (Own && Use) {
          F = Pd.get();
          Of = T->second;
          For = Use;
        }
      }
      if (!Found) {
        LogErrorAt(M.File, Line, "literals " + Name + ": no function of this name is declared in this module");
      } else if (!F) {
        LogErrorAt(M.File, Line, "literals " + Name + ": its type must be int -> t, or string -> int -> t for decimal numbers, or string -> t for long ones, "
                                 "where t is a kind of this module without parameters");
      } else if (PredDecl *&L = Of->*For; L && L != F) {
        LogErrorAt(M.File, Line, "literals " + Name + ": " + L->Name + " is declared for these numbers already");
      } else {
        L = F;
      }
    }
  }

  // conversions f, g.   f: s -> t makes a t of an s. Where a value of the type t is needed and there is an s, f is put there
  void conversions(Module &M) {
    for (auto &[Name, Line] : M.Conversions) {
      PredDecl *F = nullptr;
      TypeDef *Of = nullptr;
      bool Found = false;
      for (auto &Pd : M.Preds) {
        if (Pd->Name != Name || !Pd->IsFunc) {
          continue;
        }
        Found = true;
        auto Plain = [](const TypeP &T) { return T->K == Type::Con && T->Args.empty(); };
        if (Pd->arity() != 2 || !Plain(Pd->ArgTypes[0]) || !Plain(Pd->ArgTypes[1]) || Pd->ArgTypes[0]->Name == Pd->ArgTypes[1]->Name) {
          continue;
        }
        auto T = TypeTable.find(Pd->ArgTypes[1]->Name);
        if (T != TypeTable.end() && !T->second->EquivTo &&
            std::any_of(M.Types.begin(), M.Types.end(), [&](auto &X) { return X.get() == T->second; })) {
          F = Pd.get();
          Of = T->second;
        }
      }
      if (!Found) {
        LogErrorAt(M.File, Line, "conversions " + Name + ": no function of this name is declared in this module");
      } else if (!F) {
        LogErrorAt(M.File, Line, "conversions " + Name + ": its type must be s -> t, where t is a kind of this module, and s another type, both without parameters");
      } else if (PredDecl *&L = Of->From[F->ArgTypes[0]->Name]; L && L != F) {
        LogErrorAt(M.File, Line, "conversions " + Name + ": " + L->Name + " is declared for these types already");
      } else {
        L = F;
      }
    }
  }

  bool run() {
    std::map<std::string, std::set<const Module *>> Public;
    for (auto &M : P.Modules) {
      for (auto &T : M->Types) {
        if (!T->Private) {
          Public[T->Name].insert(M.get());
        }
      }
    }
    for (auto &M : P.Modules) {
      for (auto &T : M->Types) {
        const std::string Name = T->Name;
        if (T->Private) {
          if (std::any_of(M->Types.begin(), M->Types.end(), [&](auto &O) { return O != T && O->Name == T->Name; })) {
            LogErrorAt(T->File, T->Line, "kind " + T->Name + " is declared twice");
            continue;
          }
          T->Name = M->Name + "." + T->Name;
        }
        const auto &Of = Public[Name];
        bool Several = !T->Private && Of.size() > 1;
        if (Several && M->Name != "builtin" &&
            std::any_of(Of.begin(), Of.end(), [](const Module *X) { return X->Name == "builtin"; })) {
          LogErrorAt(T->File, T->Line, "kind " + Name + " is built in; a private kind can have this name");
          continue;
        }
        Several &= M->Name != "builtin";
        if (Several) {
          T->Name = M->Name + "." + Name;
        }
        if (TypeTable.count(T->Name)) {
          LogErrorAt(T->File, T->Line, "kind " + Name + " is declared twice");
          continue;
        }
        if (Several) {
          Shared[Name].push_back(T.get());
        }
        TypeTable[T->Name] = T.get();
      }
    }
    for (auto &M : P.Modules) {
      std::set<std::string> &Modules = Scopes[M.get()].Modules;
      for (Module *X : closure(M.get())) {
        Modules.insert(X->Name);
      }
    }
    for (auto &M : P.Modules) {
      for (auto &C : M->Constants) {
        kinds(C.Ty, *M, C.File, C.Line);
      }
      for (auto &T : M->Types) {
        if (T->EquivTo) {
          kinds(T->EquivTo, *M, T->File, T->Line);
        }
      }
      for (auto &Pd : M->Preds) {
        for (auto &A : Pd->ArgTypes) {
          kinds(A, *M, Pd->File, Pd->Line);
        }
      }
    }
    if (ErrorCount) {
      return false;
    }
    for (auto &M : P.Modules) {
      for (auto &C : M->Constants) {
        if (!C.Private) {
          open(C.Name, {C.Ty}, C.File, C.Line);
        }
      }
      for (auto &T : M->Types) {
        if (T->EquivTo && !T->Private) {
          open(T->Name, {T->EquivTo}, T->File, T->Line);
        }
      }
      for (auto &Pd : M->Preds) {
        if (!Pd->Private) {
          open(Pd->Name, Pd->ArgTypes, Pd->File, Pd->Line);
        }
      }
    }
    for (auto &M : P.Modules) {
      for (auto &C : M->Constants) {
        constant(*M, C);
      }
      for (auto &T : M->Types) {
        if (T->EquivTo) {
          checkType(T->EquivTo, T->File, T->Line);
        }
      }
      for (auto &Pd : M->Preds) {
        for (auto &A : Pd->ArgTypes) {
          checkType(A, Pd->File, Pd->Line);
        }
      }
    }
    for (auto &M : P.Modules) {
      incomparable(*M);
      literals(*M);
      conversions(*M);
    }
    for (auto &M : P.Modules) {
      Scope &S = Scopes[M.get()];
      S.M = M.get();
      std::vector<Module *> Seen = closure(M.get());
      for (Module *X : Seen) {
        for (auto &Pd : X->Preds) {
          if (Pd->Private && X != M.get()) {
            S.Hidden[Pd->Name].push_back({X->Name, Pd->File, Pd->Line, Pd->arity() - (Pd->IsFunc ? 1 : 0)});
          } else if (Pd->IsFunc) {
            S.Funcs[key(Pd->Name, Pd->arity() - 1)].push_back(Pd.get());
          } else {
            S.Preds[key(Pd->Name, Pd->arity())].push_back(Pd.get());
          }
        }
        for (auto &T : X->Types) {
          S.Types[key(T->Name, T->Params.size())].push_back(T.get());
        }
      }
      for (auto &Entry : TypeTable) {
        for (auto &C : Entry.second->Ctors) {
          const Module *Of = CtorModule[C.get()].first;
          if (std::find(Seen.begin(), Seen.end(), Of) == Seen.end()) {
            continue;
          }
          if (C->Private && Of != M.get()) {
            S.Hidden[C->Name].push_back({Of->Name, Of->File, CtorModule[C.get()].second, C->Args.size()});
          } else {
            S.Ctors[key(C->Name, C->Args.size())].push_back(C.get());
          }
        }
      }
    }
    return ErrorCount == 0;
  }
};

} // namespace

bool resolveProgram(Program &P) { return Resolver(P).run(); }
