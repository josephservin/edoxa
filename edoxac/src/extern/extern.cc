// The glue of extern blocks.
//
//   extern c "math.h" link "m" { func hypot  real -> real -> real. }
//
// gives a C++ file that includes math.h and defines the symbol of the
// predicate, twice: the first takes numbers as numbers and is what compiled code
// calls; the second takes terms, for calls through a variable and for -g:
//
//   extern "C" int32_t edoxa_x_m_0_n(double a1, double a2, double *a3) { ... hypot(a1, a2) ... }
//   extern "C" int32_t edoxa_x_m_0(edoxaTerm **a) { ... edoxa_x_m_0_n(...) ... }
//
// edoxac does not read the header: the C++ compiler, which links every program
// anyway, checks the call and the conversions (runtime/edoxa_extern.h). #line
// makes it report errors at the declaration in the .edoxa file.
#include "extern/extern.h"

#include "check/check.h"
#include "logger/logger.h"

#include <algorithm>
#include <cctype>
#include <cstdlib>
#include <map>
#include <set>

std::string cString(const std::string &S) {
  std::string R = "\"";
  for (char C : S) {
    if (C == '"' || C == '\\') {
      R += '\\';
    }
    R += C;
  }
  return R + "\"";
}

namespace {

void addNew(std::vector<std::string> &V, const std::string &S) {
  if (std::find(V.begin(), V.end(), S) == V.end()) {
    V.push_back(S);
  }
}

// How the values of a type go to C and back
struct Conversion {
  std::string As;          // the class of edoxa_extern.h that converts them
  std::string CType;       // a kind of an extern block: its C type
  const TypeDef *Kind = nullptr;
  const char *Native = "edoxaTerm *"; // as compiled code passes them
  bool owned() const { return Kind && !Kind->CFree.empty(); }
};

// (the name of a private kind starts with its module)
std::string freeClass(const TypeDef &D) { return "edoxa_free_" + D.Module + "_" + D.Name.substr(D.Name.rfind('.') + 1); }

Conversion conversion(const TypeP &T0) {
  TypeP T = expandType(T0);
  Conversion C;
  C.As = "edoxa_extern::AsTerm"; // a list, a variable, ...: the C code gets the term
  if (T->K != Type::Con || !T->Args.empty()) {
    return C;
  }
  if (T->Name == "int" || T->Name == "real" || T->Name == "string") {
    C.As = std::string("edoxa_extern::") + (T->Name == "int" ? "AsInt" : T->Name == "real" ? "AsReal" : "AsString");
    C.Native = T->Name == "int" ? "int64_t " : T->Name == "real" ? "double " : C.Native;
    return C;
  }
  TypeDef *D = typeDefByName(T->Name);
  if (!D || D->CType.empty()) {
    return C;
  }
  C.Kind = D;
  C.CType = D->CType;
  C.As = D->CFree.empty() ? "edoxa_extern::AsKind<" + C.CType + ">"
                          : "edoxa_extern::AsOwned<" + C.CType + ", " + freeClass(*D) + ">";
  return C;
}

bool isWord(char C) { return isalnum((unsigned char)C) || C == '_'; }

// Does Code contain the text W, and not as a part of a longer name?
bool mentions(const std::string &Code, const std::string &W) {
  for (size_t I = Code.find(W); !W.empty() && I != std::string::npos; I = Code.find(W, I + 1)) {
    if ((I == 0 || !isWord(Code[I - 1]) || !isWord(W[0])) &&
        (I + W.size() == Code.size() || !isWord(Code[I + W.size()]) || !isWord(W.back()))) {
      return true;
    }
  }
  return false;
}

// $1, $2, ... become Args[0], Args[1], ..., and ', ...)' the arguments after the
// last of them, as C passes them to a function like printf. Strings and
// characters of C stay as they are.
bool placeholders(const std::string &Code, const std::vector<std::string> &Args, std::string &Out, bool &Any,
                  std::vector<bool> &Used) {
  size_t Last = 0;
  std::vector<size_t> Dots; // places in Out
  for (size_t I = 0; I < Code.size(); ++I) {
    char C = Code[I];
    if (C == '"' || (C == '\'' && (I == 0 || !isWord(Code[I - 1])))) {
      size_t E = I + 1;
      while (E < Code.size() && Code[E] != C) {
        E += Code[E] == '\\' ? 2 : 1;
      }
      Out += Code.substr(I, E - I + 1);
      I = E;
      continue;
    }
    if (C == '.' && Code.compare(I, 3, "...") == 0) {
      size_t B = Code.find_last_not_of(" \t", I ? I - 1 : 0), E = Code.find_first_not_of(" \t", I + 3);
      if (I && B != std::string::npos && Code[B] == ',' && E != std::string::npos && Code[E] == ')') {
        Dots.push_back(Out.size());
      }
      Out += "...";
      I += 2;
      continue;
    }
    if (C != '$' || I + 1 >= Code.size() || !isdigit((unsigned char)Code[I + 1])) {
      Out += C;
      continue;
    }
    size_t K = 0;
    while (I + 1 < Code.size() && isdigit((unsigned char)Code[I + 1])) {
      K = std::min<size_t>(K * 10 + (size_t)(Code[++I] - '0'), 100000);
    }
    if (K < 1 || K > Args.size()) {
      return false;
    }
    Any = Used[K - 1] = true;
    Last = std::max(Last, K);
    Out += Args[K - 1];
  }
  if (Dots.size() == 1 && Last < Args.size()) {
    std::string Rest;
    for (size_t K = Last; K < Args.size(); ++K) {
      Rest += (K > Last ? ", " : "") + ("edoxa_extern::vararg(" + Args[K]) + ")";
      Used[K] = true;
    }
    Out.replace(Dots[0], 3, Rest);
    Any = true;
  }
  return true;
}

// Does the code only pass the string Arg to functions, or ask for its size() and
// data()? Then it needs no std::string, which would copy the bytes. In C++ the
// parameter may be anything, so that only the second counts.
bool viewed(const std::string &Code, const std::string &Arg, bool IsC) {
  IsC &= Code.find("std::") == std::string::npos;
  for (size_t I = Code.find(Arg); I != std::string::npos; I = Code.find(Arg, I + 1)) {
    size_t E = I + Arg.size();
    if (E < Code.size() && isdigit((unsigned char)Code[E])) {
      continue; // $1 in $12
    }
    if (Code.compare(E, 6, ".size(") == 0 || Code.compare(E, 6, ".data(") == 0) {
      continue;
    }
    size_t B = I ? Code.find_last_not_of(" \t", I - 1) : std::string::npos, A = Code.find_first_not_of(" \t", E);
    if (!IsC || B == std::string::npos || A == std::string::npos || (Code[B] != '(' && Code[B] != ',') ||
        (Code[A] != ')' && Code[A] != ',')) {
      return false;
    }
  }
  return true;
}

bool glue(const PredDecl &P, bool IsC, std::string &Out) {
  auto error = [&](const std::string &Msg) {
    LogErrorAt(P.File, P.Line, "extern " + P.Name + ": " + Msg);
    return false;
  };
  size_t N = P.IsFunc ? P.arity() - 1 : P.arity(); // the arguments of the C code
  std::string Types, Read, Outs, Params, Wrapped, Plain, ResultAs;
  std::string Header, Pass, Places, Unify; // the parameters of f_n; how f calls it
  bool Dollar = P.CCode.find('$') != std::string::npos;
  std::vector<std::string> Args; // what stands for them in the code
  bool Numbers = false;
  int Kept = 0;
  for (size_t I = 0; I < P.arity(); ++I) {
    std::string X = "edoxa_x" + std::to_string(I + 1), A = "edoxa_a" + std::to_string(I + 1);
    std::string Term = "edoxa_t[" + std::to_string(I) + "]", Comma = I ? ", " : "";
    auto Parameter = [&](const std::string &Native, bool In) {
      Header += Comma + Native + (In ? "" : "*") + A;
      if (In) {
        Pass += Comma + (Native == "int64_t " ? "edoxa_int_value(" + Term + ")"
                         : Native == "double " ? "edoxa_float_value(" + Term + ")" : Term);
      } else {
        Places += "  " + Native + A + "{};\n";
        Pass += Comma + "&" + A;
        Unify += " && edoxa_unify(" + Term + ", edoxa_extern::term(" + A + "))";
      }
    };
    std::string V = "edoxa_v" + std::to_string(I + 1), W = V;
    TypeP T = expandType(P.ArgTypes[I]);
    if (I < N && (T->K == Type::Pred || T->K == Type::Func)) {
      // a callback: a type without a state, and its closure for the time of the call
      if (!P.Modes[0].Args[I].In) {
        return error("a callback must be an argument in mode in");
      }
      Parameter("edoxaTerm *", true);
      std::string Name = "edoxa_cb_" + P.Foreign + "_" + std::to_string(I + 1), Ps, Res = "edoxa_extern::Goal";
      for (size_t J = 0; J < T->Args.size(); ++J) {
        Conversion C = conversion(T->Args[J]);
        if (T->K == Type::Func && J + 1 == T->Args.size()) {
          Res = C.As;
        } else {
          Ps += ", " + C.As;
        }
      }
      Types += "using " + Name + " = edoxa_extern::Callback<struct " + Name + "_tag, " + Res + Ps + ">;\n";
      Read += "  " + Name + "::Frame " + V + "(" + A + ");\n";
      Args.push_back(Name + "{}");
      continue;
    }
    Conversion C = conversion(T);
    Parameter(C.Native, P.Modes[0].Args[I].In);
    if (I == N) {
      ResultAs = C.As;
      break;
    }
    bool Frees = P.Frees[I];
    if (Frees && !C.owned()) {
      return error("the mode free is for a kind that says how it is freed (kind k = \"type *\" free \"f\".)");
    }
    if (!P.Modes[0].Args[I].In) {
      Read += "  edoxa_extern::Out<" + C.As + "> " + V + ";\n";
      Outs += " && " + V + ".give(*" + A + ", edoxa_c)";
    } else if (C.owned()) {
      Frees |= mentions(P.CCode, C.Kind->CFree);
      Read += "  " + C.CType + " " + V + " = " + C.As + "::from(" + A + ", edoxa_c" + (Frees ? ", true" : "") + ");\n";
      if (!Frees) {
        if (++Kept > 16) {
          return error("too many arguments");
        }
        Read += "  edoxa_c.keep(" + A + ");\n";
      }
    } else if (C.Kind) {
      Read += "  " + C.CType + " " + V + " = " + C.As + "::from(" + A + ", edoxa_c);\n";
    } else if (C.As == "edoxa_extern::AsInt") {
      Read += "  int64_t " + V + " = " + A + ";\n";
      W = "edoxa_extern::Int(" + V + ", edoxa_c.fn)";
      Numbers = true;
    } else if (C.As == "edoxa_extern::AsReal") {
      Read += "  double " + V + " = " + A + ";\n";
      W = "edoxa_extern::Real(" + V + ")";
      Numbers = true;
    } else if (C.As == "edoxa_extern::AsTerm") {
      Read += "  edoxa_extern::Term " + V + "{" + A + "};\n";
    } else if (Dollar ? viewed(P.CCode, "$" + std::to_string(I + 1), IsC) : IsC) {
      Read += "  edoxa_extern::View " + V + "(" + A + ", edoxa_c.fn);\n";
    } else {
      Read += "  edoxa_extern::Str " + V + " = edoxa_extern::str(" + A + ", edoxa_c.fn);\n";
    }
    std::string Sep = Params.empty() ? "" : ", ";
    Params += Sep + "const auto &" + X;
    Wrapped += Sep + W;
    Plain += Sep + V;
    Args.push_back(X);
  }
  std::string Code;
  bool Whole = false;
  std::vector<bool> Used(N);
  if (!placeholders(P.CCode, Args, Code, Whole, Used)) {
    return error("the C code names an argument that does not exist: " + P.CCode);
  }
  if (Whole) {
    for (size_t I = 0; I < N; ++I) {
      if (!Used[I]) {
        return error("the C code does not use $" + std::to_string(I + 1));
      }
    }
  } else if (N) {
    std::string List;
    for (auto &A : Args) {
      List += (List.empty() ? "" : ", ") + A;
    }
    Code += "(" + List + ")";
  } else if (Code.empty() || Code.back() != ')') {
    Code = P.IsFunc ? "edoxa_extern::valueOrCall(" + Code + ")" : Code + "()";
  }
  std::string Line = "#line " + std::to_string(P.Line) + " " + cString(P.File) + "\n";
  // (call returns by value: C++ code may give a reference to its argument.)
  // The numbers go as Int and Real, which fit the parameter or complain. Where
  // C++ cannot choose with them (overloaded functions, $1 + 1) they go plain.
  std::string F = Types + "extern \"C\" int32_t " + P.Foreign + "_n(" + Header + ") {\n" +
                  "  edoxa_extern::Call edoxa_c(" + cString(P.Name) + ");\n" + Read;
  F += "  auto edoxa_call_ = [&](" + Params + ") -> auto {\n    return " + Code + ";\n  };\n";
  auto Finish = [&](const std::string &Call) {
    std::string S = "    return edoxa_extern::guard(edoxa_c.fn, [&] {\n";
    if (P.IsFunc) {
      S += "      return " + ResultAs + "::to(" + Call + ", edoxa_c, *edoxa_a" + std::to_string(N + 1) + ");\n";
    } else {
      S += "      return edoxa_extern::succeeds([&]() -> decltype(auto) { return " + Call + "; })" + Outs + ";\n";
    }
    return S + "    });\n";
  };
  // An expression with a lambda cannot be tried out in this way (decltype)
  bool Lambda = Code.find("](") != std::string::npos;
  if (Numbers && !Lambda) {
    F += "  auto edoxa_fits_ = [&](" + Params + ") -> decltype((void)(" + Code + ")) {};\n";
    // the parameters auto & make the choice depend on a template
    F += "  return [&](auto &edoxa_call_, auto &edoxa_fits_) -> int32_t {\n"
         "    if constexpr (requires { edoxa_fits_(" + Wrapped + "); }) {\n  " + Finish("edoxa_call_(" + Wrapped + ")") +
         "    } else {\n  " + Finish("edoxa_call_(" + Plain + ")") + "    }\n  }(edoxa_call_, edoxa_fits_);\n";
  } else {
    F += Finish("edoxa_call_(" + (Lambda ? Wrapped : Plain) + ")");
  }
  F += "}\nextern \"C\" int32_t " + P.Foreign + "(edoxaTerm **edoxa_t) {\n  (void)edoxa_t;\n" + Places + "  return " +
       P.Foreign + "_n(" + Pass + ")" + Unify + ";\n}\n";
  // every line is reported as the declaration
  for (size_t I = 0, E; I < F.size(); I = E + 1) {
    E = F.find('\n', I);
    Out += Line + F.substr(I, E - I + 1);
  }
  return true;
}

// The function that frees the pointers of a kind
bool freeGlue(const TypeDef &D, std::string &Out) {
  std::string Code;
  bool Whole = false;
  std::vector<bool> Used(1);
  if (!placeholders(D.CFree, {"edoxa_p"}, Code, Whole, Used)) {
    LogErrorAt(D.File, D.Line, "kind " + D.Name + ": the code that frees it has one argument, $1");
    return false;
  }
  if (!Whole) {
    Code += "(edoxa_p)";
  }
  std::string Line = "#line " + std::to_string(D.Line) + " " + cString(D.File) + "\n";
  Out += Line + "struct " + freeClass(D) + " {\n" + Line + "  static constexpr const char *kind = " + cString(D.Name) +
         ";\n" + Line + "  static void free(" + D.CType + " edoxa_p) { (void)(" + Code + "); }\n" + Line + "};\n";
  return true;
}

// ---- Rust ------------------------------------------------------------------
//
//   extern rust "policy.rs" { type report (in, in) det int -> int -> o. }
//   export rust { func decide int -> int -> int. }
//
// give the text of a Rust module that must be called edoxa in its crate. It
// needs only core, so that it can be a part of a kernel or of a program without
// an operating system:
//
//   extern "C" fn edoxa_rust_m_report_2_n(a1: i64, a2: i64) -> i32 { ... crate::policy::report(...) ... }
//   pub fn decide(a1: i64, a2: i64) -> i64 { ... edoxa_export_m_decide_3(a1, a2, &mut r1) ... }
//
// rustc checks the calls and chooses the conversions.

const char *RustHead = R"(// Written by edoxac from the blocks extern rust and export rust: changes are lost.
// This is the module `edoxa` of a crate. It needs only `core`.
#![allow(dead_code, unused_imports, unused_parens, unused_braces, unused_unsafe, clippy::all)]

/// What an int (S = i64) or a real (S = f64) of Edoxa can be given as
#[diagnostic::on_unimplemented(message = "a Rust function called from Edoxa takes numbers, not `{Self}`", label = "an int goes to an integer type, a real to f64")]
pub trait EdoxaArgument<S>: Sized {
    fn edoxa_from(value: S) -> Option<Self>;
}
/// What can be given to Edoxa as an int (S = i64) or a real (S = f64)
#[diagnostic::on_unimplemented(message = "a Rust function called from Edoxa gives numbers, not `{Self}`", label = "an int comes from an integer type, a real from f64 or f32")]
pub trait EdoxaResult<S>: Sized {
    fn edoxa_to(self) -> Option<S>;
}
macro_rules! edoxa_integers {
    ($($t:ty)*) => { $(
        impl EdoxaArgument<i64> for $t {
            #[inline(always)]
            fn edoxa_from(value: i64) -> Option<Self> { value.try_into().ok() }
        }
        impl EdoxaResult<i64> for $t {
            #[inline(always)]
            fn edoxa_to(self) -> Option<i64> { self.try_into().ok() }
        }
    )* };
}
edoxa_integers!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize);
impl EdoxaArgument<f64> for f64 {
    #[inline(always)]
    fn edoxa_from(value: f64) -> Option<Self> { Some(value) }
}
impl EdoxaResult<f64> for f64 {
    #[inline(always)]
    fn edoxa_to(self) -> Option<f64> { Some(self) }
}
impl EdoxaResult<f64> for f32 {
    #[inline(always)]
    fn edoxa_to(self) -> Option<f64> { Some(self as f64) }
}
#[inline(always)]
fn edoxa_arg<S, T: EdoxaArgument<S>>(value: S, what: &'static str) -> T {
    T::edoxa_from(value).expect(what)
}
#[inline(always)]
fn edoxa_res<S, T: EdoxaResult<S>>(value: T, what: &'static str) -> S {
    value.edoxa_to().expect(what)
}
)";

// A name of Edoxa in Rust, or "" if it cannot be one
std::string rustName(const std::string &N) {
  static const std::set<std::string> Keywords = {
      "abstract", "as",     "async", "await", "become", "box",   "break",  "const",  "continue", "do",     "dyn",
      "else",     "enum",   "extern", "false", "final", "fn",    "for",    "gen",    "if",       "impl",   "in",
      "let",      "loop",   "macro", "match", "mod",    "move",  "mut",    "override", "priv",   "pub",    "ref",
      "return",   "static", "struct", "trait", "true",  "try",   "type",   "typeof", "unsafe",   "unsized", "use",
      "virtual",  "where",  "while", "yield"};
  if (N == "self" || N == "super" || N == "crate" || N == "_" || N.empty() || isdigit((unsigned char)N[0]) ||
      !std::all_of(N.begin(), N.end(), isWord)) {
    return "";
  }
  return Keywords.count(N) ? "r#" + N : N;
}

struct RustGlue {
  ExternGlue &Out;
  std::map<std::string, std::string> Files; // the name of a module: its file
  std::map<std::string, const PredDecl *> Exported;
  bool Ok = true;

  void error(const PredDecl &P, const std::string &Msg) {
    LogErrorAt(P.File, P.Line, P.Name + ": " + Msg);
    Ok = false;
  }

  void add(const std::string &Text, const std::string &File = "", int Line = 0) {
    Out.Rust += Text;
    Out.RustFrom.insert(Out.RustFrom.end(), (size_t)std::count(Text.begin(), Text.end(), '\n'), {File, Line});
  }

  // i64 or f64 for each argument; empty after an error
  std::vector<std::string> types(const PredDecl &P) {
    std::vector<std::string> Ts;
    for (auto &T0 : P.ArgTypes) {
      TypeP T = expandType(T0);
      bool Number = T->K == Type::Con && T->Args.empty();
      if (Number && T->Name == "int") {
        Ts.push_back("i64");
      } else if (Number && T->Name == "real") {
        Ts.push_back("f64");
      } else {
        error(P, "Rust gets and gives int and real, not " + T0->str());
        return {};
      }
    }
    return Ts;
  }

  // (r1, r2), or r1 without parentheses
  static std::string tuple(const std::vector<std::string> &Xs) {
    std::string S;
    for (auto &X : Xs) {
      S += (S.empty() ? "" : ", ") + X;
    }
    return Xs.size() == 1 ? S : "(" + S + ")";
  }

  // The function that Edoxa calls
  void called(const PredDecl &P, const std::string &Path) {
    std::vector<std::string> Ts = types(P);
    if (Ts.size() != P.arity()) {
      return;
    }
    if (rustName(P.Name).empty()) {
      return error(P, "what Rust implements needs a name without '");
    }
    auto What = [&](const std::string &Of) { return cString(P.Name + ": " + Of + " is out of the range of its type"); };
    std::string Params, Checked, Store;
    std::vector<std::string> Places, Results; // for $1, $2, ...: what stands for them
    std::vector<bool> Used(P.arity());
    for (size_t I = 0; I < P.arity(); ++I) {
      std::string N = std::to_string(I + 1), A = "edoxa_a" + N;
      bool In = P.Modes[0].Args[I].In;
      Params += (I ? ", " : "") + A + ": " + (In ? "" : "*mut ") + Ts[I];
      Places.push_back(A);
      if (In) {
        Checked += (Checked.empty() ? "" : ", ") + ("edoxa_arg(" + A) + ", " + What("argument " + N) + ")";
      } else {
        Used[I] = true;
        Results.push_back("edoxa_r" + N);
        // SAFETY: Edoxa gives the address of a place for each result
        Store += "unsafe { *" + A + " = edoxa_res(edoxa_r" + N + ", " + What("result " + std::to_string(Results.size())) + ") }; ";
      }
    }
    std::string Code;
    if (P.CCode.find('$') != std::string::npos) {
      bool Whole = false;
      std::vector<bool> Named(P.arity());
      if (!placeholders(P.CCode, Places, Code, Whole, Named)) {
        return error(P, "the Rust code names an argument that does not exist: " + P.CCode);
      }
      for (size_t I = 0; I < P.arity(); ++I) {
        if (Named[I] && Used[I]) {
          return error(P, "$" + std::to_string(I + 1) + " is a result: the Rust code returns it");
        }
        if (!Named[I] && !Used[I]) {
          return error(P, "the Rust code does not use $" + std::to_string(I + 1));
        }
      }
    } else {
      // a name alone is in the file of the block: so rustc says it if it is missing or private
      bool Name = std::all_of(P.CCode.begin(), P.CCode.end(), isWord);
      if (Name && rustName(P.CCode).empty()) {
        return error(P, "needs the name of a function of Rust, not '" + P.CCode + "'");
      }
      Code = Name ? Path + rustName(P.CCode) : P.CCode;
      if (!Checked.empty() || Code.back() != ')') {
        Code += "(" + Checked + ")";
      }
    }
    bool Det = P.Modes[0].D == Det::Det;
    std::string R = tuple(Results), Body;
    if (Det) {
      Body = "let " + R + " = " + Code + "; " + Store + "1";
    } else if (Results.empty()) {
      Body = "let edoxa_ok: bool = " + Code + "; edoxa_ok as i32";
    } else {
      Body = "if let Some(" + R + ") = " + Code + " { " + Store + "1 } else { 0 }";
    }
    add("    // " + P.Name + ", " + P.File + ":" + std::to_string(P.Line) + "\n    #[unsafe(no_mangle)]\n" +
            "    unsafe extern \"C\" fn " + P.Foreign + "_n(" + Params + ") -> i32 {\n        " + Body + "\n    }\n",
        P.File, P.Line);
  }

  void block(const Module &M, size_t Index) {
    const Module::ExternBlock &B = M.Externs[Index];
    size_t S = M.File.rfind('/');
    std::string Dir = S == std::string::npos ? "." : M.File.substr(0, S), Uses, Path = "crate::";
    for (auto &F : B.Headers) {
      std::string Full = F[0] == '/' ? F : Dir + "/" + F, Stem = F.substr(F.rfind('/') + 1);
      bool IsRust = Stem.size() > 3 && Stem.compare(Stem.size() - 3, 3, ".rs") == 0;
      Stem = IsRust ? Stem.substr(0, Stem.size() - 3) : "";
      if (Stem == "edoxa" || rustName(Stem) != Stem || Stem.empty()) {
        LogErrorAt(M.File, B.Line, "extern rust: '" + F + "' must be a file whose name is that of a Rust module, as policy.rs, and not edoxa.rs");
        Ok = false;
        continue;
      }
      if (char *Real = realpath(Full.c_str(), nullptr)) {
        Full = Real;
        free(Real);
      }
      auto [It, New] = Files.insert({Stem, Full});
      if (!New && It->second != Full) {
        LogErrorAt(M.File, B.Line, "extern rust: two files have the name of the Rust module " + Stem);
        Ok = false;
      }
      Uses += "    use crate::" + Stem + "::*;\n";
      Path = B.Headers.size() == 1 ? "crate::" + Stem + "::" : "";
    }
    add("\nmod edoxa_" + M.Name + "_" + std::to_string(Index) + " {\n    use super::{edoxa_arg, edoxa_res};\n" +
            (Uses.empty() ? "    use crate::*;\n" : Uses), M.File, B.Line);
    for (auto &P : M.Preds) {
      if (P->Extern == (int)Index) {
        called(*P, Path);
      }
    }
    add("}\n");
  }

  // The function that calls Edoxa
  void exported(const Module::Export &E) {
    const PredDecl &P = *E.P;
    std::string Name = rustName(P.Name);
    if (Name.empty() || Name == "start" || Name.rfind("edoxa_", 0) == 0) {
      return error(P, "a function of Rust cannot have this name here: export it by another one");
    }
    auto [It, New] = Exported.insert({Name, &P});
    if (!New) {
      return error(P, "exported to Rust twice, here and at " + It->second->File + ":" + std::to_string(It->second->Line));
    }
    std::vector<std::string> Ts = types(P);
    if (Ts.size() != P.arity()) {
      return;
    }
    std::string Outside, Params, Args, Places;
    std::vector<std::string> Results, Gives;
    for (size_t I = 0; I < P.arity(); ++I) {
      std::string A = "a" + std::to_string(I + 1), Comma = I ? ", " : "";
      Outside += Comma + A + ": " + (E.In[I] ? "" : "*mut ") + Ts[I];
      Args += Comma + (E.In[I] ? "" : "&mut ") + A;
      if (E.In[I]) {
        Params += (Params.empty() ? "" : ", ") + A + ": " + Ts[I];
      } else {
        Places += "    let mut " + A + ": " + Ts[I] + " = Default::default();\n";
        Results.push_back(A);
        Gives.push_back(Ts[I]);
      }
    }
    bool Det = E.D == Det::Det, None = Results.empty();
    std::string Type = tuple(Gives), R = tuple(Results);
    Type = Det ? (None ? "" : " -> " + Type) : None ? " -> bool" : " -> Option<" + Type + ">";
    std::string Body = Places + "    // SAFETY: edoxac has made this function with these types\n    " + (Det ? "" : "let found = ") +
                       "unsafe { " + E.symbol() + "(" + Args + ") }" + (Det ? "" : " != 0") + ";\n";
    if (Det) { // it returns only with a solution (codegen.cc)
      Body += None ? "" : "    " + R + "\n";
    } else {
      Body += None ? "    found\n" : "    if found { Some(" + R + ") } else { None }\n";
    }
    add("\nunsafe extern \"C\" {\n    fn " + E.symbol() + "(" + Outside + ") -> i32;\n}\n/// `" + P.Name + "`, " + P.File + ":" +
            std::to_string(P.Line) + "\npub fn " + Name + "(" + Params + ")" + Type + " {\n" + Body + "}\n",
        P.File, P.Line);
  }

  bool run(const Program &P) {
    bool Any = false, Calls = false;
    for (auto &M : P.Modules) {
      Any |= !M->Exports.empty();
      for (auto &B : M->Externs) {
        Calls |= B.Rust;
      }
    }
    if (!Any && !Calls) {
      return true;
    }
    add(RustHead);
    for (auto &M : P.Modules) {
      for (size_t I = 0; I < M->Externs.size(); ++I) {
        if (M->Externs[I].Rust) {
          block(*M, I);
        }
      }
      for (auto &E : M->Exports) {
        exported(E);
      }
    }
    if (!P.Main->findPred("main", 0, false)) {
      std::string Start = "edoxa_start_" + P.Main->Name;
      add("\nunsafe extern \"C\" {\n    fn " + Start + "();\n}\n/// Call this once, after the runtime of Edoxa is ready and before "
          "any other function here\npub fn start() {\n    // SAFETY: it only tells the runtime the names of the constructors\n"
          "    unsafe { " + Start + "() }\n}\n");
    }
    if (Calls) {
      Out.RustRoot = "// Written by edoxac: the crate of the extern rust blocks\n";
      for (auto &F : Files) {
        Out.RustRoot += "#[path = " + cString(F.second) + "]\npub mod " + F.first + ";\n";
      }
    }
    return Ok;
  }
};

} // namespace

bool externGlue(const Program &P, ExternGlue &Out) {
  std::string Includes, CIncludes, Frees, Body;
  bool Ok = RustGlue{Out, {}, {}}.run(P);
  for (auto &M : P.Modules) {
    if (M->Externs.empty()) {
      continue;
    }
    size_t S = M->File.rfind('/');
    std::string Dir = S == std::string::npos ? "." : M->File.substr(0, S);
    addNew(Out.IncludeDirs, Dir);
    for (auto &B : M->Externs) {
      for (auto &H : B.Rust ? std::vector<std::string>() : B.Headers) {
        std::string I = "#line " + std::to_string(B.Line) + " " + cString(M->File) + "\n#include \"" + H + "\"\n";
        (B.C ? CIncludes : Includes) += I;
      }
      for (auto &L : B.Libs) {
        // a name for -l, or a file beside the module
        bool IsFile = L.find('/') != std::string::npos;
        addNew(IsFile ? Out.Files : Out.Libs, IsFile && L[0] != '/' ? Dir + "/" + L : L);
      }
      for (auto &F : B.Sources) {
        addNew(Out.Files, F[0] == '/' ? F : Dir + "/" + F);
      }
    }
    for (auto &D : M->Types) {
      if (!D->CFree.empty()) {
        Ok &= freeGlue(*D, Frees);
      }
    }
    for (auto &Pd : M->Preds) {
      if (Pd->Extern >= 0 && !M->Externs[Pd->Extern].Rust) {
        Ok &= glue(*Pd, M->Externs[Pd->Extern].C, Body);
      }
    }
  }
  if (Body.empty() && Includes.empty() && CIncludes.empty()) {
    return Ok;
  }
  Out.Text = "// Written by edoxac for the extern blocks of the program\n#include <edoxa_extern.h>\n";
  if (!CIncludes.empty()) {
    // The headers of the standard library come first: in C++ they contain
    // templates, which cannot stand inside extern "C"
    for (const char *H : {"cassert", "cctype", "cerrno", "cfenv", "cfloat", "cinttypes", "climits", "clocale", "cmath",
                          "csetjmp", "csignal", "cstdarg", "cstddef", "cstdint", "cstdio", "cstdlib", "cstring",
                          "ctime", "cwchar", "cwctype"}) {
      Out.Text += std::string("#include <") + H + ">\n";
    }
  }
  Out.Text += Includes;
  if (!CIncludes.empty()) {
    Out.Text += "extern \"C\" {\n" + CIncludes + "}\n";
  }
  // Numbers that go plain must not lose anything on the way
  Out.Text += "#line 1 \"edoxa extern glue\"\n#pragma GCC diagnostic error \"-Wfloat-conversion\"\n"
              "#pragma GCC diagnostic error \"-Wformat\"\n"
              "#ifdef __clang__\n#pragma GCC diagnostic error \"-Wshorten-64-to-32\"\n#endif\n\n" + Frees + Body;
  return Ok;
}
