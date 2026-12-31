// Semantic analysis passes of the Edoxa compiler.
#ifndef EDOXA_CHECK_H
#define EDOXA_CHECK_H

#include <map>
#include <set>
#include <string>
#include <vector>

#include "hlds/hlds.h"

// The names visible in a module: its own declarations and the exported
// declarations of the modules it imports (and of the builtin module).
struct Scope {
  Module *M = nullptr;
  std::map<std::string, std::vector<TypeDef *>> Types;  // "name/arity"
  std::map<std::string, std::vector<Ctor *>> Ctors;     // "name/arity"
  std::map<std::string, std::vector<PredDecl *>> Preds; // "name/arity" (preds)
  std::map<std::string, std::vector<PredDecl *>> Funcs; // "name/arity" (func arity without result)

  std::vector<PredDecl *> preds(const std::string &Name, size_t Arity) const;
  std::vector<PredDecl *> funcs(const std::string &Name, size_t Arity) const;
  std::vector<Ctor *> ctors(const std::string &Name, size_t Arity) const;
  // All predicates/functions with this name and at least MinArity arguments
  std::vector<PredDecl *> callables(const std::string &Name, size_t MinArity) const;

  // In all of them a Name such as lists.member is the one that lists declares
  std::set<std::string> Modules; // the modules that are visible
  struct HiddenName {
    std::string Module, File;
    int Line = 0;
    size_t Arity = 0;
  };
  std::map<std::string, std::vector<HiddenName>> Hidden; // the private names of these modules
  // The error for a Name that is not found: What it is, unless it is private somewhere
  std::string missing(const std::string &What, const std::string &Name, size_t Arity) const;
};

// Global table of type definitions by qualified name
TypeDef *typeDefByName(const std::string &Qualified);

// Expand equivalence types at the top of T
TypeP expandType(const TypeP &T);

const Scope &scopeOf(const Module *M);
const Scope *scopeNamed(const std::string &Module); // null if there is no such module

// The modules that M sees: itself and its accumulated modules, transitively, but not what
// another one accumulates privately
std::vector<Module *> visibleModules(const Program &P, Module *M);

// The real numbers of the language (reals.cc). useReals, before the passes: modules that use
// creal, rcons, ... and see no declaration accumulate creals. True: there are some
bool isRealName(const std::string &N);
bool useReals(Program &P);
// After typecheckProgram: intervals and bounds that are written out must be right
bool boundsProgram(const Program &P);

// Passes, in order. Each returns false when errors were reported.
bool resolveProgram(Program &P);   // names, scopes, kinds and constructors
bool typecheckProgram(Program &P); // types, overloading, constructor/function resolution
bool flattenProgram(Program &P);   // function calls, lambdas -> closures
bool rulesProgram(Program &P);     // rules_of, theory_of: clauses as terms (meta.cc)
// explain G P becomes G with its proof. Of main, for tests: 1: main is run with its
// proof; 2: which looks into the library too
bool explainProgram(Program &P, int OfMain = 0);
// check and never (checks.cc). runChecks: compile and run them, as a program of their
// own, and report what they find. In the edoxac that compiles this program,
// checksMain makes them its main and checksPure refuses what reaches outside
bool hasChecks(const Program &P);
bool runChecks(const Program &P, const std::string &Edoxac, const std::string &Input,
               const std::vector<std::string> &Includes, int Seconds, bool WrapInts);
void checksMain(Program &P);
bool checksPure(const Program &P);
bool buffersProgram(Program &P);     // with_buffer, and where a buffer may be (buffers.cc)
bool repeatsProgram(const Program &P); // the goals of repeats p only compute (repeats.cc)
// table p (table.cc): tabledProgram marks the predicates; tableProgram gives them
// their new clauses, when nothing needs the old ones any more
bool tabledProgram(Program &P);
bool tableProgram(Program &P);
std::vector<PredDecl *> mentioned(const PredDecl *P); // in its clauses (checks.cc)
std::vector<PredDecl *> mentioned(const GoalP &G);
bool computes(const std::string &Foreign);           // this function of the runtime does nothing else
void constantsProgram(Program &P);   // constant expressions are computed once (constants.cc)
bool inferProgram(Program &P);     // procedures, groundness, determinism (no declarations needed)
// Warnings for private predicates and functions that are never used (checks.cc), after
// flattenProgram: later passes change what a clause mentions
void warnUnused(const Program &P);
// Warnings for forgotten cases of functions, and of predicates if asked (cases.cc),
// after inferProgram; and
// the first few patterns of the arguments In that no clause of P matches, or ""
void warnCases(const Program &P, bool Predicates);
std::string missingCases(const PredDecl &P, const std::vector<bool> &In);
// Do these clauses together match every input? False if that is not certain
bool coverAll(const std::vector<const Clause *> &Cs, const std::vector<bool> &In);

#endif
