---
title: "The Edoxa Language Reference"
date: "2026-12-16"
geometry: margin=2.2cm
fontsize: 11pt
colorlinks: true
---

Edoxa is a statically typed logic programming language for agents. It has three
layers:

- **λProlog logic** (Miller & Nadathur, *Programming with Higher-Order
  Logic*): kinds, types, clauses, abstractions `X\ t`, `pi`, `sigma`, `=>`;
- **π-calculus processes**, which are goals: `C ! V`, `C ? X`, `P | Q`,
  `(P) + (Q)`, `nu c\ P`, `bang`, `spawn`;
- **blocks**, which describe agents, legal orders and logical models:
  `agent`, `template`, `system`, `model`.

`edoxac` compiles a Edoxa program through LLVM to a native executable.

This reference describes the language that `edoxac` accepts. The complete EBNF
and the full operator table are in [../../edoxagrammar.md](../../edoxagrammar.md).
The manual, [../../dokumentation/edoxalang.md](../../dokumentation/edoxalang.md),
explains the concepts and the libraries with longer examples.

## Contents

1. [Programs and the compiler](#1-programs-and-the-compiler)
2. [Lexical structure](#2-lexical-structure)
3. [Modules](#3-modules)
4. [Kinds and types](#4-kinds-and-types)
5. [Terms](#5-terms)
6. [Clauses, functions and grammars](#6-clauses-functions-and-grammars)
7. [Goals](#7-goals)
8. [Processes](#8-processes)
9. [Operators](#9-operators)
10. [Agent and template blocks](#10-agent-and-template-blocks)
11. [System blocks](#11-system-blocks)
12. [Model blocks](#12-model-blocks)
13. [Execution](#13-execution)
14. [Standard library](#14-standard-library)
15. [Diagnostics](#15-diagnostics)

---

## 1. Programs and the compiler

A program is a main module and the modules it accumulates. The main module
defines `main`, a proposition:

```prolog
module hello.
type main o.
main :- print "Hello, world!\n".
```

```sh
edoxac/build/edoxac hello.edoxa --run
```

```
edoxac [options] main.edoxa [-- program arguments]
  -o <file>      name of the executable (default: the main module's name)
  -I <dir>       search <dir> for accumulated modules
  --check        stop after semantic analysis
  --expand       print what the macros for declarations make (§14.11)
  --no-checks    do not run the checks of the program (check, never: §14.9)
  --check-seconds <n>  stop the checks after <n> seconds (default: 10)
  --warn-cases   warn of constructors that no clause of a predicate has (§13.2)
  --wrap-ints    let int wrap around when it overflows, instead of an error (§13.2)
  --dump         print the inferred procedures (modes and determinism)
  --emit-llvm    write LLVM IR to <out>.ll and stop
  -c             write an object file <out>.o and stop
  -O0 | -O2      optimization level (default -O2)
  -g             for the debugger, the tracer and the profiler (§13.6–13.8); implies -O0
  --run          compile, link and run
```

Every compiled program accepts these options. Its other arguments, and those
after `--`, are given by `program_args`:

| Option | Effect |
|---|---|
| `--seed N` | choose at random among the enabled branches of a choice |
| `--quantum N` | preempt a process after N steps; default 1000000, 0: never (§13.3) |
| `--workers N` | run up to N processes in parallel (§13.3) |
| `--heap-mb N` | limit the heap |
| `--stack-mb N` | the stack of a process (default 64; `main` has at least 1024). Only the part that is used takes memory |
| `--gc-stats` | report the collections at the end, on standard error: how many (and how many minor), the live data, and the time they took |
| `--gc-full` | mark the whole heap at every collection, without the young generation (to compare) |
| `--trace`, `--trace=p,q/2`, `--trace-all` | report calls, exits, redos and failures (§13.7); the program must be compiled with `-g` |
| `--debug`, `--debug=FILE` | stop at those events and read commands, from the terminal or the file (§13.7); compiled with `-g` |
| `--profile` | at the end, report where the time went and how often each predicate was called (§13.8); the program must be compiled with `-g` |
| `--report-blocked` | at the end, report the processes that are still blocked, and whether they wait to send or to receive |

`edoxac` searches for an accumulated module `m` as `m.edoxa` in:

1. the directory of the main file;
2. the directories given with `-I`;
3. the standard library: `edoxac/lib`, or `share/edoxa/lib` of an installed `edoxac`
   (`make install`, see `edoxac/README.md`).

The program ends when `main` has succeeded and no other process can continue;
processes that still wait for a message then are dropped. The exit status is:

- 0 if `main` succeeded;
- 1 if `main` failed or made an error, on a deadlock, or if another process
  failed and nobody could learn of it (§8.2);
- `N` after `halt N`.

## 2. Lexical structure

| Token | Form | Examples |
|---|---|---|
| name | `[a-z][A-Za-z0-9_']*`, or any text in single quotes | `member`, `step'`, `'Hello world'` |
| name with its module | two names with a point between them and no space (§3) | `lists.member` |
| variable | `[A-Z_][A-Za-z0-9_]*`; `_` alone is anonymous | `X`, `Reply`, `_` |
| symbol | a sequence of `+ * / \ ^ < > = ~ : . ? @ # & $ ! -` | `:-`, `-->`, `=<`, `::` |
| integer | digits, optionally grouped with `_` | `42`, `1_000_000` |
| real | digits `.` digits, optional exponent | `0.5`, `1.2e-4` |
| string | `"…"` with `\n \t \r \0 \" \\`, `\xHH` (any byte) and `""` | `"%s wins\n"`, `"\xEF\xBB\xBF"` |
| nominal | `@` immediately followed by a name | `@now`, `@a(F)` |

Comments:

- `--` followed by a space or by a character that is not a symbol starts a
  comment that runs to the end of the line. `-->` is not a comment.
- `/* … */` is a block comment.
- `%` comments are rejected.

A period ends a clause or declaration only when layout, a comment or the end
of the file follows it. Between two names without a space it gives the module of the second
(§3), and in `1.5` it belongs to the number. Elsewhere `.` is part of a symbol.

**Adjacency.**

- `f(a, b)` (no space before `(`) is standard notation and the same term as
  `f a b`.
- `f (a, b)` (with a space) applies `f` to one argument, the parenthesized
  term.

**Reserved words.**

- Everywhere:
  - `module accumulate import kind type func typeabbrev foreign extern`
  - `pi sigma nu not forall once if then else is true fail`
  - `spawn bang tau stop`
  - `some check`
- Only inside the corresponding blocks (context-sensitive):
  - agent and template blocks: `believe unknown action pre post desire when worth derived intend by promotes demotes prefer receives uses on method steps moment obeys`;
  - system blocks, and norm items in agent blocks: `system norm obliges permits forbids does within after upon costing under basic precedence anyone`;
  - model blocks: `model state extends knows sees same holds at in nominal formula and or implies box dia single top bot`.

## 3. Modules

```prolog
module court.
accumulate lists, kelsen.
```

- Every file starts with `module name.`, and the name matches the file name.
- `accumulate m1, m2.` makes the declarations of `m1` and `m2` visible,
  transitively, as in λProlog. `import` is a synonym.
- Every module sees `builtin` without accumulating it.
- A module that contains blocks accumulates the libraries they need
  automatically:
  - agent blocks: `agents`;
  - methods: `bratman`;
  - moments: `hybrid`;
  - norms, and system blocks: `kelsen`;
  - model blocks: `ihl`.

Modules can have kinds of the same name. A name means the kind of the module itself, else the one that is visible.
If two are visible, it is an error, "ambiguous kind task: schedules.task or bratman.task", and the
name is written with its module (below). In messages such kinds always have their module. The kinds of
`builtin`, as `list` or `int`, have their names for themselves; only a private kind can share them. A kind whose name no
other module has can be used without accumulating its module. A predicate, function or constructor
name may be overloaded by type; the type checker selects the one reading
that type-checks (§15).

**The nearest name wins.** If several readings type-check, a declaration of the module
itself is taken before one that it accumulates. So a program can have its own `length`
on lists beside the one of `lists`, and a new predicate in a library does not break it.
What does not fit is no rival: with its own `append` on `list int`, the module still uses
`append` of `lists` for lists of strings. Between two accumulated modules neither is
nearer: "ambiguous call". The preference holds for names that are written in the module, also in its own
macros. For a name from a macro of another module that module is the nearest (§14.11). A name
that a block writes has no preference: if it fits two declarations, it is an error.

**A name with its module.** `lists.member(X, L)` is the `member` that the module `lists`
declares, whatever other modules declare. There is no space around the point.

```prolog
module compare.
accumulate roman, english.             -- both declare  liable person -> o.

type differ  person -> o.
differ(X) :- roman.liable(X), not english.liable(X).
```

It can stand for a predicate, function, constructor or kind (`type p a.shape -> o`), also in
patterns, as an argument (`map(a.f, L, Ns)`) and before `=>`. The module must be visible:
the module itself, one that it accumulates, also through others, or `builtin`. The name must
be declared in that very module, not in one that it accumulates. Declarations and heads of clauses have no
module, and a macro cannot be named with its module.

**Private names.** `private` before `type`, `func`, `kind`, `typeabbrev` or `macro` keeps what is
declared inside its module:

```prolog
module court.

type liable  person -> o.
liable X :- harmed X Y, not excused X Y.

private type excused  person -> person -> o.
private func weight  person -> int.
```

- Outside the module it is as if the name were not there: a module that accumulates `court` can
  declare an `excused` of its own, and nobody can assume clauses for this one with
  `=>`. If nothing else fits, the error is `excused is private in court (court.edoxa:6)`,
  also for `court.excused`.
- It is for all names of that declaration, and for that type only: `show_it` with one argument can be
  public and `show_it` with two private.
- In an `extern` block it hides a C function, so that only the predicate around it is
  public.
- Everything else is public.
- It hides names, not data: a proof (`explain`) and the rules of a program (`theory_of`) still
  show private predicates, `print` and `to_json` show private constructors, and
  `from_json`, `samples` or a term from the network can build a value that the module would
  not have built.
- A public macro may use private names of its module in its body, also private macros (§14.11).
- A private predicate or function that nothing uses gives a warning: "the private predicate excused is
  never used". Used means that something public of the module leads to it, or a check, or that a macro of
  the module names it. A helper that only itself or other unused ones call is reported too. Modules
  of the library are not reported.
- `private` is a word only before a declaration; elsewhere it is a name like others.

`private accumulate lists.` is for what a module needs only inside: a module that accumulates this one
does not get `lists` with it, neither its predicates nor its macros, and can use the names for itself.
Public macros of the module can still use them in their bodies. If a module accumulates `lists` both
ways, it is for all. A kind is hidden by this only if other modules have a kind of the same name.

A **private constructor** of a public kind hides how a value is made:

```prolog
module stacks.
kind stack type -> type.
private type mk  list A -> stack A.

type empty  stack A -> o.
empty (mk []).
type push   A -> stack A -> stack A -> o.
push X (mk Xs) (mk [X | Xs]).
```

Other modules can keep a stack, compare it and pass it on, but only `stacks` can build one or take
it apart. A warning for a forgotten case (§13.2) calls such a value elsewhere "a value that
stacks keeps private".

A **private kind**, `private kind color ::= red | green.`, is private with its constructors. Another
module can have a kind of the same name, also of the same name as a kind of the library:
in its module the private one is meant. In messages it has its module, `court.color`. A public
declaration cannot mention it, since nobody else could use it: "paint is public, but
its type mentions the kind color, which is private". A private `typeabbrev` hides only the
abbreviation; what it stands for may be public.

**The library** keeps its helpers private (since 2026-12-27), so their names are free for a program:
`rev_acc` of `lists` or `split_kv` of `toml` is an error outside: "rev_acc is private in lists". A
program that used such a helper needs a copy of it.

## 4. Kinds and types

### Declarations

| Form | Declares | Example |
|---|---|---|
| `kind k type.` | a type | `kind person type.` |
| `kind k type -> type.` | a type constructor | `kind tree type -> type.` |
| `kind k ::= c1 \| c2 T.` | a type and its constructors | `kind shape ::= circle real \| rect real real.` |
| `kind k A : type -> type ::= …` | a polymorphic data type | `kind tree A : type -> type ::= leaf \| node (tree A) A (tree A).` |
| `type c T1 -> … -> k.` | a constructor of kind `k` | `type node tree A -> A -> tree A -> tree A.` |
| `type p T1 -> … -> o.` | a predicate (or process) | `type append list A -> list A -> list A -> o.` |
| `func f T1 -> … -> T.` | a function, defined by equations | `func square int -> int.` |
| `typeabbrev a T.` | an abbreviation | `typeabbrev name string.` |
| `extern c "header.h" link "lib" { … }` | C or C++ code, called without a wrapper (below) | `extern c "math.h" link "m" { func hypot real -> real -> real. }` |
| `extern rust "file.rs" { … }` | functions of Rust (below) | `extern rust { func distance int -> int = "i64::abs". }` |
| `export rust { … }` | functions of Edoxa for a Rust program (below) | `export rust { func decide int -> int -> int. }` |
| `extern runtime { … }` | functions of Edoxa's own runtime (below) | `extern runtime { func size string -> int = "edoxa_str_length". }` |
| `mode p (modes) det.` | a promise, checked by the compiler (§13.2) | `mode lookup (in, out) semidet.` |

Several names may share one declaration: `type parent, child person -> person -> o.`

Types are curried, and `->` associates to the right. The last type decides
what a name is:

- `o`: a predicate;
- a kind: a constructor;
- any other type, declared with `func`: a function.

Type variables are variables (`A`, `T`). Every predicate, function and
constructor is polymorphic in its type variables.

**Modes and determinism are never declared for Edoxa code.** The compiler infers
them (§13.2). Only the declarations of `extern` blocks state them, because the compiler
cannot see the C or Rust code. The modes are `in` and `out`. The determinism is one
of:

- `det`, `semidet`, `multi`, `nondet`;
- `cc_multi`, `cc_nondet`;
- `erroneous`, `failure`.

### C and C++: extern blocks

An `extern` block names a header and says which types its functions have in Edoxa.
Nothing has to be written in C, and `edoxac` needs no options for it. (Chapter 5 of
the manual, `dokumentation/edoxalang.md`, has a first example, with its header.)

```prolog
extern c "sqlite3.h" link "sqlite3" {
    kind db   = "sqlite3 *".
    kind stmt = "sqlite3_stmt *".
    type open (in, out)         string -> db -> o          = "SQLITE_OK == sqlite3_open".
    type prepare (in, in, out)  db -> string -> stmt -> o  = "SQLITE_OK == sqlite3_prepare_v2($1, $2, -1, $3, nullptr)".
    type row                    stmt -> o                  = "SQLITE_ROW == sqlite3_step".
    func sqlite3_column_int     stmt -> int -> int.
    func text                   stmt -> int -> string      = "sqlite3_column_text".
}
```

After `extern` comes `c` or `cpp`, one or more headers, and optionally
`link "library"` (a name for `-l`, or a path that contains `/`) and
`source "file.c"`, a file to compile with the program. Paths are relative to
the module. The items are:

- `kind k = "T *".` A pointer of C, as a kind of its own: a `db` where a `stmt` is
  expected is a type error. With `free "f"` after it, Edoxa frees the pointer.
- `kind k = "T".` A structure or another C type, passed by value.
- `func f T1 -> … -> T.` A function with a result.
- `type p T1 -> … -> o.` A predicate. The C code must give `bool` or nothing. A
  status is compared (`"SQLITE_OK == f"`), a result that does not matter is ignored
  (`"(void)f"`). `(in, out)` marks results that C returns through a pointer.
  A predicate is `semidet`, unless `det` is written before its type.

The text after `=` is the C or C++ code. Without it, the C name is the name in
Edoxa. The code is applied to the arguments, or, if it contains `$1`, `$2`, …, is an
expression in which they stand for them. So a method is `"$1->add($2)"`, a
constructor `"new demo::Counter"`, a destructor `"delete"`, a field
`"$1->width"`, and a constant `"M_PI"`.

| Edoxa | C and C++ |
|---|---|
| `int` | any integer or enum type; a value that does not fit is an error, never cut |
| `real` | `float`, `double` |
| `string` | `const char *`, `std::string`; `$1.data()` and `$1.size()` in an expression; as a result also `std::optional<std::string>` |
| a kind with a C type | that pointer, or a copy of that structure |
| `A -> B -> o`, `A -> B -> T` | a pointer to a function |
| any other: a list, a kind of Edoxa, a variable `A` | `edoxaTerm *` (below) |

- `NULL`, as a string or a pointer, is failure, and so is an empty `std::optional`.
- Numbers go to C and back as machine numbers, with no term made for them: a call
  takes about a nanosecond more than the C function. (With `-g`, and through a
  variable, as in `map f L`, it takes terms.) A string is not copied when the
  code only passes it to functions of C or asks for its `size()` and `data()`,
  unless it is a piece of another string.
- An exception of C++ is an error of the program, with its message.
- A string passed to C is valid only during the call: C code that keeps it must
  copy it.
- A pointer whose kind has no `free` is only a number to Edoxa: it is not freed, and
  using it after C has freed it is as bad as in C.

The C++ compiler that links the program checks every declaration against the
header, and reports a mistake at its line in the `.edoxa` file; `edoxac --check`
does not run it. It must accept C++20. `-I` also adds folders for headers.

**Pointers that are freed.** The collector calls `f` when no term refers to the
pointer any more, and the program does at its end, unless it ends with an error
(or with `halt`, when it has several workers):

```prolog
extern c "sqlite3.h" link "sqlite3" {
    kind db   = "sqlite3 *" free "sqlite3_close".
    kind stmt = "sqlite3_stmt *" free "sqlite3_finalize".
    type prepare (in, in, out)  db -> string -> stmt -> o  = "SQLITE_OK == sqlite3_prepare_v2($1, $2, -1, $3, nullptr)".
    type close                  db -> o                    = "SQLITE_OK == sqlite3_close".
}
```

- What a call gives stays below its arguments: a `stmt` keeps the `db` that it was
  made from, and is freed before it.
- To free earlier, declare a predicate that calls the same function, as `close`
  does. If the C code frees an argument in another way, its mode is `free`:
  `type drop (free) db -> o = "…"`. Using the pointer afterwards is an error.
- When it is freed otherwise is not fixed: close by hand what others wait for,
  such as a file that is read again.
- A pointer that belongs to C, though its kind has `free`, is given as
  `"edoxa_extern::lent(p)"`. What C passes to a callback is lent too.

**Structures by value.** `kind point = "struct point".` The code makes them and
reads their fields. They must be plain data; for a class, use a pointer. A value
is equal only to itself, since C leaves anything between the fields: compare the
fields.

```prolog
    func point      real -> real -> point   = "point{$1, $2}".
    func px         point -> real           = "$1.x".
    func point_add  point -> point -> point.
```

**A variable number of arguments.** `...` in the code stands for the arguments after
the last one named, as C passes them: an `int` as a `long long` (`%lld`), a `real` as a
`double`, a `string` as a `const char *`. Declare the name once for each list of
types that is needed.

```prolog
    type c_print  string -> int -> real -> o  = "(void)printf($1, ...)".
```

**Callbacks.** An argument may be a predicate or a function of Edoxa:

```prolog
    type each      int -> (int -> o) -> o.                 -- void (*)(int)
    func integral  (real -> real) -> real -> real -> real. -- double (*)(double)
    func visit     (int -> string -> int -> o) -> int  = "visit($1, nullptr)".
                                         -- int (*)(void *, int, const char *)
    type exec      db -> string -> (string -> o) -> o
        = "SQLITE_OK == sqlite3_exec($1, $2, [](void *, int, char **v, char **) -> int { $3(v[0]); return 0; }, nullptr, nullptr)".
```

- Where C expects `bool`, a predicate succeeds or fails; where it expects
  another result, the predicate has it as one argument more, the last.
- A `void *` that C hands on is left out.
- Where the arguments differ, a C++ lambda without captures can call `$3` itself.
- C may call it only until the function that was given it returns, and from the
  same thread. If it fails where C needs a result, that is an error.
- It is not interrupted for other processes. With several workers, it must not
  wait for a channel if the C code holds a lock meanwhile.
- A callback that ends its process (an error, `stop`) leaves the C function in
  the middle.

**Terms.** A value without a C type goes to C as an `edoxaTerm *`, and comes back as
one; an argument in mode `out` is an `edoxaTerm **`. `edoxart.h` declares what can be
done with them:

```c
/* longest.h */
#include <edoxart.h>
static inline edoxaTerm *pair_up(edoxaTerm *a, edoxaTerm *b) { … }
```

```prolog
extern c "longest.h" {
    func pair_up  A -> A -> list A.
}
```

**The runtime.** `extern runtime` names functions that are linked into every
program. It is how `builtin` declares `+`, `print` and `solutions`:

```prolog
extern runtime {
    func +                        int -> int -> int     = "edoxa_int_add".
    type string_to_int (in, out)  string -> int -> o    = "edoxa_str_to_int".
    type print det                A -> o                = "edoxa_io_print".
}
```

The text is the name of a function `int32_t f(edoxaTerm **args)`, which gets every
argument as a term, unifies its results with the last ones and returns 1 for
success. There is no header, so nothing checks these declarations, and no C++
compiler runs. Any determinism can be stated. A program normally has no use
for this form: with `extern c`, the declaration is checked and numbers are
faster.

**The older form.** `foreign "edoxa_int_add" + : int -> int -> int.` declares the same as
an item of `extern runtime`; the modes and the determinism stand before the `:`,
and the default is `det`. It still works, with a warning, and will be removed.

### Rust: extern rust and export rust

Edoxa calls Rust, and Rust calls Edoxa, by name and with `int` and `real`. Other types
cannot pass yet. Nothing has to be written in C.

```prolog
module access.
extern rust "log.rs" {
    type note    det int -> int -> o.                     -- fn note(role: u32, act: u32)
    type root    (in, out) semidet int -> int -> o.       -- fn root(n: u64) -> Option<u64>
    func scaled  real -> real -> real = "$1 * $2 + 1.0".
}
export rust {
    func decide  int -> int -> int.                       -- edoxa::decide(role, act) -> i64
    type small   int -> o.                                -- edoxa::small(n) -> bool
}
```

**`extern rust`.** The block names one or more Rust files, relative to the module. Each
is a module of the crate: a function of `log.rs` is `crate::log::note`, and must be
`pub`. Without a file, a name is one of the crate itself, and a path such as
`"i64::abs"` works everywhere. The text after `=` is a path, or an expression with `$1`,
`$2`, … `link "library"` is as in C.

- A result is returned, not written through a pointer. Several are a tuple.

  | | no result | results |
  |---|---|---|
  | `det`, and `func` | `()` | the value, or a tuple |
  | `semidet` (the default of `type`) | `bool` | `Option` of it |

- An `int` goes to any integer type of Rust, and comes back from any. If a number does
  not fit, the program stops with a message that names the argument; nothing is cut. A
  `real` is an `f64`. In an expression with `$1`, the argument is an `i64` or `f64` as it
  is, and the conversion is up to the code.
- A panic ends the program. What Edoxa has printed and not yet written is lost then.
- Edoxa and Rust each keep their own buffer for the standard output, so lines that both
  print may change their order.

**`export rust`.** Each item *is* the declaration of the predicate or function: there is
no second one. Its clauses follow as usual. Rust calls it as `crate::edoxa::decide(1, 2)`.

- A `func` is `det`: the compiler must prove that it has exactly one answer for each
  argument. If it may have none, write `func f semidet int -> int.`; Rust then gets an
  `Option`. A predicate states its modes as in an `extern` block, and is `semidet`
  unless `det` is written.
- More than one answer is refused. So rules with a general last clause need a choice:

  ```prolog
  type permitted int -> int -> o.
  permitted 1 2.
  permitted _ 0.
  decide Role Act = D :- ( permitted Role Act -> D = 1 ; D = 0 ).
  ```

- In a program with the runtime of Edoxa, Rust may call these functions only while Edoxa is
  calling Rust, and from the same thread.

`edoxac` calls `rustc` (1.85 or later; the environment variable `EDOXA_RUSTC` names
another) and links the result. A declaration that does not agree with the Rust code is
reported at its line in the `.edoxa` file.

**A program in Rust that contains rules of Edoxa.** With `--emit-llvm` or `-c`, `edoxac`
does not call `rustc`: it writes the Rust module to `<out>.edoxa.rs`, for the crate of
your own program. The module needs only `core`, so this also works for a kernel or a
program without an operating system. The main module of Edoxa then needs no `main`.

```rust
#![no_std]
#[path = "access.edoxa.rs"]
mod edoxa;
mod log;

// once: the runtime, then edoxa::start()
if edoxa::decide(role, act) == 1 { … }
```

`edoxa::start()` exists if the module has no `main`. The runtime that comes with
`edoxac` cannot be started from Rust: it needs a `main` in Edoxa. A program of this kind
brings a small one, with the functions that the object asks for (`nm -u`). For rules over
numbers they are few: `edoxac/tests/rust/only_rt.c` has three.

### Built-in types

| Type | Values |
|---|---|
| `o` | propositions: goals and processes |
| `int` | 64-bit integers; a result that does not fit is an error (§13.2) |
| `real` | IEEE-754 doubles; printed with as many digits as it takes to read the same number back, so `0.1 + 0.2` is `0.30000000000000004`. Two decimals: `printf "%.2f" [r X]`. For decimal fractions without error: `rational` (§14.14) |
| `string` | UTF-8 strings |
| `char` | code points |
| `list A` | `nil`, `X :: Xs`, `[a, b \| T]` |
| `pair A B` | `pr(X, Y)` |
| `channel A` | π-calculus channels that carry values of type `A` |
| `poly` | `i(Int)`, `r(Real)`, `s(String)`: arguments for `printf` and `format` |

A `channel A` carries only values of type `A`. A channel can carry channels
(`channel (channel int)`); passing a channel is how the topology of a
process network changes (name passing).

The libraries add the types that blocks use:

- `agent P`, `formula P`, `belief P` and `event` (module `agents`);
- `lorder P` (module `kelsen`);
- `ihl_model`, `kstate`, `ihf` (module `ihl`);
- `mind P` (module `bratman`);
- `moment P` and `history P` (module `hybrid`).

## 5. Terms

| Form | Meaning |
|---|---|
| `f a b`, `f(a, b)` | application by juxtaposition; both notations are the same term |
| `X\ t` | the abstraction λX. t; its scope extends as far right as possible |
| `t1 op t2`, `op t` | operator application (§9) |
| `[a, b, c]`, `[H \| T]`, `X :: Xs` | lists |
| `(if G then T else E)` | conditional term: the value of `T` if the goal `G` succeeds, else of `E` |
| `{G}` | a goal used as a term |
| `@a` | the nominal `a`: `nom("a")` in a term, the declared nominal in a model block |
| `@a(F)` | the satisfaction operator: `F` holds at `a`; written `sat("a", F)`, and `iat("a", F)` in a model block |

Functions declared with `func`, and arithmetic, are evaluated eagerly where
they occur in a term: `X is square(3) + 1`, `p(f(X))`.

An abstraction whose body has type `o` is an anonymous predicate:

```prolog
filter (X\ X > 2) [1, 2, 3, 4] L      -- L = [3, 4]
map (X\ Y\ Y is X * X) [1, 2, 3] L    -- L = [1, 4, 9]
```

A variable in head position is a higher-order call: `P X Y` calls the
predicate bound to `P`. The compiler lifts abstractions to predicates, and
their closures capture the abstraction's free variables (§13.3).

An abstraction whose body is a term is a function, and unification looks
inside it. Two functions are equal when they agree on a new constant, so
bound names do not matter. An unbound function can be found by matching:

```prolog
(abs x\ (app (F x) k)) = (abs y\ (app (app y y) k))   -- F = x\ app x x
simp (all x\ (imp (P x) Q)) (imp (some P) Q).         -- x is not free in Q
typeof (abs R) (arr A B) :- pi x\ (typeof x A => typeof (R x) B).
```

This is Miller's *higher-order pattern* unification:

- In an equation, an unbound function may be applied only to distinct
  constants that `pi` (or the abstraction being matched) introduced after
  it. The solution is then unique. Any other equation with an unbound
  function in head position is *delayed*: it succeeds for now, and is tried
  again when one of its variables is bound (see below).
- A variable cannot be bound to a term that contains a constant of a `pi`
  inside the variable's scope: `sigma Y\ pi x\ (x = Y)` fails, and
  `pi x\ sigma Y\ (x = Y)` succeeds.
- Abstractions that are predicates cannot be inspected. Comparing two
  different ones is an error.
- A free variable of a function abstraction belongs to the clause. One that
  occurs only inside predicate abstractions is local to each of them.
- A function that only builds a term prints as `x1\ app x1 k`; one that
  computes prints as `<<closure>>`.

**Delayed equations.** An equation such as `F a = g a` has several solutions, so
it waits until something else decides it:

```prolog
F a = g a, F = (x\ g x)      -- succeeds
F a = g a, F = (x\ b)        -- fails, at the second equation
pi x\ (F X = f x a, X = x)   -- X is now a constant of pi: F = x1\ f x1 a
```

Backtracking forgets a delayed equation. It is an error, not a wrong answer, if
an equation is still open where its result matters:

| Where | Why |
|---|---|
| at the end of `main`, or of a process | the equation may have no solution |
| at the end of the condition of `if` or `->` with an alternative, or of `not` | the condition would count as true |
| in a solution of `findall` or `solutions` | the solution would lose the equation |
| where a clause is chosen by an argument that depends on the equation | the other clauses would not be tried |

`once G` keeps open equations: they are decided later. An equation between two
applications of unbound functions, `F a = G b`, always has a solution, so the
first two rows do not apply to it.

The formula after a nominal is always in parentheses: `@five(here(holding))`.
`@a F` is an error ("write @a(F)"). `@(X, Y)` is the ordinary name `@` in
standard notation.

## 6. Clauses, functions and grammars

```prolog
append nil L L.
append (X :: L1) L2 (X :: L3) :- append L1 L2 L3.

func square int -> int.
square(X) = X * X.

func sign int -> int.
sign(X) = 1  :- X > 0.
sign(X) = 0  :- X = 0.
sign(X) = -1 :- X < 0.

type greeting, name list string -> list string -> o.
greeting --> ["hello"], name.
name --> ["world"].
name --> ["k"].
```

- **Clauses** are `Head.` or `Head :- Goal.` They are hereditary Harrop
  formulas: a body may contain `pi`, `sigma` and `=>`.
- **Equations** `f(Args) = R :- G.` define a `func`. They stand for the
  clause `f(Args, Result) :- G, Result = R.` The first equation that applies
  gives the value. If none applies, the call fails.
- **Grammar rules** `H --> B.` thread two list arguments through the body,
  as DCGs in Prolog do:
  - `[t1, t2]` is a terminal;
  - `{G}` is a goal that consumes nothing;
  - `,`, `;`, `not` and `if-then-else` keep their usual meaning;
  - `phrase(nt, List)` (module `lists`) runs a grammar.

## 7. Goals

| Goal | Meaning |
|---|---|
| `true`, `fail` | success; failure |
| `G1, G2` (also `G1 & G2`) | conjunction, left to right |
| `G1 ; G2` | disjunction (backtracking) |
| `(C -> T ; E)`, `if C then T else E` | if-then-else: commits to the first solution of `C` |
| `not G` | negation as failure |
| `once G` | the first solution of `G` |
| `forall C A` | for every solution of `C`, `A` succeeds |
| `pi x\ G` | universal goal: proves `G` for a fresh constant `x` |
| `sigma X\ G` | existential goal: `X` is a fresh logic variable |
| `D => G` | hypothetical goal: proves `G` with the clauses `D` added |
| `T1 = T2`, `T1 \= T2`, `T1 == T2` | unification, its failure, syntactic identity |
| `X is E` | evaluates the arithmetic expression `E` |
| `<`, `>`, `=<`, `>=` | arithmetic comparison |
| `p a b`, `P a b` | a call; a higher-order call |

In `D => G`, `D` is a clause or a comma-separated list of clauses, and each
may be quantified by `pi`. The clauses are visible only while `G` is
proved:

```prolog
pi x\ (parent bob x => ancestor ada x)
```

The assumed clauses are tried before those of the program, the newest first. They
are indexed, so a goal finds its clauses fast even among thousands, if the argument
that tells them apart is bound in the goal and in the clauses.

The goals `=` and `not` are not values. To pass them to a higher-order
predicate, wrap them in a predicate:

```prolog
eq X X.
fails G :- not G.
```

## 8. Processes

A process is a goal. A π-calculus process is a goal of type `o`, so the
following hold:

- a process definition is a clause;
- process sequencing is conjunction;
- the inactive process 0 is `true`.

| π-calculus | Edoxa | Meaning |
|---|---|---|
| x̄⟨v⟩.P | `X ! V, P` | send `V` on `X` (synchronous), then continue with `P` |
| x(y).P | `X ? Y, P` | receive on `X`, unify with `Y`, then continue with `P` |
| τ.P | `tau, P` | a silent step |
| P \| Q | `P \| Q` | parallel composition; it succeeds when both branches have succeeded |
| P + Q | `(X ? A, P) + (Y ! B, Q)` | guarded choice: commits to the first branch whose guard can fire |
| (νx)P | `nu x\ P` | a fresh private channel `x` |
| !x(y).P | `bang (X ? Y, P)` | a replicated receiver |
| — | `spawn P` | runs `P` as an independent process |
| — | `stop` | ends the current process |

Every branch of a choice starts with a guard:

- `X ? Y`;
- `X ! V`;
- `tau`;
- `after N`, which can fire once N milliseconds have passed.

`after N` is also a goal of its own: it waits N milliseconds, while the other
processes go on. In a choice it is a timeout:

```prolog
(c ? X, print X, nl) + (after 50, print "no message\n")
```

`new_channel(C)` creates a channel outside a `nu`.

A message must be ground. The goal of `spawn` may contain no unbound variable
that also occurs outside it: the new process gets a copy of the goal, and cannot
bind variables of the process that starts it. Sending the result on a channel is
the way to get it back.

```prolog
type server channel (pair int (channel int)) -> o.
server C :- C ? pr(N, Reply), M is N * N, Reply ! M, server C.

type main o.
main :- nu c\ (spawn (server c),
               nu r\ (c ! pr(7, r), r ? X, printf "%d\n" [i(X)])).
```

**Communication and backtracking.** Logic goals backtrack. Communication
does not:

- a `!` or `?` that has taken place, a `spawn` and a `nu` are committed;
- a later failure does not undo them.

A process can still backtrack between its communications.

### 8.1 Buffered and closed channels

The module `processes` adds two operations on channels:

| Goal | Meaning |
|---|---|
| `buffered N C` | `C` is a new channel that holds up to `N` messages nobody has received yet; a sender waits only when it is full |
| `close C` | no more messages will be sent on `C` |

Messages that are already in the buffer can still be received after `close`.
Once the channel is closed and empty, `C ? X` fails, so a loop can end. Sending
on a closed channel is an error. A `+` in which every branch receives on such
a channel fails as well.

### 8.2 Watching, cancelling and failing processes

| Goal (module `processes`) | Meaning |
|---|---|
| `start P Pid` | as `spawn P`, with a handle `Pid : process` |
| `await Pid O` | wait until the process has ended; `O` is its outcome |
| `watch Pid C` | the outcome will be sent on the channel `C`, for use in a choice |
| `cancel Pid` | end the process, and the processes that it has started |
| `within Ms G` | `G`, unless it takes more than `Ms` milliseconds: then everything it has started is cancelled, and the goal fails |
| `supervise N G O` | run `G`; when it fails, run it again, up to `N` more times; `O` is the last outcome |
| `each C P` | `P X` for every `X` received on `C`, until `C` is closed |

An outcome is `finished`, `failed Why` or `cancelled`. A process may be
watched several times, also when it has already ended.

**Failure.** A process that fails, or makes an error, ends alone; the others go
on. What happens next depends on who can learn of it:

| The process | Its failure |
|---|---|
| started by `start`, and awaited or watched | is given to whoever watches it, and is not reported |
| started by `start`, not watched | is reported when `Pid` is no longer in use, at the latest when the program ends |
| started by `spawn` | is reported at once |
| a branch of `P \| Q` | makes `P \| Q` fail at once; the other branches are cancelled. An error in a branch is an error of the process that runs `P \| Q` |

A report is a line on the standard error output, and it makes the exit status
of the program 1:

```
Edoxa runtime error in process 2: the process failed
```

**Limits.**

- `within` and `supervise` run `G` as a process of its own, so, as with `spawn`,
  `G` cannot bind variables of the clause around it.
- Cancelling takes effect when the process next communicates, waits or makes a
  step, also while it only computes. With one worker the other process must first
  get its turn, which takes a few milliseconds (§13.3).

## 9. Operators

Lower priority numbers bind more tightly (ISO Prolog convention). The
general operators are:

| Priority | Type | Operators |
|---|---|---|
| 1200 | xfx | `:-` `-->` |
| 1195 | xfx | `::=` |
| 1175 | xfx | `:` |
| 1170 | xfy | `else` |
| 1160 | fx | `if` |
| 1150 | xfy / xfx | `\|` / `then` |
| 1100 | xfy | `;` |
| 1050 | xfy | `->` |
| 1000 | xfy | `,` `&` |
| 960 | xfy | `=>` |
| 900 | fy | `not` |
| 700 | xfx | `=` `\=` `==` `<` `=<` `>=` `is` `!` `?` |
| 700 | xfy | `>` |
| 600 | xfy | `::` |
| 500 | yfx | `+` `-` |
| 400 | yfx | `*` `/` `div` `mod` |
| 200 | fy | `~` `-` (prefix) |
| 150 | yfx | `^` |

`\` (abstraction) extends as far right as possible. `+` between goals is
choice, and between numbers it is addition. `^` joins strings, and between numbers it is the power.
It binds tighter than all others: `1 + 2 * X ^ 3` is `1 + (2 * (X ^ 3))`,
`~ X ^ 2` is `~ (X ^ 2)`, so `x^2*y^3` is
`(x^2) * (y^3)`. Polynomials written for Singular read the same here. A chain goes to the left, as in Singular:
`2 ^ 3 ^ 2` is `(2 ^ 3) ^ 2`, that is 64. The `*` must be written: `2X^2` is an error here, and in Singular it is `(2X)^2`. (Until 2026-12-30 `^` bound as `+` does.)
Application binds tighter still: `ratio 1 10 ^ 7` is `(ratio 1 10) ^ 7`, and `sin X ^ 2` is `(sin X) ^ 2`.

Blocks add their own operators: `receives`, `uses`, `pre`, `post`, `when`,
`promotes`, `demotes`, `by`, `steps`, `obliges`, `does`, `upon`, `under`, `sees`,
`and`, `or`, `implies`, `box`, `dia` and others. These operators exist only
inside the blocks, so they do not reserve names in the rest of the program.
Their priorities are in [edoxagrammar.md §6](../../edoxagrammar.md).

## 10. Agent and template blocks

An agent is written as a block that holds its mental state and the handlers
of its messages:

```prolog
agent Name : PropType [receives MsgType] [uses T1, T2] {
    item.  item.  ...
}
template Name : PropType [receives MsgType] [uses ...] { item. ... }
```

- `PropType` is the agent's ontology: the type of the propositions it has
  beliefs about.
- `MsgType` is the type of the messages its inbox receives.
- A template has the same items as an agent, but it is not an agent itself.
- `uses T1, T2` copies the items of the templates into the agent:
  - a template must come before its use;
  - an item of the agent replaces a template item with the same name;
  - the agent takes the template's message type, unless it declares its own.

### Items

| Item | Meaning |
|---|---|
| `believe p, not q, r = 0.8` | beliefs with a certainty in [-1, 1]: `p` is 1.0, `not q` is -1.0 |
| `unknown p, q` | certainty 0.0 |
| `action a pre c1, not c2 post e1, not e2, e3 = 0.5` | an action: preconditions and effects (certainties after the action) |
| `desire d [when F] [worth n]` | an active desire, satisfied when the formula `F` holds; reaching it is worth `n` > 0 to the agent (0 if not said), which `best_plans` weighs against the cost of the norms a plan breaks (§14) |
| `derived d when F [worth n]` | a desire held only after `adopt(d, K, K1)` |
| `d promotes v [by w]`, `d demotes v [by w]` | satisfying `d` promotes or demotes the value `v` (default weight 1.0) |
| `prefer v1 > v2 > v3` | the agent as an audience: a strict order on values; several `prefer` items add chains |
| `intend d [by [a1, a2]]` | an initial intention, optionally with a plan |
| `method task m [pre C] steps s1, s2` | a way to do an abstract task (module `bratman`) |
| `moment t : b1, not b2` or `@t : b1, not b2` | a named moment; its beliefs are the previous moment's, changed by `b1, not b2` (module `hybrid`) |
| `obeys s1, s2` | the system blocks the agent is subject to |
| `norm …`, `basic …`, `precedence …` | norms of the agent's own (§11) |
| `on(Msg, K, K1) :- Goal` | a handler: on a message matching `Msg`, the knowledge `K` becomes `K1` |

Conditions (`pre`, and literals in formulas):

- `p` holds when its certainty is above 0;
- `not p` holds when its certainty is below 0;
- `p >= 0.7` and `p =< -0.5` set thresholds.

Formulas (`when`) combine conditions with:

- `,` (and), `;` (or), `not`;
- `some x\ F`;
- `check G`, which calls an arbitrary Edoxa goal.

### What a block generates

`agent a : T receives M { … }` generates:

```prolog
type a         agent T -> o.                 -- a K: the initial knowledge
type a_handle  M -> agent T -> agent T -> o. -- the on handlers
type a_start   channel M -> o.               -- the agent as a process
a_start Inbox :- a K, serve_agent a_handle K Inbox.
```

Some items generate more predicates:

| Items | Generated predicates |
|---|---|
| methods | `a_methods Ms` and `a_mind M` (module `bratman`) |
| moments | `a_timeline Ms` (module `hybrid`) |
| norms, or `obeys` | `a_order O` (module `kelsen`): the agent's own norms merged with those of the systems it obeys |
| norms, or `obeys` | `a_model F M`: the agent's legal order as a model of intuitionistic hybrid logic (frame `F`: `cumulative`, `separate` or `resolved`) |

The knowledge `K` is the term `agent(Name, W, A, D, V, Prefs, I)`:

- `W`: the beliefs;
- `A`: the actions;
- `D`: the desires, `desire(Name, Goal, Status, Worth)`;
- `V`: the value links;
- `Prefs`: the preference chains;
- `I`: the intentions.

The process `a_start Inbox` serves the inbox. It receives a message, runs
the first handler that matches it, and continues with the new knowledge. If
no handler succeeds, it continues with the old knowledge.

```prolog
template judge : fact receives command {
    believe not productive.
    action findOwnership post ownership.
    desire clearLaw when (ownership, plaintiff) ; (not ownership, defendant).
    clearLaw promotes lessLitigation.
    on(decide(L, Reply), K, K2) :- evaluate_level(K, L, _, _, _, D),
                                   perform(D, K, K2), Reply ! D.
}
agent tompkins : fact uses judge {
    believe f1, f2, f3.
    prefer lessLitigation > economicBenefit.
    obeys new_york, english.
}
```

## 11. System blocks

A system block is a Kelsenian legal order: a set of norms with a validity
hierarchy and a precedence.

```prolog
system new_york : fact {
    basic constitution.
    norm reception permits anyone does findDefendant under constitution.
    norm occupancy forbids ownership when f2 under reception.
    norm remedy obliges anyone does findPlaintiff when ownership under reception.
}
system livingston_law : fact {
    norm pursuit_rule obliges ownership when f1, encouraged under reception.
    precedence pursuit_rule > occupancy.
}
```

| Item | Meaning |
|---|---|
| `basic n` | a basic norm (*Grundnorm*): presupposed, not derived |
| `norm n M T [when C] [upon d1, …] [costing c] [under n1, …]` | the norm `n`, with modality `M` ∈ {`obliges`, `permits`, `forbids`}, applies to the target `T` when the formula `C` holds; with `upon`, only once one of the norms `d1`, … has been broken (a sanction; target `upon(["d1", …], T)`); breaking it costs `c` ≥ 0 (0 if not said; a permission cannot be broken); it derives its validity from `n1`, … |
| `precedence n1 > n2 > …` | `n1` ranks above `n2`; precedence is closed reflexively and transitively |

The target of a norm is either:

- a formula (*ought to be*), addressed to everyone; or
- `who does a` (*ought to do*), where `who` is a name, a list `[a, b]` or
  `anyone`; or
- `who does a within n after c` (*ought to do*, with a deadline): each time `who`
  does `c`, `a` is obliged (or forbidden) in its next `n` actions. Without
  `after`, the time starts with the period; without `within`, it lasts to its
  end. Only `obliges` and `forbids` take a deadline, and `a` and `c` are names of
  actions (target `timed("c", "a", n)`, with `""` and 0 for what is left out).

A norm is the term `norm(Id, System, Addressees, Modality, Target, Condition, Cost)`.

`under` may name a norm of another system. This creates a normative
connection between systems: `keeble` in `english` is valid `under
reception` in `new_york`.

A system block `s : T` generates:

- `s O`: the order, of type `lorder T`;
- `s_model Ks F M`: the order as an IHL model for the agents `Ks`.

The module `kelsen` decides validity, precedence and the deontic operators
(§14). An agent's norm items form its own system, named after the agent,
which is merged with the systems the agent `obeys`.

## 12. Model blocks

A model block declares a finite model of intuitionistic hybrid logic (Braüner
& de Paiva) and formulas to check in it:

```prolog
model court {
    state s0 knows w1, w2.
    state s1 extends s0 knows w3.
    w1 sees w2 in s0.
    same w2, w3 in s1.
    holds possession at w2 in s0.
    nominal actual = w1.
    formula f1 : @actual(dia possession).
    formula f2 : box (possession implies not bot).
}
```

| Item | Meaning |
|---|---|
| `state s [extends s1, …] [knows w1, …]` | a state of knowledge above `s1` (s1 ≤ s), with the worlds `w1`, … in addition to those of `s1` |
| `w1 sees w2 in s` | accessibility $\prec_s$ |
| `same w1, w2 in s` | identification $\sim_s$ |
| `holds p at w1, w2 in s` | valuation $\nu_s$ |
| `nominal a = w` | the nominal `a` names `w`; `w` must be a world of every state |
| `formula name : F` | a named formula |

Each item declared at a state also holds at every state that extends it,
so the model is monotone by construction.

The formulas are built from:

- propositions, `top`, `bot`;
- `and`, `or`, `implies`, `not`;
- `box`, `dia`;
- `@a`, `@a(F)`;
- `single p`, the operator Q: p is true at exactly one world.

`model m` generates:

- `m M`, the model, of type `ihl_model`;
- `m_formula Name F`, the declared formulas.

Check them with `isat`, `ihl_valid` and `ihl_problems` of the module `ihl`.

## 13. Execution

### 13.1 Proof search

Goals run left to right. Clauses are tried in order, and failure
backtracks to the most recent choice point, as in λProlog:

- `pi x\ G` introduces a fresh constant;
- `D => G` adds `D` to the program while `G` runs;
- if-then-else, `not` and `once` cut away the remaining choices of their
  condition.

Arithmetic needs ground arguments. An unbound argument is an
*instantiation error* at run time.

### 13.2 Modes and determinism

The compiler infers, for each predicate:

- **Procedures.** A predicate is compiled once per call pattern: the set of
  its arguments that are ground at the call. Procedures are created on
  demand, starting from `main`. For a closure, what it captures is ground if it
  was so where the closure was made; the arguments that it is called with are not
  assumed to be. Predicates that `=>` can extend use the generic procedure, in
  which no argument is assumed ground.
- **Groundness.** Which arguments are ground on success. This is a greatest
  fixpoint, so a recursive predicate such as `append` is found to bind its result.
  The results of `findall` count as ground only if the goal binds its solutions
  completely. The results of `map` and `foldl` with a lambda do not count as ground;
  where long lists go through what follows, a recursion of one's own needs less stack.
  `error` and `halt` never return, so after `( C -> X = 1 ; error "..." )` X is ground.
- **At most one solution.** A procedure has at most one solution when two
  conditions hold:
  - its clauses are mutually exclusive: on a ground input, where they have
    different constants or constructors, also below the top (`norm(_, to_do(A))`
    and `norm(_, to_act(F))`, or `[1 | _]` and `[2 | _]`), or by the result of a
    call (below);
  - each clause body has at most one solution.

  Two clauses are also mutually exclusive when each calls the same procedure,
  which has at most one solution, on the same ground inputs, into a new
  variable, and then tests that variable against different constructors:

  ```prolog
  val(M, S, P, D) :- kst(M, S, K), K = kstate(_, _, _, _, V), memb(pr(P, D), V).
  val(M, S, P, D) :- kst(M, S, K), K = mkstate(_, _, _, _, _, V), memb(pr(P, D), V).
  ```

  The result must be tested after the call. Written as
  `kst(M, S, kstate(_, _, _, _, V))`, the pattern goes into the call, and a
  callee that commits to its first solution (with `once`) may find a different
  result for each pattern; such clauses are not taken as exclusive.
  `examples/determinism.edoxa` shows both rules, and what goes wrong with the
  pattern inside the call.

  **Calls through closures.** `map`, `filter`, `foldl` and other predicates
  that call a closure are compiled once for each mode, and stay `nondet`: their
  callers may pass closures with several solutions. But a call that passes a
  closure with at most one solution, in the pattern in which it is called,
  has at most one solution too:

  ```prolog
  twice(L, M) :- map(double, L, M).                    -- semidet
  flip(both(Fs)) = both(Gs) :- map(F\ G\ G = flip(F), Fs, Gs).
  picks(L, M) :- map(pick, L, M).                      -- nondet: pick is
  ```

  Such a call commits to its first solution, as `once` would, and leaves no
  choice point; this loses nothing. A predicate that passes a closure
  parameter of its own on (`apply_all(P, L, M) :- map(P, L, M).`) has the same
  property, for its callers. The closure must be written at the call (a
  predicate's name or a lambda), not held in a variable.

**Mode declarations.** Modes and determinism are inferred, and nothing needs
to be declared. A predicate may still state, for a mode, how many solutions it
has; the compiler checks the promise against what it infers:

```prolog
type lookup  string -> int -> o.
mode lookup (in, out) semidet.        -- given the first argument: at most one
mode lookup (out, out) nondet.        -- given nothing: a search
```

- A mode gives `in` or `out` for each argument (for a function, the result is
  the last argument). `in` means ground at the call.
- The determinism is `semidet` (at most one solution) or `nondet` (any
  number). `det` (exactly one) and `multi` (at least one) also say that a call
  succeeds, if its arguments that are not input are different new variables.
  (`mode round (out, in) det. round S K :- S = circle K.` is right, although
  `round (square _) 1` fails.) The compiler accepts them only where it can
  prove it: a clause for every case, whose body cannot fail, and no recursion,
  which might not end.
- `semidet` must be inferred `semidet`. `nondet` allows either, since a
  procedure with at most one solution keeps that promise too.
- Each declared mode is compiled and checked, even if no call uses it: a
  declaration is part of the module's interface.
- A predicate without a declaration is inferred as before; declarations
  change no compiled code.
- `mode` begins a declaration only when a name and `(` follow, so `mode(X)`
  can still be a clause.

A broken promise is an error at the declaration, with the reason that
`--dump` gives:

```
lk.edoxa:6: error: lookup/2 is declared semidet, but in mode (in, out) it is nondet:
  because the clauses at lines 7 and 9 can both match: no input argument has different constants or constructors in them
  hint: the clauses are told apart when argument 2 is input
```

  This is a greatest fixpoint. Such procedures are compiled as direct calls
  that leave no choice point. The analysis is conservative, so it never
  loses a solution.

**Cannot fail.** `edoxac --dump` also says so of a procedure for which it is proven. It is a little less than what `det` promises: a call has a
solution *or does not end*. So loops are included, which `det` does not accept:

```
count.count/2(in, in) is semidet, cannot fail
  count(K, N) :- (>(K, N) -> true ; (+(K, 1, V__1), count(V__1, N)))
```

It holds for calls whose arguments that are not input are different new variables. Calls of predicate values, `not` and `pi` count as goals that may
fail. `det` and `multi` need it, and so do changes of buffers (§14.18).

`edoxac --dump` prints the inferred procedures. With `--check` it
writes no executable. Under each `nondet` procedure it says why it may have
several solutions, giving one cause:

- two clauses can both match: no input argument has different constants or
  constructors in them (it names their lines);
- a goal of a clause body may have several solutions: a call of a `nondet`
  procedure (it names the procedure and its mode, where the cause can be
  looked up in turn), a call of a predicate value, or a disjunction `;`;
- `=>` may add clauses to the predicate.

A recursive call is named only when nothing else is the cause. For example:

```
why.pick/2(in, out) is nondet
  because the call member(X, L) at line 16 may have several solutions (lists.member/2(out, in) is nondet)
  called in this mode by pick([1, 2], D) at line 35, in why.main/0 (and 1 more call)
```

The last line names the call that brought this mode in, from another
predicate. When clauses overlap, a hint says which input arguments would
tell them apart: the fewest, up to three, with every choice of that size.
It looks at the clause heads only, so in that mode the bodies may still have
several solutions:

```
why.code/2(out, in) is nondet
  because the clauses at lines 11 and 13 can both match: no input argument has different constants or constructors in them
  hint: the clauses are told apart when argument 1 is input
  called in this mode by code(C, 1) at line 34, in why.main/0
```

If the hint says that no mode tells apart the heads of two clauses, they
agree on every argument. Then either the predicate is a search, or one clause
is redundant, or a test in a body keeps them apart, such as
`not(X = position(_, _, _, _, _))`. The analysis does not look at such tests,
so the predicate stays `nondet`.

**Forgotten cases.** A goal without a clause for its arguments fails, silently. The
compiler tells of it where it is likely to be a mistake:

| Written as | A missing case is |
|---|---|
| a function | a warning, always: a function should have a value |
| a predicate declared `det` or `multi` | an error, which names the case |
| another predicate | nothing, or a warning with `--warn-cases` |

```prolog
kind shape ::= dot | circle int | square int.
func area  shape -> int.
area dot = 0.
area (circle R) = 3 * R * R.
```

```
shapes.edoxa:4: warning: the function area has no equation for area (square _)
```

- The patterns are looked at below the top and in all the arguments together, so
  `inner (both dot _) (_ :: _)` can be what is missing. For numbers and strings
  it is `(another number)` or `(another string)`.
- A clause with a test in its body counts as a case that is there.
- If the omission is meant, say so with a mode, and the warning goes away:
  `mode head (in, out) semidet.`
- `--warn-cases` reports a predicate only if an argument that is input has a
  constructor in every clause, at least two different ones, and one of them with
  arguments. Most such omissions are meant, since failing is an answer too; so it
  is not the default.
- Modules of the standard library are not reported.

**Lists and other terms.** A clause head such as `p (X :: L)` takes a bound
argument apart without building a term. A predicate on lists or trees is fastest,
and needs no stack for its last call, when:

- it has at most one solution (see above), which needs an argument that is bound
  at the call and has another constructor in each clause, or an if-then-else;
- the recursive call is the last goal, as in
  `app (X :: L) M (X :: N) :- app L M N`.

**No occurs check.** As in most Prolog systems, `X = (1 :: X)` is not rejected. It
makes a cyclic term, and printing or comparing that does not end.

**Numbers.** Values of type `int` and `real` are kept as machine numbers where
the compiler knows that they are bound, which makes arithmetic and counting
loops many times faster. This changes no result: an unbound variable in an
expression is an instantiation error, and a result of `int` that does not fit 64 bits
is the error "integer overflow" (integers of any size: §14.13). Where wrapping around is meant, as for a hash, use
`wrap_add`, `wrap_sub` and `wrap_mul`; `edoxac --wrap-ints` lets all arithmetic of a
program wrap around. `2 ^ ~ 1` is 1/2 where a `rational` is expected and 0.5 where a `creal` is; an `int` cannot be that, so there a negative
exponent is an error. A literal that does not fit is an error of the compiler where an `int` is meant (for longer ones see §13.11), and
`string_to_int` fails for such a text.

The 64 bits of an `int` can be used one by one, each operation as one or two machine instructions:

| Name | Meaning |
|---|---|
| `bit_and X Y`, `bit_or X Y`, `bit_xor X Y`, `bit_not X` | on each bit; `~ 1` has all 64 bits |
| `shift_left X K`, `shift_right X K` | moved by K places, with zeros coming in; K from 0 to 63, else an error |
| `word_mul_high X Y` | the upper 64 bits of the product of 128 bits, X and Y read as numbers from 0 to 2^64 - 1; the lower ones are `wrap_mul X Y` |
| `word_less X Y` | X < Y, both read in this way: `word_less 1 (~ 1)` is true |

`shift_left` never reports an overflow: `shift_left 1 63` is the least `int`. A predicate on numbers gains most from the compiler when:

- its numbers are arguments of their own, not inside a list or another term;
- it has at most one solution (see above);
- its conditions do not call predicates that may have several solutions.

### 13.3 Processes and scheduling

- **Processes.** Each process is a coroutine with its own stack and trail,
  not a thread of the operating system, so a program can have many thousands.
  This applies to `main`, to each `spawn`, and to each branch of `P | Q`.
- **Scheduling.** By default exactly one process runs at a time. Control
  passes when the running process blocks or ends, or when it has made 1,000,000
  steps (allocations and calls; a few milliseconds) and another one is ready. So a
  process that never communicates cannot starve the others. Waiting processes are
  resumed in FIFO order.
  - `--quantum N` sets the number of steps, and the enabled branches of a choice
    then take turns. With `--quantum 0` a process runs until it blocks or ends.
  - With `--workers N`, up to N processes run in parallel on separate cores.
    Spawned processes do, and so do the branches of `P | Q` when all the
    variables they share are ground. Branches that share an unbound variable
    never run at the same time.
- **Determinism.** Execution is deterministic with one worker, whatever the
  quantum, unless it depends on the clock or the network. With a seed, the runtime picks at random among the enabled
  branches of a choice. With several workers the order of communications can
  vary from run to run.
- **Rendezvous.** Communication is synchronous. A sender and a receiver
  meet, the message is unified with the receiver's pattern, and both
  continue. A channel with a buffer (§8.1) lets the sender go on at once
  while there is room.
- **Waiting.** A process that waits for a time (`after`) or for the network
  (§14.4) does not hold up the others.
- **Deadlock.** If `main` has not ended and every process is blocked, the
  program stops with
  `Edoxa runtime error: deadlock: every process is blocked`. A process that
  waits for a time or for the network is not blocked.

### 13.4 Memory

Terms that can no longer be reached are reclaimed by a garbage collector. A
procedure with at most one solution (§13.2) makes its last call without using
stack, so a server such as `server C :- C ? X, ..., server C` can run
indefinitely in constant memory.

A loop that leaves choice points keeps its data, because it may backtrack to
them. Calls to unknown predicates count as such: write `once (map P L M)` in a
long-running loop when only the first solution is needed.

A collection stops every process. With `--workers N`, the workers share its
work. With 8 workers or more, collections are rarer, so a program uses more
memory: in one test with 16 workers, 248 MB instead of 76 MB. `--heap-mb`
limits this.

### 13.5 Agents

An agent runs as a process that receives messages on its inbox (§10). The
library `agents` provides the BDI cycle:

```prolog
execute(K, K1, E)      -- one step of the current intention:
                       -- E = acted(A) | succeeded(D) | failed(D) | idle
deliberate(K, K1)      -- with no intention: commit to the best option
pursue(K, K1, Events)  -- deliberate and execute until idle (at most 50 steps)
```

### 13.6 The debugger

`edoxac -g` adds source lines, predicates and variables to the executable (on
macOS, to `<out>.dSYM` next to it). There are two debuggers. `--debug` (§13.7),
built into the runtime, stops at the calls, exits, redos and failures of
predicates and needs nothing else. LLDB, with the commands of
`edoxac/debug/edoxa_lldb.py`, works at the level of machine code too, and is the
one for a crash in the runtime:

```sh
edoxac/build/edoxac -g prog.edoxa -o prog
edoxac/debug/edoxa-lldb prog            # program arguments may follow
```

After `make install`, the two commands are `edoxac` and `edoxa-lldb`.

In VS Code, with the extension in `vscode-edoxa/`, *Edoxa: Debug File* compiles the
file with `-g` and runs it under LLDB through `lldb-dap`: breakpoints are set in
the gutter of `.edoxa` files, the call stack shows Edoxa lines and the variables
Edoxa values, and the commands below work in the Debug Console.

| Command | Effect |
|---|---|
| `b path/3`, `b prog.edoxa:12` | a breakpoint on every clause of a predicate; on a line |
| `run`, `continue`, `kill`, `quit` | as in LLDB |
| `edoxa step` | go on to the next goal, of whatever clause or process. With `-a`, goals of the library count too |
| `edoxa next` | go on to the next goal of this clause, or of the clause that called it |
| `edoxa finish` | go on until this clause is done |
| `edoxa where` | the clauses being proved, from the innermost outwards |
| `edoxa vars` | the variables of the clause, with their types |
| `p X` | one variable |
| `edoxa processes` | every process, what it waits for, and where |

A run-time error stops the program at the goal that made it.

Use these commands instead of `next`, `finish` and `bt` of LLDB, which follow
the C stack: in compiled Edoxa the rest of a clause runs inside the predicate it
has called. Note also:

- A step is a line. Goals on one line are passed together, unless they call a
  predicate of the program.
- After a failure the program returns to an earlier choice. `next` and `finish`
  stop there if its clause is still being proved.
- A last call leaves no trace (§13.4), so `edoxa where` does not show the clause
  that made it.
- `<<process 1>>` is the number of a handle; `edoxa processes` shows the numbers
  that error messages use.
- With `--workers`, several processes move during one step. Debug with one
  worker if the error allows it.
- On macOS, LLDB needs the permission to run programs: `sudo DevToolsSecurity
  -enable`, if it asks.

### 13.7 The tracer

A program compiled with `-g` can report what its predicates do. This needs no
debugger:

```sh
edoxac/build/edoxac -g prog.edoxa -o prog
./prog --trace
```

| Option | Predicates that are reported |
|---|---|
| `--trace` | those of the program, without the library |
| `--trace=path,halve/2` | only these, of the program or of the library; may be combined with `--trace` |
| `--trace-all` | all, including built-in ones |

Every line has the number of a call, an event, and the call with the values its
arguments have at that moment. Indentation shows which call made it:

```
     4 call     path "b" "d" _10
     5 call       road "b" _13
     5 exit       road "b" "c"
     6 call       path "c" "d" _12
     7 call         road "c" _15
     7 fail         road "c" _15
     6 fail       path "c" "d" _12
     5 redo       road "b" "c"
     5 exit       road "b" "d"
```

| Event | Meaning |
|---|---|
| `call` | the predicate is called |
| `exit` | it has succeeded |
| `redo` | something later has failed, and it is asked for another solution |
| `fail` | it has no (more) solutions |

- The trace goes to standard error, and the output of the program to standard
  output: `./prog --trace 2> trace.txt` separates them.
- Processes other than `main` are named at the beginning of the line.
- A call without `exit` or `fail` was not finished: a solution was enough (as in
  the condition of `->`), or the process ended, or an error occurred. The last
  `call` before a run-time error is usually the one that made it.
- A predicate that is inferred to have at most one solution has no `redo`.
- A last call ends together with its caller, so a predicate that calls itself for
  ever never reports `exit`. The tracer remembers these calls, and the memory of
  such a program grows while it is traced.
- The goals `=`, `!`, `?`, `->` and lambda abstractions are not reported, and
  lines are cut after 500 characters.
- A trace is long and slow. Name the predicates that matter, with `--trace=…`.

#### Stopping at the events: `--debug`

`--debug` stops at the events of the tracer and asks what to do. It is built into
the runtime and needs no other program, but works at the level of Edoxa:
predicates, their arguments and processes. A crash in the runtime or in the
machine code is a matter for LLDB (§13.6).

```
$ ./prog --debug
     1 call main   (ports.edoxa:26)
debug> b likes/2
breakpoint at likes/2
debug> c
     8 call     likes "bob" "red"   (ports.edoxa:15)
debug> bt
     8 call     likes "bob" "red"   (ports.edoxa:15)
     6        favourite "bob" "red"   (ports.edoxa:28)
     1      main   (ports.edoxa:26)
debug> n
     8 fail     likes "bob" "red"   (ports.edoxa:15)
```

At the end of a line is the place of the call in the source: the file and the
line where the goal is written. A process starts at the place where it was
started (`|`, `spawn`). Where no goal made the call (`main`, or a call from the
runtime), it is the place where the predicate is declared.

| Command | Meaning |
|---|---|
| `s`, `step`, or an empty line | stop at the next event |
| `n`, `next` | stop at the end of this call (`exit` or `fail`), skipping what it calls |
| `o`, `out` | stop at the end of the call that made this one |
| `c`, `continue` | run to the next breakpoint |
| `b NAME`, `break NAME` | stop at every event of a predicate, `NAME` or `NAME/ARITY`, also of the library |
| `b`, `break` | list the breakpoints |
| `d NAME`, `delete NAME`; `d` | remove a breakpoint; all of them |
| `bt`, `where` | the open calls, this one first, with their arguments as they are now |
| `a`, `args` | the arguments of this call, one a line and not cut (`=`: the result of a function) |
| `p`, `print` | this call again, not cut |
| `q`, `quit` | end the program, with exit status 1 |
| `h`, `help` | the list of commands |

- The program must be compiled with `-g`. The commands are read from the
  terminal, so the program keeps its standard input; `--debug=FILE` reads them
  from a file instead, and the program runs on without stopping after the last.
- A breakpoint stops also inside `next` and `out`.
- Under `--debug` all processes run on one worker, whatever `--workers` says:
  while the program waits for a command, nothing else of it runs.
- `--trace` may be added: then every event is reported, and the debugger stops
  where its commands say.

### 13.8 The profiler

`--profile` tells where a program compiled with `-g` spends its time:

```sh
edoxac/build/edoxac -g prog.edoxa -o prog
./prog --profile
```

At the end it writes a table to standard error, after the program's output:

```
profile: 33.08 s, 25026 samples, about one a millisecond (0.0% outside the predicates)
  self%  total%        calls  predicate
   19.7    19.7     66065541  member/2  (library)
   10.9    16.4      9712067  sat/2  (library)
    7.7     7.7     24012198  append/3  (library)
    7.3    18.8     10687308  chain_from/4  (library)
    5.0    36.1      2736268  applicable/4  (library)
```

| Column | Meaning |
|---|---|
| `self%` | of the samples, those taken while the predicate itself was running |
| `total%` | those taken while it was running or waiting for a call it made, however deep |
| `calls` | how often it was called; exact, not sampled |

- Every millisecond, each worker that runs a process notes the predicate it is
  in and the open calls below it. A sample that falls in a lambda abstraction or
  in the runtime counts for the predicate that is open. One "outside the
  predicates" was taken before `main`, or in a process that is not running a
  predicate.
- The rows are sorted by `self%`, and the first 40 are shown.
- A last call replaces its caller, as in the tracer: the time of `app` in
  `nrev([X | L], R) :- nrev(L, R1), app(R1, [X], R)` does not count in the total
  of `nrev`.
- With `--workers N`, the samples of all workers are added together.
- The numbers are those of the `-g` program, which keeps terms readable for the
  debugger and runs about three times slower than an optimized one. Following
  the calls makes it another third slower. The proportions usually stay about
  the same in the optimized program, but this is not guaranteed.
- `--profile` can be combined with `--trace`, which reports the same lines as
  without it.

### 13.9 Tabling

`table p.` makes the compiler keep the answers of `p`, a predicate or a function of
the same module:

```prolog
type edge, path  int -> int -> o.
table path.
path X Y :- path X Z, edge Z Y.      -- left recursion: without the table it never ends
path X Y :- edge X Y.

func fib  int -> int.
table fib.
fib N = (if N < 2 then N else fib (N - 1) + fib (N - 2)).   -- one call for each number
```

- Each call is evaluated once. Two calls are the same if they differ only in the
  names of their variables: `path 1 Y` and `path 1 Z`, but not `path 2 Y`.
- A call ends if it has finitely many answers and leads to finitely many other
  calls, also in graphs with cycles. `p X :- p [a | X]` leads to infinitely many.
- **Order and repetition.** All the answers are found before the first one is
  given, and each is given once, in no promised order. `once (p X)` costs as much
  as all of them.
- **Modes and determinism** are those of the clauses: `fib` has one result.
- **The answers belong to the process** that has asked, and stay until it ends or
  calls `forget_tables`. Another process computes them again.
- **What a tabled predicate may do.** It must only compute, since the answer must
  not depend on when it is asked. The compiler refuses one that reaches input or
  output, the clock, channels, processes, or predicates that `=>` extends, and
  names the way there. C code in `extern c` is taken at its word. An argument
  cannot be a predicate or a function.
- **Recursion through a condition.** `not`, `->`, `once` and `findall` must see
  complete answers. If the call in the condition depends on the one that is being
  evaluated, the program stops with an error, and never gives a wrong answer:

  ```prolog
  table win.
  win X :- move X Y, not (win Y).    -- right for a game without cycles
  ```

  ```
  Edoxa runtime error: a condition (not, ->, once, findall) in the evaluation of the
  tabled game.win/1 depends on that call itself, whose answers are not complete yet: ...
  ```

  A goal of the recursion cannot be passed to another predicate, such as `filter`;
  collect its solutions with `findall`.
- An explanation (§14.7) does not look into a tabled predicate.
- **Cost.** A recursive call is evaluated again until a pass finds nothing new. A
  path along a chain of N edges by left recursion takes N passes, in all a time
  that grows with N² (0.4 s for 2,000 edges).

### 13.10 Incomparable types

`incomparable t.` in the module of the kind `t` says that different terms of `t` may mean the same thing, so that `=` cannot
tell whether they are equal:

```prolog
kind frac ::= over int int.
incomparable frac.                      -- over 1 2 and over 2 4 are the same number

type equal  frac -> frac -> o.          -- the module gives its own comparison
equal (over A B) (over C D) :- A * D = C * B.
```

Where two terms of the type meet, the program stops with an error instead of a wrong answer:

- **At compile time**, if both sides of an equation certainly have a value: `half 1 = half 2`, also inside of written lists
  and constructors. If this comes from a call that already gives the result, the message names the call.
- **When the program runs**, elsewhere: in `member`, in `p X X`, between two lists, where a function is passed on, and in
  `sort`, `solutions`, `compare` and the keys of maps. It is an error of the process, not a failure, so
  `not` and `else` do not take it for "false".

What remains allowed:

- `X = T` where X has no value yet, and `L = []`.
- A constructor in the head of a clause takes a term apart: `value (over N D) N D`. In an equation, it does so if there is a
  new variable in it: `X = over N _`.
- Constants such as `nothing` are patterns, and terms with different constructors are different.
- A term is equal to itself: `p X X` holds for the very same term. Another one made in the same way is refused.
- `findall`, copying, channels and `to_json`, which compare nothing.

A tabled predicate cannot have an argument of such a type (§13.9). The types `exact`, `unit`, `line` and `precise` of §14.15 to
§14.17 and `creal` (§14.19) are incomparable. A module with a predicate of the name `incomparable` can state facts about it as before.

### 13.11 Literals of other types

`4` is an `int` and `0.1` a `real`. A module can say that its own type is written with the same numbers:

```edoxa
kind money ::= cents integer int.                     -- n / 10^k

func whole  int -> money.                            -- for 4: whole 4
whole N = cents (big N) 0.
func decimal_money  string -> int -> money.          -- for 4.25: decimal_money "425" (~ 2)
decimal_money S K = X :- string_to_big S M, ( K > 0 -> X = cents (M * (big 10 ^ K)) 0 ; X = cents M (~ K) ).

literals whole, decimal_money.

func price  string -> money.
price "tea" = 3.
price _ = 4.25.
```

`literals f, g.` names functions of the module: one of type `int -> t` for whole numbers, one of type `string -> int -> t` for
those with a point or an exponent, one of type `string -> t` for whole numbers that do not fit an `int`, or only some of them.
Without the last one, such long numbers go to the second, with the exponent 0. `t` is a kind of the module without parameters. The second function gets
the digits, with a `-` in front of a negative number, and a power of ten, so that no digit is lost. The functions may be private.

- **A literal is an `int` or a `real` wherever that is possible.** It becomes a number of the type `t` only where `t` is
  expected: as an argument, as the result of a function, beside a number of this type in `4 * X`, `[1, X]` or `1 = X`. So a
  program that was right before means the same.
- The type must be known when the goal with the literal is read, from the left to the right. In `Y = 1, p Y` nothing says
  that 1 is a `money`, and Y is an `int`: write `p 1`, or `Y = whole 1`.
- Literals alone do not choose a type: `1.5 + 2` is an error, also where some type would take both, unless its type is expected.
- In the head of a clause, a literal of such a type is computed and compared as with `=`, not matched. If the type is incomparable
  (§13.10), that is an error.
- The function is called each time that the literal is used, as if it were written there (but see the constants below).

**Conversions.** `conversions f, g.` names functions of the module of a type `s -> t`, where `t` is a kind of the module, and `s` another type, both without
parameters. Where a `t` is needed and there is an `s`, the compiler puts `f` there. In the library, a `rational` stands so for a `creal` (by `creal_ratio`) and for a
`polynomial` (by `constant`): if `Q` is a `rational`, then `Q * X` is right for both.

- **Only a clause that has no types without it** is read with conversions. So a program that was right before means the same.
- **Only values are converted**: what a function gives, everywhere; a variable as an argument of a function, or as its result. A variable alone in a goal is not, as in
  `p Q`, for `Q` may get its value from there: write `p (creal_ratio Q)`.
- As little as possible is converted, and as late: in `X = sqrt (Q / 2)` the quotient is one of fractions.
- There is no conversion back, and none through a third type.

In the library, `integer` (§14.13), `rational` (§14.14), `exact` (§14.15), `precise` (§14.17) and `creal` (§14.19) have literals. An `integer` is a
whole number: `0.5` and `1e30` are none. A literal of the others is exactly the number that is written. A module with a predicate of the name `literals` can state facts about it as before.

**Constants are computed once.** An expression of `rational`, `integer` or `creal` made only of literals and of the functions of the runtime, such as `1 / 4` or `2 ^ 100 - 1`, is computed when the program first reaches it, and its value is then kept until the program ends. So it costs next to nothing in a loop, and
an error in it, such as a division by zero, still comes only where and when the program gets there. A program compiled with `-g` computes it each time. Numbers of `precise` are computed in each run, for they depend on its number of bits.

## 14. Standard library

The modules are in `edoxac/lib`, written in Edoxa. `builtin`, `processes`, `maps`,
`arrays`, `json`, `dates`, `net`, `http` and `csv` rest on primitives of the
runtime (`extern runtime`, §4); `sqlite` and `zlib` call their C libraries.

| Module | Contents |
|----------|------------------------------------------------------------|
| `builtin` | the types of §4; arithmetic (`+ - * / div mod abs min max sqrt`, `wrap_add`, `wrap_sub`, `wrap_mul`, conversions); the bits of an `int` (`bit_and`, `bit_or`, `bit_xor`, `bit_not`, `shift_left`, `shift_right`, `word_mul_high`, `word_less`: §13.2); comparisons; strings (`^`, `size`, `int_to_string`, `term_to_string`, `term_to_text` (the same on several indented lines, if one of 80 characters is too short), `format`, `join`, `pad_left`, `pad_right`, `string_to_int`, `split`, `lines_of`, `trim`, `substring`, `string_index`, `string_index_from`, `byte_at`, `copy_string`, `string_to_codes`, `codes_to_string`, `to_utf8`: §14.0); output (`print`, `write`, `nl`, `printf`, `flush`, `error`); input and files (§14.0); `garbage_collect`; `solutions` (sorted, unique) and `findall`; `new_channel`, `spawn`, `stop`, `replicate` |
| `lists` | `member`, `memb` (first match), `append`, `length`, `rev`, `nth`, `last`, `select`, `delete`, `map`, `filter`, `exclude`, `foldl`, `all`, `some`, `condense`, `remove_dups`, `sum`, `phrase` |
| `processes` | handles, outcomes, time limits, buffered channels: `start`, `await`, `watch`, `cancel`, `within`, `supervise`, `buffered`, `close`, `each` (§8.1, §8.2) |
| `maps`, `arrays` | persistent maps and arrays (§14.2) |
| `buffers` | numbers that are changed in place, for loops that must be fast: `with_buffer`, `at`, `put` (§14.18) |
| `big_buffers` | the digits of an `integer` in a buffer (§14.18) |
| `json`, `dates` | JSON texts, values of any kind as JSON, the clock and the calendar (§14.3) |
| `net` | TCP connections, and terms sent between programs (§14.4) |
| `http` | an HTTP/1.1 client for `http://` and `https://` (§14.5) |
| `csv` | CSV texts and files, in UTF-8, Latin-1 or Windows-1252 (§14.6) |
| `proofs` | the proof of a goal, or why it fails, as a term, to print or search (§14.7) |
| `why` | an agent that answers *why?* with a proof, cut at what the receiver knows (§14.7) |
| `samples` | values of any kind, for tests (§14.10) |
| `constraints` | arithmetic over variables without a value: `constrain`, `domain`, `all_different`, `cumulative`, `label`, `minimize` (§14.12) |
| `integers` | integers of any size: `big`, `string_to_big`, `gcd`, `shift`, `bit_length`, `isqrt`, and the operators of `int` (§14.13) |
| `rationals` | exact fractions: `ratio`, `real_to_rational`, `rational_to_decimal`, `continued_fraction`, and the operators (§14.14) |
| `exact_reals` | real numbers without rounding, by continued fractions: `exact_sqrt`, `exact_pi`, `exact_to_decimal`, `enclose` (§14.15) |
| `lrt` | the constructs of LRT for exact real numbers in [-1, 1]: `cons`, `tail`, `rtest`, `evaluate`, `average`, `product`, `quotient`, `limit`; and of the whole line, with `+ - * /` (§14.16) |
| `precise_reals` | real numbers for computing, as right as asked for: `precise_ratio`, `approximate`, `below`, `rtest`, `limit`, `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan`, `precise_pi` (§14.17) |
| `creals` | real numbers that can be kept, and asked for digits later: `creal_ratio`, `digits`, `approximation`, `compare_within`, `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan`, `creal_pi`, `limit`, `number`, `from_exact`, `precise_of`, `rcons`, `rtail`, `rtest`, `rlimit` of LRT, and `cut`, `inverse`, `rtest_between` (§14.19) |
| `polynomials` | polynomials in several variables with fractions as coefficients: `variable`, `constant`, `coefficients`, `degree`, `derivative`, `substitute`, `polynomial_to_string` (§14.20) |
| `real_roots` | `real_roots P`: the real roots of a polynomial, as `creal` numbers (§14.20) |
| `singular` | Gröbner bases by the program Singular: `groebner`, `eliminate`, `normal_form`, `same_ideal` (§14.21) |
| `real_solutions` | the real solutions of systems of polynomial equations, as `creal` numbers: `real_solutions`, `proved_real_solutions` (§14.22) |
| `meta` | the rules of a program as data: read, compare and change them, and prove goals with them (§14.8) |
| `agents` | Atkinson's agents ⟨W, A, D, V⟩ with an audience. Parts: `agent_name`, `world`, `actions`, `desires`, `values`, `audience`, `intentions`. Satisfaction: `cert`, `known`, `assumable`, `sat_s`, `sat_a`, `true_in`, `possible_in`. Change: `after`, `perform`, `adopt`. BDI cycle: `plan`, `options`, `deliberate`, `execute`, `pursue`, `intend`, `drop`, `achieved`. Process: `serve_agent` |
| `karo` | the KARO logic: B, K, D, [α], ⟨α⟩, ability, opportunity, Can, goals, commit, uncommit (`karo_step`) |
| `bratman` | intentions as partial plans: `bratman_step`, `bratman_run`, `admissible`, `intends_that`, `expects` |
| `cl` | Cohen and Levesque's Happ, AGoal, PGoal and Intend over finite runs: `clsat`, `cl_record` |
| `hybrid` | nominals and @ over timelines: `hsat`, `at_moment`, `bel_at` ($\mathrm{Bel}_g^t$), `well_named`, `run_timeline` |
| `kelsen` | legal orders: `norm`, `valid`, `validity_chain`, `connections`, `precedes`, `prevailing`, `antinomy`, `conflicting`, `coherent`, `is_obliged`, `is_permitted`, `is_forbidden` (the system OS), `complies`, `lawful_actions`, `allowed_in`, `merge_orders`, `norm_relation` ($R^n_{a,g}$), `kelsen_model`, `joint_kelsen_model` |
| `schedules` | plans whose actions take time, under norms with a deadline: `choose_schedule`, `choose_fading`, `choose_teams`, `choose_again`, `choose_or_break`, the same for teams that are alike (`choose_teams_sym`, `choose_again_sym`, `choose_or_break_sym`), with a limit of time (`choose_teams_within`, `choose_again_within`, `choose_teams_sym_within`, `choose_again_sym_within`), `weigh_slots`, `weigh_fading`, `weigh_teams`, `instances_at` (after Shams et al., 2017) |
| `ihl` | intuitionistic hybrid logic on finite models: `isat`, `forces`, `ihl_valid`, `persistent`, `ihl_problems`. Multi-agent models: `mkstate`, labelled transitions `iedge`, epistemic relations `ieq`, and the formulas `ibox_act`/`idia_act` ([g:a], ⟨g:a⟩), `ibox_ag`/`idia_ag`, `iknow`, `iep_dia`. Communication as refinement: `comm_step`, `comm_ihl_model`, `comm_problems` |
| `conversation` | the steps of a model from the messages that agents received: `recorder`, `serve_recorded`, `recorded`, `claim`, `comm_steps` (§14.1) |

The manual has a chapter on each library:

- [edoxalang.md](../../dokumentation/edoxalang.md) §6–11: the agent libraries;
- the same, §12–14: processes, the network and HTTP, and data (JSON, dates, CSV);
- [../../atkinson](../../atkinson): argument scheme AS1, the objections to it,
  value-based argumentation frameworks, and AATS with argument scheme AS2.

### 14.0 Strings, input, files and the environment

A string is a sequence of bytes, as a rule UTF-8; positions count bytes from 0.
Any byte may be in it, a zero byte too: a file read with `read_file`, a body
fetched over HTTP and text received on a socket keep all their bytes, and `write`
shows the bytes that are not printable as `\xHH`, which reads back as the same
string. Only a name that the system takes (a file, a variable of the
environment, a host, a certificate) cannot hold a zero byte: the operation fails,
and `io_error` says why. A string knows its length, so `size`, `^`, `substring`,
`string_index_from` and `byte_at` take a time that does not depend on the length
of the string: a program can walk through a text of megabytes a byte at a time.
`substring`, `split`, `lines_of`, `trim` and the fields that `csv_rows` and
`csv_table` give share the bytes of the string they come from instead of copying
them, so a slice keeps that whole string alive. To keep a small piece of a large
text and let the rest go, copy it with `copy_string`.

| Goal or function | Meaning |
|---|---|
| `size S` | the number of bytes |
| `substring S From N` | `N` bytes from `From`; fewer at the end, `""` past it |
| `string_index Sub S I` | `I` is the first position of `Sub` in `S`; fails if there is none |
| `string_index_from Sub S From I` | the same, from `From` on |
| `byte_at S I B` | the byte at `I` (0 to 255); fails outside the string |
| `copy_string S` | a copy of `S` with bytes of its own, not shared with the string it was cut from |
| `string_to_codes S` | the Unicode code points; a byte that is not UTF-8 becomes U+FFFD |
| `codes_to_string Cs` | the string of the code points; an error for one that is not a character |
| `to_utf8 Enc S` | `S`, read in the encoding `Enc` (`"utf8"`, which drops a byte order mark, `"latin1"` or `"cp1252"`; another is an error), as UTF-8 |

```prolog
-- count the commas, a byte at a time
commas S I N C R :- (I >= N -> R = C
    ; byte_at S I B, I1 is I + 1, (B = 44 -> C1 is C + 1 ; C1 = C), commas S I1 N C1 R).
```


| Goal | Meaning |
|---|---|
| `read_line L` | the next line of the standard input, without its end; fails at the end of the input |
| `read_file Name Text` | the contents of a file, every byte |
| `write_file Name Text`, `append_file Name Text` | replace a file; add to it |
| `file_exists Name` | succeeds if there is such a file |
| `io_error Msg` | why the last of these operations failed |
| `program_args As` | the arguments of the program |
| `getenv Name V` | an environment variable; fails if it is not set |
| `halt Status` | end the whole program |

An operation that cannot be done fails, so a program can react:

```prolog
main :- (read_file "facts.txt" T -> forall (member L (lines_of T)) (print L, nl)
        ; io_error E, print E, nl).
```

### 14.1 Multi-agent IHL models and communication

Multi-agent models are data of the module `ihl`; there is no block syntax
for them.

```prolog
kind iedge     ::= iedge string string string string.     -- iedge(D, Ag, Act, E)
kind ieq       ::= ieq string string string.              -- ieq(Ag, D, E)
kind comm_step ::= comm_step string string string string. -- comm_step(Next, Sender, Receiver, Prop)
kstate ::= ... | mkstate string (list string) (list (pair string string))
                         (list iedge) (list ieq) (list (pair string string)).
               -- mkstate(S, Worlds, Same, Edges, Eqs, Val)
```

| Constructor | Meaning |
|---|---|
| `iedge(D, Ag, Act, E)` | at the state, the agent `Ag`, by the action `Act`, goes from world `D` to world `E` |
| `ieq(Ag, D, E)` | at the state, `Ag` cannot tell `D` from `E` ($D \approx_{s,\mathit{Ag}} E$) |

$\approx_{s,\mathit{Ag}}$ is the `ieq` pairs of `Ag` together with $\sim_s$,
closed to an equivalence (`ep_same`). The global access $\prec_s$ is the
union of all edges, whatever the agent and action.

| Formula | Holds at state s, world d, when |
|---|---|
| `ibox_act(Ag, Act, F)`, [Ag:Act] F | for every t ≥ s and every edge `iedge(d, Ag, Act, e)` at t, F holds at (t, e) |
| `idia_act(Ag, Act, F)`, ⟨Ag:Act⟩ F | for some edge `iedge(d, Ag, Act, e)` at s, F holds at (s, e) |
| `ibox_ag(Ag, F)`, `idia_ag(Ag, F)` | the same, over every action of `Ag` |
| `iknow(Ag, F)`, $K_{\mathit{Ag}}$ F | for every t ≥ s and every e with $d \approx_{t,\mathit{Ag}} e$, F holds at (t, e) |
| `iep_dia(Ag, F)` | for some e with $d \approx_{s,\mathit{Ag}} e$, F holds at (s, e) |

All agents share the worlds of a state. An agent follows only the edges
labelled with its name and knows only what holds in every world it cannot
tell apart; no relation takes an agent to worlds that are not in the
state. `iat(Nom, F)` (@) evaluates F at the world named `Nom` from any
world; it carries no agent.

**Communication.**

```prolog
comm_ihl_model(InitS, Worlds, Edges, Val, Obs, Steps, Noms, M)
  Obs    list (pair string (list string)): the propositions each agent observes at InitS
  Steps  list comm_step, in order
```

`comm_ihl_model` builds the model M:

- the state `InitS`, and one state `Next` for each step, each above the
  previous one; all have the worlds `Worlds`, the edges `Edges`, the
  valuation `Val` and no `Same` pairs;
- at each state, `ieq(Ag, D, E)` for D ≠ E exactly when D and E agree on
  every proposition Ag observes there (`build_ieqs`);
- an agent that speaks or hears but is not in `Obs` observes nothing;
- an agent says only what it knows. So `comm_step(Next, Sender, Receiver, Prop)`
  can happen just in the worlds where $K_{\mathit{Sender}}$ `Prop` holds before the
  step, and at `Next` the receiver tells these worlds from the others. When
  the sender can tell at every world whether `Prop` holds, they are the
  worlds where `Prop` holds. The receiver never learns more than the sender
  knew;
- if the sender knows `Prop` in no world, there is no model:
  `comm_ihl_model` fails.

So $\approx_{\mathit{Receiver}}$ can only shrink along ≤, and $K_{\mathit{Ag}}$
F, once true, stays true. `ihl_problems` checks that edges grow along ≤
(covariant) and that indistinguishability only shrinks (contravariant).

```prolog
comm_problems(D, Worlds, Val, Obs, Steps, Ps)
```

`Ps` are the steps, in words, whose sender does not know what it says when
`D` is the actual world. It also explains why `comm_ihl_model` has failed.
With `Ps = []`, the whole conversation can have taken place in `D`.

**From messages to steps.** The module `conversation` builds the steps from
the messages that agents received on their channels:

| Predicate | Meaning |
|---|---|
| `recorder(Rec)` | start a recorder that listens on the channel `Rec` |
| `serve_recorded(Rec, Reads, H, K, Inbox)` | as `serve_agent(H, K, Inbox)`, and note the claims among the messages. For an agent block `a`, `H` is `a_handle` and `K` comes from `a(K)` |
| `Reads(Msg, Sender, Prop)` | written by the program: the claim that `Msg` makes, and who makes it. If it fails, `Msg` is not a claim and is not noted |
| `claim(P, C, Prop)` | the name of the claim that P has certainty C: `"p"` if C > 0, `"not_p"` if C < 0; fails if C = 0 |
| `recorded(Rec, Hs)` | what has been heard so far, the oldest first: `heard(Sender, Receiver, Prop)` |
| `comm_steps(Hs, Steps)` | the steps; the state after the n-th message is `"message n"` |

The receiver notes a message when it gets it, before its handler runs. So a message
that nobody received is not in the record, and a message comes after those that
led to it, also with several workers. Messages that do not depend on each
other may be recorded in either order.

Notes:

- The sender is the one that the message names: `Reads` takes it from the
  message, so a message type needs a field for it.
- A step passes a proposition only; edges and valuation are unchanged.
  Beliefs and intentions of agents change in the module `agents`
  (`set_belief`, `drop`, `intend`).
- `comm_problems` compares what was said with `Obs` and `Val`, not with the
  beliefs of the agents: an agent may believe, and say, what is false.
- Inside an agent block `intend` is a keyword; call the library predicate
  through a wrapper defined outside the block.

Example ([case_study/pierson/conference.edoxa](../../case_study/pierson/conference.edoxa)):

```prolog
comm_ihl_model "before" ["w_malice", "w_innocent"] []
    [pr "malice" "w_malice", pr "not_malice" "w_innocent"]
    [pr "trollope" ["malice"], pr "livingston" []]
    [comm_step "message 1" "trollope" "livingston" "malice"]
    [pr "actual" "w_malice"] M
```

`iknow "livingston" (iprop "malice")` fails at `before` (Livingston cannot
tell the two worlds apart) and holds at `message 1`; `ihl_problems M []`. The
program does not write the step: it comes from the message that Livingston received.

**Deontic status (module `kelsen`).** For a legal order `O`, an agent `Ag`
and its beliefs `W`:

| Predicate | Holds when |
|---|---|
| `is_forbidden(O, Ag, W, to_be(F))` | F entails the disjunction of the states that some prevailing norms forbid, where these norms can all be complied with. (In a coherent order: of all the forbidden states, if there are any) |
| `is_permitted(O, Ag, W, T)` | `T` is not forbidden (OS1) |
| `is_obliged(O, Ag, W, to_be(F))` | the negation of F is forbidden |
| the same for `to_act(F)`, `to_do(A)` | F is a formula of actions (`formula string`); `to_do("a")` is `to_act(lit("a", 1.0))` |
| `coherent(O, Ag, W)` | neither the forbidden states nor the forbidden conduct cover all cases; then, and only then, Pp ∨ P¬p (OS2) |
| `conflicting(O, Ag, W, Ids)` | a least set of prevailing norms, about states or about actions, whose prohibitions cover all cases |
| `breaches(O, Ag, W, Done, Ids)` | `Ids` are the norms about actions not complied with, when the actions `Done` (names) are all that Ag did |
| `broken(O, Ag, W, Done, Ids)` | the actions `Done` already break the norms `Ids`, whatever Ag does next |
| `outstanding(O, Ag, W, Done, Ids)` | in `breaches`, not in `broken`: what Ag must still do |
| `instances(O, Ag, W, Done, Is)` | the instances of the norms with a deadline after the actions `Done`: `instance(Norm, Modality, Action, From, Until, Standing)`, one each time the action that starts the norm is done. `From` is its time (the place of that action in `Done`; 0 for the beginning), `Until` is `due_at(T)` or `to_the_end`, `Standing` is `complied`, `violated` or `pending` (Shams et al., 2017, Definitions 11–14). `breaches`, `broken`, `outstanding`, `complies_after` and `lawful_after` take them into account: at its deadline, a pending obligation stands against every other action. An instance already violated stands against nothing more |
| `complies_after(O, C, A)`, `lawful_after(O, C, As)` | after the conduct `C = conduct(K, Done)`, the agent may do `A`; the actions it may do |
| `now_agent(C, K1)`, `did(A, C, C1)`, `done_in(Events, Done)` | the agent after its conduct; one more action recorded; the actions in the events of `pursue` |
| `delicts(O, C, Ids)` | the norms the agent of `C` has broken: `breaches` in its period, and `violations` in what it believes now |
| `sanctions(O, Cs, O1, Ds)` | `O1` is `O` with the sanctions that the conducts `Cs` call for in force; `Ds` are `due(Sanction, Offender, Delict)`. A sanction not applied is a delict in its turn |
| `weigh(O, K, Plan, Out)` | `Out = outcome(Plan, Reached, Broken, Utility)`, of the kind `plan_outcome`: the active desires whose goal holds before or after one of the actions, the norms the plan breaks (`delicts`, with the period ending with the plan) paired with how many times (each broken instance of a norm with a deadline counts), and the worth of what it reaches less the cost of what it breaks (Shams et al., 2017, Eq. 19) |
| `plans(O, K, N, Os)`, `best_plans(O, K, N, Os)` | the plans of at most `N` actions (whose preconditions hold when they are done) that reach a desire, weighed; those with the greatest utility, the shortest of them. A norm is not a barrier: the agent may break it when what it gains is worth more |
| `weigh_after(O, C, Plan, Out)`, `plans_after(O, C, N, Os)`, `best_plans_after(O, C, N, Os)`, `choose_after(O, C, N, Out)` | the same for a plan that continues the conduct `C = conduct(K, Done)`: what to do next in the middle of the period. The plan is weighed with what is already done (`Done` and `Plan` together): the past is the same for every continuation, and the norms it has started still bind. Once a desire is reached, the empty plan (to do nothing more) is one of the plans |
| `choose(O, K, N, Out)` | the first of `best_plans`. `choose` and `choose_after` do not weigh every plan: they visit each state once (what is believed, reached and still pending), so a larger `N` costs little once all the states have been seen. The time grows with the number of states, which is exponential in the number of independent goals. Beliefs, conditions and effects must be ground |
| `choose_schedule(O, K, Durations, H, Out)` | module `schedules`: the same for actions that take time, one at a time. `Durations` is a list of `pr Action Time` (1 if an action is not there), and `Out = schedule(Slots, Reached, Broken, Utility)` with `Slots` a list of `slot(Start, End, Action)`: the best schedule that ends by the time `H`, of these one that ends first. An action needs its conditions when it starts, and has its effects when it ends. Norms with a deadline count units of time: from the end of the action after `after`, the action they are about has to start (or not to start) before the time of `within` is over (Shams et al., 2017, Definitions 2–14). With every action lasting 1 they mean what they mean for `choose`. The agent may wait, which it does only for a prohibition to end. `within` and the durations are in the same unit; a coarser unit makes waiting faster to plan |
| `choose_fading(O, K, Durations, Fades, H, Out)`, `weigh_fading(O, K, Fades, Slots, Out)` | module `schedules`: the same as `choose_schedule` and `weigh_slots`, with desires whose worth falls with time. `Fades` is a list of `fades(Desire, Points)`, with `Points` pairs `pr Time Percent` in order of time: what is left of the worth when the desire is first reached, in straight lines between the points, constant before the first and after the last, rounded down. The percentages may not rise (an error); a desire that is not there keeps its worth |
| `choose_teams(O, K, Teams, Durations, Fades, H, Out)`, `weigh_teams(O, K, Teams, Fades, Jobs, Out)` | module `schedules`: the same as `choose_fading` and `weigh_fading`, for several teams at once. `Teams` is a list of `team(Name, Actions)`, and `Out = joint(Jobs, Reached, Broken, Utility)` with `Jobs` a list of `job(Team, Start, End, Action)`. The beliefs, the desires and the norms are those of the agent `K`, whose own actions are not used; the teams share the beliefs. Each team does one thing at a time. The actions of two teams may overlap unless a condition or an effect of one contradicts one of the other (Definition 6 of Shams et al.; `in_conflict(A, B)`). A norm speaks of the name of an action, whichever team does it. The best plan may start an action later than it could, so that a deadline counted from its end is still open when another team is free. No team waits when starting sooner would do as well. The time to plan grows fast with the teams and with a finer unit |
| `choose_again(O, K, Teams, Durations, Fades, H, History, Out)`, `weigh_history(O, K, Teams, Fades, News, Jobs, Out)` | module `schedules`: to plan again in the middle of the period. `History = history(Now, Jobs, News)`: `Jobs` are those started by the time `Now`, with the times they really took; one under way has the end now expected, and is finished (to break it off: `choose_or_break`). `News` is a list of `news(Time, Name, Effects)`: what happened by itself, and what it changed; a norm can oblige to something `after` it, by its name. What can change (a road is open, a hospital works) has to be a fact, and a condition of the actions. `Out` has the past jobs too and weighs the whole period; deadlines that run go on running. `Durations` are those of the jobs to come. A history that cannot be is an error |
| `choose_or_break(O, K, Teams, Durations, Fades, H, History, Breaks, Out)` | module `schedules`: as `choose_again`, when what is under way may be broken off now. `Breaks` is a list of `break_off(Team, End, Action)`: the team may leave what it does, is then free at `End` (now or later: it may have to come back), and what it did counts as the job `Action`, usually an action without effects whose condition never holds. An obligation to do what was broken off is then not met. An action that a norm forbids is not broken off, since the history would no longer show that it was begun. If going on is as good, it goes on |
| `choose_teams_sym(O, K, Teams, Durations, Fades, H, Alike, Out)`, `choose_again_sym(O, K, Teams, Durations, Fades, H, History, Alike, Out)`, `choose_or_break_sym(O, K, Teams, Durations, Fades, H, History, Breaks, Alike, Out)` | module `schedules`: the same as `choose_teams`, `choose_again` and `choose_or_break`, but faster when some teams differ only in their own state, such as the place where they are. `Alike(W, Shared, Keys)` splits the beliefs `W`: `Shared` are those that belong to no team, and `Keys` has `pr(Team, pr(Group, State))`, three strings, for each team. Of the plans that differ only in which of two teams with the same `Group` and `State` does what, one is looked at. Teams with exactly the same actions need none of this: `choose_teams` finds them itself. **`Alike` is trusted, not checked**: teams of a group must be able to do the same from the same state, `State` must say all that `Shared` leaves out about the team, and `Keys` must name every team in every `W`. Otherwise the plan may not be the best, or none may be found, without a warning |
| `choose_teams_within(O, K, Teams, Durations, Fades, H, Limit, Out)`, `choose_again_within(O, K, Teams, Durations, Fades, H, History, Limit, Out)`, `choose_teams_sym_within(O, K, Teams, Durations, Fades, H, Alike, Limit, Out)`, `choose_again_sym_within(O, K, Teams, Durations, Fades, H, History, Alike, Limit, Out)` | module `schedules`: the same as those without `_within`, for problems with so many teams that the best plan takes too long. The search stops at `Limit`: `milliseconds(T)`, or `states(N)`, `N` steps of the search, which gives the same plan on every computer. `Out` is `best_plan(Joint)` if the search has ended; `good_plan(Gap, Joint)`, the best plan found until then, when no plan can be worth more than `Gap` more (with a `Gap` of 0, one may still end earlier or have fewer actions); or `no_plan_yet`. They fail if there is no plan at all. The limit is looked at between two steps, so the search ends a little after it |
| `weigh_slots(O, K, Slots, Out)`, `instances_at(O, Ag, W, Slots, Is)` | module `schedules`: a given schedule, weighed; the instances of the norms with a deadline in it |
| `cost_of(O, N, C)`, `worth_of(K, D, V)` | what breaking the norm `N` costs; what reaching the desire `D` is worth to `K` |
| `entails(Fs, Gs)` | when all the formulas `Fs` are true, so is one of `Gs` |
| `satisfiable(Fs)`, `equivalent(F, G)` | the formulas can all be true; are true in the same cases |

Entailment is that of propositional logic: a literal `lit(P, T)` is P if T > 0
and not P otherwise, whatever the size of T; the content of a `check` is unknown.
The variables of a norm stand for all their instances. A permission E that strictly precedes the
prohibition of G, where E entails G, leaves G ∧ ¬E forbidden. The time grows exponentially
with the number of alternatives in the worst case.

**Teams that are alike.** With `at(Team, Town)` in the beliefs, the actions of two
teams differ by the name of the team, although the teams can do the same. If a team
is nothing but its place, this says so:

```prolog
-- a team is its place, and nothing else
type alike  list (belief fact) -> list (belief fact) -> list (pair string (pair string string)) -> o.
alike(W, Shared, Keys) :-
    exclude(B\ sigma M\ sigma T\ sigma C\ B = belief(at(M, T), C), W, Shared),
    findall(X\ sigma M\ sigma T\ (member(belief(at(M, T), 1.0), W), X = pr(M, pr("team", T))), Keys).
```

`choose_teams_sym(O, K, Teams, Durations, Fades, H, alike, Out)` then looks at one of
the two plans "m1 helps here and m2 drives on" and "m2 helps here and m1 drives on".
Which of them it gives is not said; both are worth the same.

**The frames of `kelsen_model` and `joint_kelsen_model`.** At the state of a norm n:

| Frame | Transitions |
|---|---|
| `cumulative` | those allowed by n and by every norm it derives from (`grounds(O, N, Ms)`), each taken without regard to precedence |
| `separate` | those allowed by n alone |
| `resolved` | as `cumulative`, counting only prevailing norms, with their exceptions; the states are the valid norms |

In a model with the frame `resolved`, `lawful_transition(M, D, E)`, a transition from D
to E at every state, holds just when the action that leads from D to E
complies with the order.

### 14.2 Maps and arrays

Both are *persistent*: an operation makes a new map or array and leaves the old
one as it was, so backtracking needs no undoing.

A `map K V` (module `maps`) goes from ground keys to values. An operation on
one key takes logarithmic time. Maps with the same entries are equal.

| Goal or function | Meaning |
|---|---|
| `empty_map M` | the map without entries |
| `put_map K V M M2` | `M2` is `M` with the value `V` for `K` |
| `get_map K M V` | the value of `K`; fails if there is none |
| `remove_map K M M2` | `M2` is `M` without `K` |
| `map_size M` | the number of entries (a function) |
| `map_to_list M L`, `map_keys M Ks`, `map_values M Vs` | pairs `pr K V`, keys, values, in the order of the keys |
| `list_to_map L M` | from a list of pairs; the last value of a key counts |
| `update_map K P D M M2` | the value `V` of `K` (`D` if there is none) becomes `W`, where `P V W` |

An `array A` (module `arrays`) finds its elements by position, from 0. It is a
tree whose nodes have 32 children; `set_array` copies one path of it.

| Goal or function | Meaning |
|---|---|
| `list_to_array L A`, `array_to_list A L` | conversions |
| `new_array N X A` | `N` times `X` |
| `array_size A` | the number of elements (a function) |
| `get_array I A X` | element `I`; fails if there is none |
| `set_array I X A A2` | `A2` is `A` with `X` at `I`; fails if there is no element `I` |
| `push_array X A A2` | `A2` is `A` with `X` after the last element |

For numerical loops, a buffer (§14.18) is about 200 times faster.

### 14.3 JSON and dates

```prolog
kind json ::= jnull | jtrue | jfalse | jint int | jreal real | jstr string
            | jarr (list json) | jobj (list (pair string json)).
```

| Goal (module `json`) | Meaning |
|---|---|
| `string_to_json T J` | reads a JSON text (RFC 8259); fails if it is not one, and `io_error` tells where |
| `json_to_string J T`, `json_to_text J T` | writes it on one line; indented |
| `member_json N J V` | the member `N` of an object |
| `at_json Path J V` | follows member names: `at_json ["user", "name"] J V` |
| `to_json X J` | `J` is the value `X`, of any type made of numbers, strings and kinds with constructors |
| `from_json J X` | back, by the type that is expected of `X`; fails if `J` has another form, and `io_error` tells where |

The members of an object keep the order of the text. An integer that does not
fit in 64 bits is read as a `jreal`.

`to_json` and `from_json` need no code for a kind; the compiler describes the type to them:

| Value | JSON |
|---|---|
| `int`, `real`, `string` | a number, a number, a string |
| a list | an array |
| a list of `pr K V` where `K` is a `string` | an object, whose members are the pairs in their order |
| `pr A B` | an array of two |
| a value of kind `json` | itself: for parts whose form is not known |
| a constructor without arguments, `dot` | its name, `"dot"` |
| with one argument, `circle 1.5` | `{"circle": 1.5}` |
| with several, `at 1 2` | `{"at": [1, 2]}` |

```prolog
kind shape ::= circle real | box int int | group string (list shape) | dot.

type read_shape  string -> shape -> o.
read_shape T S :- string_to_json T J, from_json J S.

to_json (group "g" [dot, box 2 3]) J, json_to_string J T    -- {"group":["g",["dot",{"box":[2,3]}]]}
read_shape "{\"group\": [\"g\", [{\"circle\": \"big\"}]]}" S
     -- fails; io_error: JSON, at ["group"][1][0]["circle"]: expected a number, found the string "big"
```

- An integer is accepted where a `real` is expected, not the other way round.
- The value must be ground. Types without constructors, such as `map`, have no JSON form, which is an
  error when compiling: use `map_to_list` and `list_to_map`.
- A predicate for values of any type passes the description on, as with `send_term` (§14.4):
  `type save  string -> A -> typerep A -> o.`

A *time* in the module `dates` is a number of milliseconds since 1970-01-01
00:00 UTC. The calendar is the Gregorian one.

```prolog
kind date      ::= date int int int.            -- year, month, day
kind datetime  ::= datetime date int int int.   -- date, hour, minute, second
```

| Goal | Meaning |
|---|---|
| `now T`, `stopwatch T` | the time; microseconds since some fixed moment, for measuring |
| `local_offset T M` | at the time `T`, local time is `M` minutes ahead of UTC |
| `date_to_days D N`, `days_to_date N D` | days since 1970-01-01; the first fails if there is no such date |
| `valid_date D`, `weekday D W` | a test; 1 is Monday, 7 is Sunday |
| `add_days K D D2`, `days_between D1 D2 N` | `D2` is `K` days after `D`; `D2` is `N` days after `D1` |
| `time_to_datetime T D`, `time_to_local T D` | in UTC; in local time |
| `datetime_to_time D T` | from UTC |
| `date_to_string`, `string_to_date` | `2026-12-16` |
| `datetime_to_string`, `string_to_datetime` | `2026-12-16T09:30:00` |

### 14.4 The network

The module `net` has TCP connections. A process that waits for the network does
not hold up the others. An operation that cannot be done fails, and `io_error`
tells why.

| Goal or function | Meaning |
|---|---|
| `listen Host Port L` | accept connections; `""` is every address of the machine, port 0 a free one. Use `"127.0.0.1"` for programs on the same machine |
| `port_of L` | the port (a function) |
| `accept L S` | the next connection |
| `connect Host Port S` | connect to a listener |
| `connect_tls Host Port S` | the same, encrypted: see below |
| `connect_tls_with Ca Host Port S`, `listen_tls Host Port Cert Key L` | with certificates of one's own |
| `send_text S T` | send a text |
| `receive_line S L`, `receive_text S N T` | the next line, which fails at the end of the connection; `N` bytes, or fewer at the end |
| `send_term S X`, `receive_term S X` | send and receive a term |
| `close_socket S`, `close_listener L` | sockets are not collected: close them. A process that waits for one that is closed fails |
| `serve_socket L P` | runs `P S` as a process for every connection `S`; `P` must close it |
| `encode_term X T`, `decode_term T X` | the same encoding as a string, for example for files |

**Types.** The receiver checks that a term has the type it expects, and
`receive_term` fails if it has not. Terms made of `int`, `real`, `string` and
kinds with constructors can be sent. Channels, goals and functions cannot; the
compiler rejects them.

The type must be known where the term is sent or received. A polymorphic
predicate takes it as a last argument of type `typerep A`, which the compiler
supplies in calls:

```prolog
type send_all  list socket -> A -> typerep A -> o.
send_all nil _ _.
send_all (S :: L) X R :- send_term S X R, send_all L X R.

send_all [S1, S2] (ask 1 [2])       -- the last argument is left out
```

**Encrypted connections.** `connect` and `listen` neither encrypt nor
authenticate: with them, listen on `"127.0.0.1"` unless other machines have to
connect. For everything else there is TLS (version 1.2 or newer). Only opening is
different; the operations on the socket and the listener are the same:

```prolog
connect_tls "example.com" 443 S, send_text S "GET / HTTP/1.0\r\nHost: example.com\r\n\r\n"

listen_tls "" 4433 "server.pem" "server.key" L, serve_socket L answer
connect_tls_with "server.pem" "my.server" 4433 S
```

- `connect_tls` succeeds only if the server proves with a certificate that it is
  `Host` (a name or an address). The certificate must be vouched for by an
  authority that the system trusts, or, with `connect_tls_with`, by a certificate
  in the file `Ca`. There is no way to switch this off.
- `listen_tls` takes the certificate of the server, with those that vouch for it,
  and its key, as files in PEM format. The server does not ask clients for a
  certificate: if it must know who they are, the program has to find out.
- The handshake of a server takes place when the connection is first used, in the
  process that uses it, so a slow client does not hold up the others.
- A connection that breaks off is an error (`io_error`), not the end of the input.
- TLS uses the OpenSSL library (version 3; on Linux also 1.1) of the computer on
  which the program runs. It is loaded at the first use, so other programs do not need it. If it
  is not found, set `EDOXA_LIBSSL` to the file name of `libssl`.

### 14.5 HTTP

The module `http` is a client of HTTP/1.1, for `http://` and `https://` URLs.
The runtime does the exchange on a connection of its own: while a process waits
for a server the others go on, and it can be cancelled (`within`, `cancel`). A
request that cannot be made fails, and `io_error` tells why. A response with any
status, 404 or 500 too, is a response.

```prolog
kind response ::= response int (list (pair string string)) string.
```

| Goal | Meaning |
|---|---|
| `http_get Url R` | GET |
| `http_request Method Url Headers Body R` | any method; `Headers` is a list of `pr Name Value` |
| `http_request_with Ca Method Url Headers Body R` | trusting the certificates in the file `Ca` (`""`: those the system trusts) |
| `http_get_within Ms Url R` | GET; fails if there is no response within `Ms` milliseconds, and closes the connection |
| `http_get_ok Url Body` | GET; fails unless the status is 2xx |
| `status_of R S`, `body_of R B`, `header_of Name R V` | the parts; the names of the headers of a response are in lower case |

```prolog
Url = "https://earthquake.usgs.gov/fdsnws/event/1/query?eventid=us2000ar20&format=geojson",
(http_get_ok Url B -> string_to_json B J, ... ; io_error E, print E, nl)

http_request "POST" Url [pr "Content-Type" "application/json"] Json R
```

- HTTPS checks the server's certificate as `connect_tls` does (§14.4).
- Up to 5 redirections (301, 302, 303, 307, 308) are followed; after that the last
  response is the answer. A 303, and a 301 or 302 of a method other than GET and
  HEAD, continues with GET and no body. `Authorization` and `Cookie` are not sent
  to another host.
- The client sends `Host`, `Connection: close`, `Content-Length` when there is a
  body, and `User-Agent: edoxa` and `Accept: */*` unless `Headers` has them. It
  reads bodies by `Content-Length`, chunked, or to the end of the connection.
- A body is a string of bytes, which may be binary (an image, gzip). Text is in
  the server's encoding: `to_utf8 "latin1" B` converts it.
- Not supported: user names in URLs, compression, keep-alive, proxies.

### 14.6 CSV

The module `csv` reads and writes CSV as in RFC 4180: fields in double quotes may
hold the delimiter, line ends and doubled quotes; lines may end with LF, CRLF or
CR; empty lines are skipped. A row is a `list string`.

| Goal or function | Meaning |
|---|---|
| `csv_rows Text Rows` | the rows of a text, with `,` |
| `csv_rows_with Delim Enc Text Rows` | with another delimiter (`";"`, `"\t"`) and encoding (`"utf8"`, `"latin1"`, `"cp1252"`) |
| `read_csv File Rows`, `read_csv_with Delim Enc File Rows` | the same from a file |
| `csv_table Text Tab`, `csv_table_with Delim Enc Text Tab`, `read_csv_table File Tab` | the same rows as `array (array string)` (§14.2): for large files, since the collector follows a node of up to 32 rows, not a cell for each field (262,144 rows: a quarter less memory, 40% less of the collector's time) |
| `rows_to_csv Rows`, `rows_to_csv_with Delim Rows` | the text of rows (functions); a field is quoted when it must be; every row ends with a newline |
| `csv_records Rows Recs` | the first row names the fields: each other row becomes a list of `pr Name Value`; a missing field is `""` |
| `csv_pairs Header Row Pairs`, `csv_field Name Rec V` | one record; the field `Name` of a record |

```prolog
read_csv_with ";" "latin1" "clues.csv" Rows, csv_records Rows Recs,
forall (member R Recs) (csv_field "NOM_LOC" R N, print N, nl)
```

A quoted field that is not closed fails, and `io_error` names the line.

### 14.7 Explanations

`explain G P` (module `proofs`) proves the goal `G`, with the same solutions in the same
order, and gives the proof of each as a term `P`:

```prolog
module tort.
accumulate proofs.

type damaged, excused  string -> string -> o.
type liable            string -> o.
damaged "ann" "fence".
damaged "bob" "car".
excused "bob" "car".
liable X :- damaged X Thing, not (excused X Thing).

main :- explain (liable "ann") P, print_proof P.
```

```
liable "ann"                              tort.edoxa:9
  damaged "ann" "fence"                   tort.edoxa:6  (fact)
  not (excused "ann" "fence")             no proof was found
```

```prolog
kind proof ::= step call string (list proof)   -- goal, "file:line" of the clause, its proofs
             | fact call string                -- a clause without a body
             | given call                      -- not looked into
             | assumed call string (list proof) -- by a clause of D, in D => G at that line
             | known call (list piece)         -- left out by cut_proof: the reader knows it
             | absent call                     -- not G: no proof of G was found
             | reason (list piece) proof.      -- a clause with because
```

- `G` must be a call of a predicate, written out: `explain (liable X) P`. A goal in a
  variable, or one of several parts, is an error of compilation; give it a predicate.
- A `call` is a goal as it was proved. A program can print it (`term_to_string`), compare
  it and ask for its name (`call_name`), but not take it apart.
- The proof of a condition has the branch that was taken, and before it the proof of the
  condition, or `absent` where `else` was taken. `once G` has the proof of `G`.
- A clause may end in a **reason**, which is printed in place of its goal:

  ```prolog
  liable X :- damaged X T, not (excused X T)
      because "Art. 1910: %s damaged the %s without an excuse" [X, T].
  damaged "ann" "fence" because "the police report 12/3".
  ```

  ```
  Art. 1910: ann damaged the fence without an excuse  tort.edoxa:9
    the police report 12/3                  tort.edoxa:6  (fact)
    not (excused "ann" "fence")             no proof was found
  ```

  Each `%s` stands for an argument, of any type, and `%%` for a percent sign. The arguments
  can use the variables of the clause and call functions (if one fails, the step has no
  reason). The compiler checks their number. `because` changes nothing else in the
  clause, costs nothing without `explain`, and is an ordinary name elsewhere. A
  function has no reasons.
- Equations, functions, and what `builtin` declares (comparisons, `print`) are left out.
- A predicate that calls a **closure** shows the proof of what it called: in
  `every (X\ likes X "tea") L` that of each `likes`. This holds for abstractions, for
  predicates with some arguments given (`every (likes "bob") L`) and for closures passed on
  as arguments, but not for one taken out of a term. `map`, `filter`, `foldl` and `some` of
  `lists` give the proofs for all elements below one step.
- In **`D => G`** a goal proved by a clause of `D` is `assumed`, with the proofs of the
  body of that clause. The proof of `D => G` is that of `G`.
- **`kelsen` and `agents`** are looked into where a question is answered (`valid`,
  `prevailing`, `is_forbidden`, `complies`, `stands_against`, `true_in`, `plan`, ...). Their
  steps are sentences, and only name what matters; their helpers are left out:

  ```
  the norm occupancy prevails for court: no norm above it defeats it
    the norm occupancy applies to court
      the norm occupancy is valid
        occupancy derives its validity from a basic norm: ["constitution", "reception", "occupancy"]
      lit possession (-1.0) is known to hold
        possession has the certainty -1.0, and -1.0 is asked for
  ```

  A module of the library names these predicates with `explain valid, prevailing.`;
  the modules of a program are always looked into, and need no such line.
- `given` stands for goals whose clauses are not looked into: the rest of the
  library, `extern`, `solutions` and `findall`, processes and messages, `pi`, and closures
  out of a term.
- `absent` is a statement about the search and the clauses of the program. It does not
  say that the goal is false in the world.

| Predicate | |
|---|---|
| `print_proof P`, `proof_to_string P` | the proof as an indented text |
| `proof_leaves P Ls` | what it rests on: its `fact`, `assumed`, `given` and `absent` parts, in order |
| `reason_text Pieces` | the text of a `reason` |
| `proof_uses P Name` | the predicate `Name` proves a part of it |

**Why not.** `explain_not G R` succeeds if `G` has no solution, and `R` says why:

```prolog
explain_not (liable "bob") R, print_refusal R
```

```
liable "bob"                              (not proved)
  not (excused "bob" "car")               tort.edoxa:9  (fails, for it holds:)
    excused "bob" "car"                   tort.edoxa:8  (fact)
```

For each clause that matches a goal, `R` has the first goal of the body that cannot be proved,
with the values that the goals before it gave: once for each way to prove those (up to
5, then `others`). A goal that calls a predicate of the program is explained in turn; for
`not G`, the proof of `G` is the reason. A clause with `because` shows its text after `not:`.

```prolog
kind refusal ::= unproved call (list attempt)  -- why each clause that matches does not prove it
               | fails call                    -- a comparison, an equation, the library, C, a closure
               | refuted call (list proof)     -- not G, but G has these proofs
               | contrary (list proof)         -- the same in a clause of the library
               | deeper call                   -- below the depth asked for
               | untold.                       -- a helper of the library fails
kind attempt ::= attempt string (list piece) refusal   -- "file:line" of the clause, its reason
               | others.
```

| Predicate | |
|---|---|
| `explain_not G R` | why `G` fails, down to 5 goals below `G`; fails if `G` has a solution |
| `explain_not_to N G R` | the same, down to `N` goals |
| `print_refusal R`, `refusal_to_string R` | as an indented text |

- `G` is written out, as for `explain`, and `kelsen` and `agents` are looked into likewise.
- The search for the reason proves goals of `G` again: what they print or write happens
  again, and it takes longer than `G` itself, the more so the deeper it goes.
- That a goal fails says that the program has no proof of it, not that it is false.
- What a closure does is not looked into: `every P L` fails at `call P X`.

**Answering *why?*** The module `why` serves questions on a channel. The program says
which questions there are and how each is answered:

```prolog
accumulate why.
kind question ::= liable_is string | pays_is string.
type answers  question -> answer -> o.
answers (liable_is X) (since P)     :- explain (liable X) P.
answers (liable_is X) (since_not R) :- explain_not (liable X) R.
answers (pays_is X) (since P)       :- explain (pays X) P.

... serve_why answers c, c ! why "cem" (pays_is "ann") Reply, Reply ? since P, print_proof P ...
```

What somebody has been told is remembered by name, and a later answer leaves it out. Once cem
has asked about `liable_is "ann"`, `pays_is "ann"` is answered with:

```
pays "ann"                                tort.edoxa:13
  Art. 1910: ann damaged the fence without an excuse  (known)
  not (insured "ann" "liability")         no proof was found
```

| Message, predicate | |
|---|---|
| `why From Q Reply` | the answer: `since P`, `since_not R`, or `no_answer` if `answers` fails |
| `why_in_full From Q Reply` | the same, with nothing left out |
| `tell_why From P Reply` | cut the proof `P` for `From`; for the handler of an agent, which explains its own state |
| `already_knows From Cs` | `From` knows the goals `Cs` |
| `call_of G C` | `C` is the goal `G`, written out, as it stands in a proof; `G` is not proved |
| `cut_proof Cs P Q` | without a server: `Q` is `P` with `known` for each step whose goal matches one of `Cs`, where a variable stands for anything |
| `proof_goals P Cs` | the goals that `P` proves, without those that rest on an assumption |
| `proof_account P A`, `print_account A` | a proof in words (`account Goal Note Parts`), which `send_term` can send to another program, as it cannot a goal |
| `settled P`, `settled_refusal R` | with a constant (`'_1'`) for each variable without a value: a message must have none. The server does this |

- The goal that was asked about is never cut, nor are assumptions and `absent`.
- The server does not know if the state it once explained has changed: use `why_in_full` then.
- What is told about a goal that fails (`since_not`) is neither cut nor remembered.

A program pays only for what it explains: the compiler makes a second version of the
predicates that an `explain` reaches, and the others stay as they are. A proof is as
large as the computation. In the worst case, a recursion that only counts, making
the proof took 2 to 4 times as long as the goal alone, and about 250 bytes a step.

### 14.8 Rules as data

The module `meta` gives a program its own clauses as terms:

```prolog
accumulate lists, meta.

rules_of (liable _) Rs, print_rules Rs
```

```
liable A :- damaged A B, not (excused A B) because "Art. 1910: " A " damaged the " B.
```

```prolog
kind clause ::= rule string (list tm) body string (list tm)     -- name, arguments, body, "file:line", because
              | equation string (list tm) tm body string.       -- of a function: name, arguments, value, body, place
kind body ::= atom string (list tm) | value tm string (list tm) | apply tm (list tm) | same tm tm
            | both (list body) | either (list body) | cond body body body | neg body
            | under (list assumption) body | unread string.
kind tm ::= num int | dec real | txt string | app string (list tm) | pred string (list tm)
          | opaque string | var string.
```

A term of any type has the kind `tm`, so rules about different types can stand in one list; the
types are not checked there. A variable of a rule is a variable of Edoxa, new in each use of
`rules_of`. A clause is as the compiler has it after its first steps:
`F is twice A + 1` is `D = twice A, F = D + 1`, and an abstraction is a predicate of its own,
such as `adults__lambda1`.

| Predicate | |
|---|---|
| `rules_of (p _) Rs` | the clauses of `p`, which is written out with its arguments; not their values, only which predicate it is, matters |
| `theory_of (p _) Rs` | those and the clauses of all that they call, in the library too |
| `prove Rs B` | the solutions of the body `B` by the rules `Rs`, in the order of Edoxa |
| `derive Rs B Ds`, `print_derivation Ds` | the same, with how it was proved |
| `to_tm X`, `from_tm T X` | a value as a `tm`, and back; `from_tm` fails if `T` is not of the type expected of `X`, or has variables |
| `compare_rules Old New Gone Added` | the rules that only `Old` has, and those that only `New` has |
| `same_rule R S` | the same but for the names of variables and the place |
| `rule_name R`, `rule_place R`, `calls_in B Ns` | parts of a rule |
| `rule_to_string R`, `print_rules Rs`, `body_to_string B` | as text |

`examples/metaprogramming.edoxa` is a short tour: it reads a rule, changes it, runs both versions
and has a small interpreter of its own.

Rules can be changed before they are used, for instance to ask what a reform would do:

```prolog
type without_excuse  clause -> clause -> o.
without_excuse (rule N Xs (both [G, neg _]) Pl Why) (rule N Xs G Pl Why).

theory_of (liable _) Rs,
filter (R\ rule_name R = "liable") Rs Old, exclude (R\ rule_name R = "liable") Rs Others,
map without_excuse Old New, append New Others Reform,
prove Reform (atom "liable" [txt "bob"])
```

- The program itself does not change: `prove` interprets the rules it is given. It is
  slower than compiled code.
- `prove` knows the comparisons, arithmetic, `^`, `size`, `abs`, `int_to_string`, `int_to_real`, `term_to_string`,
  `findall`, `solutions`, `print` and `nl`. For any other name without a rule, and for processes and
  `pi` (`unread`), the program stops with an error, so that a gap does not pass for a "no".
- Two modules that declare the same name, with as many arguments, have it with the module in
  front (`kelsen.step`). Clauses assumed with `=>` when `rules_of` runs are not in the list.
- A reason that calls functions is left out.

### 14.9 Checks: goals that the compiler runs

```prolog
check "every shop has a keeper" :- not (shop S, not (keeps _ S)).

never "the norms %s and %s are opposed, and neither precedes the other" [I, J] :-
    town O, antinomy O "ann" [belief open_day 1.0, belief holiday 1.0] I J.
```

```
town.edoxa:8: error: check failed: every shop has a keeper
town.edoxa:10: error: the norms rest and trade are opposed, and neither precedes the other
```

| Item | An error of compilation |
|---|---|
| `check "text" :- G.` | if `G` has no solution |
| `never "text" [X, ...] :- G.` | for each solution of `G`; `%s` in the text stands for a term, as in `because`. The first 10 solutions are shown |

A check can use the facts and rules of the program and most of the library: norms (`antinomy`,
`coherent`), the rules themselves (`rules_of`, §14.8), proofs, JSON. `examples/compile_checks.edoxa`
shows each. It tells about the values that the goal tries, such as the situations it is given, not
about all that could occur.

- The checks of all modules of the program run, but not those of the library, whenever it is compiled,
  also with `--check`, as the editor does on opening and saving a file. `--no-checks` leaves them out.
- A goal may only compute. What prints, reads files, uses the network, the clock or random numbers, starts
  programs or calls C code (`extern c`, `extern cpp`) is refused, also if it is only reached by way of other predicates.
- An error in a goal, or more than 10 seconds for all checks (`--check-seconds`), is an error at the check
  and ends the checks.
- The checks are compiled as a program of their own, so the program itself does not grow. This takes
  about 0.2 seconds more for a small program, and nothing if it has no checks.
- In a module that declares a predicate `check` or `never` itself, these are clauses of the predicate.

### 14.10 Test data: values of any kind

```prolog
accumulate lists, json, samples.

never "%s is lost in JSON" [X] :- samples 300 Xs, member X Xs, not (back_and_forth X).
```

| Goal (module `samples`) | Meaning |
|---|---|
| `samples N Xs` | `N` different values, the smallest first; all of them if the type has fewer |
| `random_samples Seed N Xs` | `N` values made at random from the number `Seed`: larger ones, extreme numbers, and texts with quotes, line ends and letters outside ASCII. A value can come twice |
| `counterexample P X` | `X` is a value for which `P` fails, the first of `samples 200`, or else of 200 random ones; fails if there is none |

The type of the list says which values: `int`, `real`, `string` and kinds with constructors. It must be known
where the goal is written, as for `send_term` (§14.4); a predicate for any type passes a `typerep A` on.
The size of a value is the number of its constructors, plus the size of its numbers and texts (0, then 1 and -1, ...).
The same goal gives the same values on every computer, so it can be used in a check (§14.9). Values that pass are no proof
that all do.

### 14.11 Macros

A macro says what a piece of program stands for. It is replaced before names and types are looked at.

```prolog
macro unless C G = (if C then true else G).          -- a goal, a term or a type

macro facts P [] { }                                 -- declarations and clauses
macro facts P [X | Xs] {
    P X.
    facts P Xs.
}

type prime  int -> o.
facts prime [2, 3, 5, 7].
```

- **Patterns.** Macros of one name are tried in the order of the text, and the first whose pattern fits is used. In a
  pattern a variable stands for any part, a second time for the same part, and a name, number or text for itself. A
  phrase must start with a name or a variable: `Who owes What within Days` fits `ann owes money within 10`. Its words must
  not be operators.
- **Operators.** If a pattern starts with a variable or a bracket, the name after it is an infix operator from there on, and in
  the modules that accumulate the module: `macro A unless C = (if C then true else A).` Its priority is 950, between `not` (900) and
  `=>` (960), without chaining. `macro infixl 500 A plus B = A + B.` gives another; `infix`, `infixl` and `infixr` are `xfx`, `yfx` and
  `xfy`, and the numbers go from 1 to 1149. An operand of several words in the pattern is in parentheses. Operators of the language
  and words of `agent`, `system` and `model` blocks cannot be declared again.
- **Two forms.** `macro p ... = term.` can be used wherever a term, goal, clause or type can. `macro p ... { ... }` stands for
  items: `kind`, `type`, clauses, checks, blocks such as `agent`, and uses of macros. Its use is an item too.
- **Blocks.** `contract sale { a. b. }` is the same as `contract sale [a, b].`: a block is the last argument, as a list.
- **Names.** In a body, `Name ## "_duties"` is one name made of two parts (names, texts, numbers), and `#Name` is the text of
  `Name`.
- **Variables.** The variables of a body that are not in the pattern are new in each use, and its bound names do not
  capture those of an argument. An argument is a term, not text, so `twice (1 + 2)` needs no parentheses in the body.
- **Arguments** are seen as they are written. If no pattern fits, macros in them are replaced first.
- **Repetition** is by recursion over a list. A macro that does not end is an error.
- **The names of a body** belong to the module of the macro. They are looked up there first, private ones too, and
  only then where the macro is used:

  ```prolog
  module near.
  private type hidden  int -> o.
  hidden 1.
  macro each_hidden G = forall (hidden X) (G X).
  ```

  In a module that accumulates `near`, `each_hidden (Y\ Y < 3)` works, although `hidden` is not known there, and it means
  the same if that module has a `hidden` of its own. The arguments are the user's: a `hidden` in them is the one of
  the user. A name that the module of the macro does not have, such as a predicate that the user is asked to
  define, is the one that is known where the macro is used.
- `private macro` is for the module and for the bodies of its other macros. Others can have a macro, an operator
  or a predicate of the same name.
- A macro is known from its definition on, and in the modules that accumulate its module, unless it is private. Its name cannot be that of a
  predicate, function or kind of the module.
- Macros only rewrite: they do not compute. Use the predicates of the program for that.

`edoxac file.edoxa --check --expand` prints what each use of a macro for items makes. `examples/contracts.edoxa` defines a
notation for contracts, which `examples/sale.edoxa` uses:

```prolog
contract sale {
    seller owes delivery within 10.
    buyer owes payment within 30.
}
```

An error in what a macro makes is reported at the line of its use, with the place of the macro. A predicate is often enough,
and simpler for readers: a macro is for what a predicate cannot do, such as making declarations.

### 14.12 Constraints

`X + Y =< 10` as a goal needs the values of `X` and `Y`. With `accumulate constraints`,
`constrain` says it of variables that have none yet:

```prolog
main :- constrain (X >= 1, Y >= 1, X + 2 * Y =< 6, X \= Y), label [X, Y],
        print (pr X Y), nl.
```

Each variable has a domain, the values that it can still have. A constraint takes
away those that it rules out, at once and whenever a domain changes; a variable
with one value left gets it, and with none left the goal fails. Backtracking
restores the domains. Unification takes part: after `constrain (Y = X + 1)`, `X = 4`
makes `Y` 5.

| Goal | Meaning |
|---|---|
| `constrain (C1, C2, ...)` | comparisons (`=` `\=` `<` `>` `=<` `>=`) of `int` expressions with `+` `-` `*` `abs` `min` `max`; another function in them is evaluated first |
| `domain Xs Lo Hi` | each of `Xs` is one of `Lo`, ..., `Hi` |
| `all_different Xs` | no two are equal |
| `cumulative Starts Durations Uses Limit` | tasks that run at the same time use at most `Limit` together: beds, nurses, vehicles. Durations, uses and the limit are known numbers |
| `label Xs` | give `Xs` values, in every way that the constraints allow |
| `minimize P C S`, `maximize P C S` | a solution `P C S` with the least (greatest) `C`; `P` must give `C` a value |
| `bounds X Lo Hi` | the least and the greatest value that `X` can still have; fails if one is missing |
| `variables N Xs` | a list of `N` new variables |

```prolog
-- four treatments that need nurses, of whom there are three
clinic End Ss :-
    Ss = [A, B, C, D], domain Ss 0 20,
    cumulative Ss [3, 4, 2, 2] [2, 1, 2, 1] 3,
    constrain (D >= A + 3, End = max (max (A + 3) (B + 4)) (max (C + 2) (D + 2))),
    label (End :: Ss).

main :- minimize clinic End Plan, print End, print Plan, nl.      -- 6[0, 0, 3, 4]
```

- **Success is not yet a solution.** The constraints may be impossible together
  without this being found; `label` finds out. So a condition (`not`, `->`), a
  solution of `findall` or the end of the program that depends on a constraint
  whose variables have no value is an error, which shows the constraint.
- `label` needs a least and a greatest value for each variable. It takes the
  variable with the fewest values first, and its least value first.
- Constraints compute exactly and do not wrap around; a number beyond 2^62 is an
  error.
- The constraints are written in the call: `constrain G` with a variable `G` is an
  error of compilation. For more of them, call `constrain` several times, for
  example in a recursive predicate.
- Only `int`. There are no constraints over `real`, nor "either ... or" as a
  constraint: write two clauses, or `;`.
- After `label` in a loop that never backtracks, old domains stay in memory. Put
  each search in a `findall`, or in a process of its own.

### 14.13 Integers of any size

`accumulate integers` gives the type `integer`, whose numbers have as many digits as they
need. `int` stays the type for counting and is much faster.

```edoxa
accumulate integers.

func fact  int -> integer.
fact N = (if N =< 1 then 1 else big N * fact (N - 1)).

main :- print (fact 30), nl.      -- 265252859812191058636308480000000
```

Until the end of 2026 the type was called `bigint` and the module `bigints`. Both names still work: `bigint` is an abbreviation of `integer`, and `bigints` accumulates `integers`. Messages always say `integer`.

| Name | Meaning |
|---|---|
| `5`, `-123456789012345678901234567890` | where an `integer` is expected, a number of any length (§13.11) |
| `big N` | the `int` N as an `integer`; needed where nothing says that an `integer` is meant, as in `X = big 5` |
| `string_to_big S B` | fails if S is not a number |
| `big_to_int B N` | fails if B does not fit an `int` |
| `big_to_string B`, `big_to_real B` | the digits; the nearest `real`, an error if B is too large for one |
| `+` `-` `*` `div` `mod` `~` `abs` `min` `max`, `<` `>` `=<` `>=` | as for `int`: `div` cuts off the fraction, `mod` has the sign of the divisor |
| `B ^ N` | a power; N is an `int`, not negative. |
| `gcd A B` | the greatest common divisor |
| `shift B K` | B * 2^K, for an `int` K; rounded down if K < 0, also below 0: `shift (~ (big 5)) (~ 1)` is -3 |
| `bit_length B` | the number of binary digits of `abs B`; 0 for 0 |
| `isqrt B` | the whole part of the square root |

- Equal numbers are equal terms, so `=`, maps, `solutions` and channels work, and the
  standard order is that of the numbers.
- `print` shows the digits. For `printf`, use `%s` with `s (big_to_string B)`.
- `to_json` and the other predicates that need the constructors of a type refuse `integer`:
  send the string.
- A number has at most 2^31 bits.

### 14.14 Fractions

`accumulate rationals` gives the type `rational`: fractions of two `integer` (§14.13, which
it accumulates too), computed exactly and always in lowest terms.

```edoxa
accumulate rationals.

main :- X = ratio 1 3 + 1 / 6, print X, nl.          -- 1/2
```

| Name | Meaning |
|---|---|
| `3`, `0.25`, `-2.5e-3` | where a `rational` is expected, exactly the number that is written: `0.1` is 1/10 (§13.11) |
| `ratio N D` | N / D, of two `int` or two `integer`; an error if D is 0 |
| `numerator R`, `denominator R` | of the lowest terms, as `integer`; the denominator is positive |
| `+` `-` `*` `/` `~` `abs` `min` `max`, `<` `>` `=<` `>=` | exact |
| `R ^ N` | a power; the `int` N may be negative |
| `floor` `ceiling` `truncate` `round` | whole numbers, as `integer`; `round` takes halves away from zero |
| `string_to_rational S R` | reads `3/4`, `-1.25` and `5`; fails for another text |
| `rational_to_string R` | `3/4`, or `5` for a whole number, as `print` shows it |
| `rational_to_decimal R N` | a text with N decimal places, halves rounded away from zero |
| `real_to_rational X` | exactly the value of the `real`: for `0.1` not 1/10 but 3602879701896397/36028797018963968 |
| `rational_to_real R` | the nearest `real`; an error if R is too large for one |
| `continued_fraction R` | its terms, a list of `integer`; the last one is not 1, but for the number 1 |
| `from_continued_fraction L R` | the inverse; fails for `[]`, and if a term after the first is not positive |

- Equal numbers are equal terms, so `=`, maps and channels work; the standard order, and so
  `solutions` and the keys of a map, is that of the numbers.
- In `X + 1` the 1 is a `rational` because X is one, and `approximate G (1 / (10 ^ 40))` gets a `rational`. Where nothing says so, write `ratio 1 3`: in
  `X = 1 / 3` it is an error. An `int` in a variable is not turned into a `rational` by itself: write `X + ratio N 1`, not `X + N`.
- The numbers above and below the line can grow with every operation: for exact results, not for
  long numerical work.
- `examples/land_survey.edoxa` shows where they matter: on which side of a line a point is, whether it is in a parcel, and by how much two parcels overlap. `examples/money.edoxa` splits payments and pays back a loan so that every cent is accounted for, and `examples/elections.edoxa` divides seats between parties and tells where lots must be drawn.

### 14.15 Real numbers without rounding

`accumulate exact_reals` gives the type `exact`. A number is a continued fraction whose terms
are computed when they are asked for, and `+` `-` `*` `/` work on the terms (Gosper's arithmetic).
So an expression has no precision of its own: the request for its value says how exact it must be.

```edoxa
accumulate exact_reals.

main :-
    X = exact_sqrt 2 + exact_sqrt 6,
    print (exact_to_decimal X 30), nl,          -- 3.863703305156273146998972798916
    print (exact_terms X 6 100), nl.            -- [3, 1, 6, 2, 1, 30]
```

| Name | Meaning |
|---|---|
| `4`, `0.1` | where an `exact` is expected, exactly the number that is written (§13.11) |
| `exact N`, `exact_ratio R` | an `int`; a `rational` (§14.14) |
| `exact_sqrt R` | the square root of a `rational`; an error if R is negative |
| `exact_pi`, `exact_e` | the constants |
| `exact_arctan R`, `exact_exp R` | the arc tangent, in radians, and the power of e, of a `rational` |
| `exact_log R` | the natural logarithm of a `rational`; an error if R is not above 0 |
| `+` `-` `*` `/` `~` | exact |
| `exact_to_decimal X N` | a text with N decimal places, wrong by less than one unit of the last |
| `enclose X Eps Limit` | `between Lo Hi`: X is in this interval, whose width is at most Eps; wider if Limit steps were not enough, or `unknown` |
| `compare_within X Y Eps` | `less` or `greater`, which is certain; `near`: they differ by at most Eps, and may be equal; `undecided` |
| `exact_terms X N Limit` | the first N terms, fewer if they end or Limit steps do not tell them |

- **`print` shows an interval as a number and its error**: `between Lo Hi` as `1.41421356 +- 5e-9`, or `1.5 +- 0.5` for the numbers
  from 1 to 2. The error is one digit at the last place shown. It is rounded up, so that the number is always inside of what is
  shown. An interval of one number is this number, exactly: `5`, `3/8`. So `+-` tells that a number is known only so far. The same
  holds for `term_to_string` and `%s`; the bounds themselves are in the term, `R = between Lo Hi`.
- **Equality cannot be decided**, so there are no `<` and `>=`, and `=` between two such numbers is an
  error (§13.10): use `compare_within`.
- **How two numbers are compared.** Each step that is read can only narrow the interval in which a
  number lies, and two numbers are in order as soon as their intervals no longer overlap. If the
  numbers are equal that never happens, so `compare_within` stops at a width of Eps and says
  `near`. To compare the terms instead (at the first difference the smaller term is the smaller
  number, or the larger one if an odd number of terms come before it) is not enough:
  sqrt 2 * sqrt 2 never gives a first term, but its interval soon lies below 3.
  With `P = exact_sqrt 2 * exact_sqrt 2`, `compare_within P 3 0.001` is `less` and `compare_within P 2 0.001` is `near`.
- Some terms can never be told: no part of sqrt 2 tells whether sqrt 2 * sqrt 2 begins with 1 or
  2. `exact_terms` gives `[]` for it, but `enclose` and `exact_to_decimal` work, also for what is computed from it.
- A division by a number that is zero, or seems to be, gives `unknown`, and an error in
  `exact_to_decimal`.
- The functions take a `rational`, not an `exact`: there is no `exact_log exact_pi`.
- The functions are fastest for arguments near 0, for the logarithm near 1, and slowest for an
  arc tangent near 1. A hundred places take a fraction of a second, but a thousand places of the arc
  tangent of 101/100 take more than 15 seconds.
- A number does not keep its terms: each request computes them again, and so does each place where
  a number is used twice. A thousand decimal places of sqrt 2 + sqrt 6 take about a second.

### 14.16 LRT: programs on real numbers

`accumulate lrt` gives the constructs of LRT, a language for exact real numbers (Marcial-Romero and Escardó, 2007).
The rest of that language is in Edoxa already. A number of the type `unit` lies in [-1, 1], and a program says
more and more exactly where.

```
P ::= ... | cons [a, b] P | tail [a, b] P | rtest l, r P        -- in the papers
goal ::= ... | cons [A, B] P X | X = tail [A, B] Y | rtest L R X S   -- in Edoxa
```

```edoxa
accumulate lrt.

type one  unit -> o.
one X :- cons [ratio 0 1, ratio 1 1] one X.          -- in the upper half of the upper half of ...

main :-
    evaluate one (ratio 1 1000) = between Lo Hi, print Hi, nl,                             -- 1
    evaluate (average (unit_ratio (ratio 1 11)) (unit_ratio (ratio 2 13))) (ratio 1 1000) = R, print R, nl.
```

| Name | Meaning |
|---|---|
| `unit_ratio Q`, `unit_exact X` | a `rational`, an `exact` (§14.15) in [-1, 1]; `unit_exact` only inside of `evaluate` |
| `cons [A, B] P X` | X is the number that P gives, moved from [-1, 1] to [A, B]: A for -1, B for 1. P is a predicate of one `unit` |
| `tail [A, B] X` | the inverse; -1 for a number below A, 1 for one above B |
| `rtest L R X S` | S is `left` if X < R, and `right` if X > L, where L < R. Between them both are solutions |
| `evaluate P Eps` | `between Lo Hi`: a number that P gives is in this interval, whose width is at most Eps; or `unknown` |
| `average X Y Z` | Z is (X + Y) / 2, written with the constructs above |
| `negate X` | -X |
| `product X Y Z` | Z is X * Y |
| `quotient X Y Z` | Z is X / (4 Y), for Y in [1/4, 1] |
| `limit P X` | X lies in all intervals [A, B] that `P 0 A B`, `P 1 A B`, ... give. Each must lie in the one before, and they must become as small as one likes |

- **A program needs no base case.** `cons` runs P only when more than [A, B] is asked for. `evaluate`
  allows 16 `cons`, one inside the other, then 32 and so on; after 4,096 it answers `unknown`.
- **Too little known is not false.** If `rtest` cannot tell, the `cons` around it ends with the interval [A, B], also
  if the test stands in a `not` or a condition. So `cons` runs P as a process: P cannot bind variables
  outside, and gives one solution. It may be run several times, and must not print or send.
- Use the answer of `rtest` as it comes. That it does not give `left` does not prove that X >= R: between the bounds it may
  find only `right`. So `not (rtest L R X left)` proves nothing.
- `=` between two of these numbers is an error (§13.10).
- `limit` reports an interval that certainly does not lie in the one before. That they do not become small it cannot
  see: the answer is then `unknown`.

**The whole line.** A number of the type `line` is M * 2^E, with M a `unit` and E an `int`. It has `+`, `-`, `*`, `/` and `~`;
all of them, and `line_exact`, are for the inside of `evaluate_line`.

```edoxa
func f  line -> line.
f X = line_ratio (ratio 4 1) * X * (line_ratio (ratio 1 1) - X).

main :- evaluate_line (y\ y = f (f (line_ratio (ratio 43 64)))) (ratio 1 1000000) = R, print R, nl.      -- 0.416805...
```

| Name | Meaning |
|---|---|
| `line_ratio Q`, `line_exact X`, `line_of M E` | a `rational`, an `exact`, the number M * 2^E |
| `evaluate_line P Eps`, `line_rtest L R X S`, `line_limit P X` | as `evaluate`, `rtest` and `limit` |

- Division by a number that is 0 is an error if that is certain, as for `line_ratio (ratio 0 1)`; for `X - X` the answer
  is `unknown`, after a long time.
- The operations are those of D. Plume's calculator (*A calculator for exact real number computation*, Edinburgh, 1998), with
  intervals in place of digits. They show how such programs are written, and are slow: the time for a product grows
  with the square of the number of bits or faster. For results use `precise` (§14.17) or `exact` (§14.15).

### 14.17 Real numbers for computing

`accumulate precise_reals` gives the type `precise`: an interval that holds the number, computed at once and rounded
outwards. `approximate` runs a whole computation with 64 bits. If they do not suffice, it runs it again
with more: as many as the width of the interval shows to be missing, or, if the run had to stop at a comparison or
at a number that is hardly known, as many as a trial run shows to be needed, or else twice as many.

```edoxa
accumulate precise_reals.

type orbit  int -> precise -> precise -> o.
orbit N X R :- ( N = 0 -> R = X ; orbit (N - 1) (4 * X * (1 - X)) R ).

main :-
    print (approximate (x\ orbit 60 (43 / 64) x) (ratio 1 1000000)), nl,  -- 0.31544513 +- 7e-8; with real it is 0.75715
    print (precise_to_decimal (x\ x = sqrt 2) 30), nl.                    -- 1.414213562373095048801688724210
```

| Name | Meaning |
|---|---|
| `4`, `0.1`, `-2.5e-3` | where a `precise` is expected, exactly the number that is written: `0.1` is 1/10 (§13.11) |
| `precise N`, `precise_ratio Q`, `from_exact X` | an `int`, a `rational`, an `exact` (§14.15) |
| `+` `-` `*` `/` `~` `abs` `min` `max` | `/` by a number that is certainly 0 is an error |
| `sqrt X` | an error if X is certainly negative; close to 0, a negative X counts as 0 |
| `exp X`, `log X` | e^X and the natural logarithm. `log` of a number that is certainly not positive is an error, and so is `exp` of one beyond 2^61 or -2^61. X^Y is `exp (Y * log X)` |
| `sin X`, `cos X` | of an angle in radians, of any size |
| `arctan X`, `precise_pi` | the angle between -π/2 and π/2 whose tangent is X; π |
| `limit F` | the number x with abs (F n - x) =< 2^-n for all n >= 0; F is a function from `int` to `precise` |
| `approximate G Eps` | `between Lo Hi`: a number for which G holds is in this interval, whose width is at most Eps; `unknown` if 2^20 bits do not suffice. G is a predicate of one `precise`. Fails if G is false. `print` shows the interval as `1.41421356 +- 5e-9` (§14.15) |
| `precise_to_decimal G N` | such a number as a text with N decimal places, wrong by less than one unit of the last one; an error if there is none |
| `below X Y` | true if X < Y, false if X >= Y |
| `rtest L R X S` | S is `left` if X < R, and `right` if X > L, where L < R. Between them both are right, and one or both are found |

- **All numbers are made inside of `approximate`**, also the constants: `approximate (x\ p 2 x) Eps`, not
  `approximate (p 2) Eps`: the first operation outside is an error.
- **The size of a number** is limited, to about 2^(2^62), and as close to 0. Beyond that the program stops with the error
  "precise: the number is too large or too close to 0".
- **Too few bits is not false.** If `below` or `rtest` cannot tell, the run stops as a whole, also in a `not` or a
  condition, and starts again. So G is run several times, and it cannot bind variables outside.
- **G must only compute.** The compiler refuses a goal that reaches input or output, the clock or random numbers, or that uses a channel
  from outside, and names the way there; also if G is passed on by predicates of your own. Processes and channels made inside of G
  are allowed, and C code in `extern c` is taken at its word. Not seen are goals taken out of a data structure or a channel, and
  clauses that `=>` adds outside of G. The same holds for `evaluate` and `evaluate_line` (§14.16).

  ```
  court.edoxa:12: error: approximate runs its goal several times, so the goal must only compute;
  it reaches step, print, which does more than compute
  ```
- **`below` on equal numbers** never ends well, unless both are known exactly, as 1/2 and `precise 3` are: the
  answer is `unknown`. Where it does not matter on which side a number close to a bound is put, use `rtest`: some number of bits
  always suffices for it. `not (rtest L R X left)` proves nothing, as in §14.16.
- `=` between two numbers is an error, and so is putting them in order with `sort` (§13.10). Use `below` or `rtest`. `x = 2` for
  an x without a value is allowed.
- `from_exact X` computes X again in each run and for each use: give the result a name if you use it twice. If X divides by a
  number that is 0 but not known to be, as in `exact 1 / (y * y - exact 2)` with `y = exact_sqrt (ratio 2 1)`, it does not end in
  any reasonable time. The same written with `precise` numbers gives `unknown` after some seconds.
- **You answer for the bound of `limit`.** It is not checked, and a wrong one gives a wrong interval. `limit` runs F as a process,
  with one n or a few, the first of them close to the number of bits. The number e, whose rest after 1/(n+2)! is below 2^-n:

  ```edoxa
  func e_to  int -> precise.
  e_to N = sum 1 (N + 2) 1 1.
  func sum  int -> int -> precise -> precise -> precise.
  sum I N T S = (if I > N then S else sum (I + 1) N (T / precise I) (S + T / precise I)).

  main :- approximate (x\ x = limit e_to) (ratio 1 10 ^ 50) = R, print R, nl.
  ```
- A number that is used twice is computed once, unlike an `exact`. 1,000 steps of the map above take 0.003 s, 3,000 take 0.02 s, 10,000 take 0.2 s.
  `examples/logistic.edoxa` compares it with `real`.

### 14.18 Buffers: numbers that are changed in place

An array (§14.2) is persistent: `set_array` makes a new version, and going back costs nothing. A loop
that changes millions of numbers wants a store instead. A buffer (module `buffers`) is a row of `int`s
in memory that `put` changes in place. It belongs to one goal:

```prolog
accumulate buffers.

type multiples  int -> int -> int -> buffer -> o.
multiples I P N B :- ( I < N -> put I 1 B, multiples (I + P) P N B ; true ).

type sift  int -> int -> buffer -> o.
sift P N B :-
    ( P * P < N -> ( at P B = 0 -> multiples (P * P) P N B ; true ), sift (P + 1) N B
    ; true ).

main :- with_buffer 1000 (b\ (sift 2 1000 b, X = at 997 b)), print X, nl.   -- 0: 997 is a prime
```

| Goal or function | Meaning |
|---|---|
| `with_buffer N (b\ G)` | `G`, with a new buffer `b` of `N` zeros. The abstraction is written in the call |
| `at I B` | the number at the place `I`, counted from 0 (a function) |
| `put I X B` | the place `I` holds `X` from now on |
| `buffer_size B` | `N` (a function) |
| `buffer_to_array B A` | `A` is an `array int` with the numbers of `B` |
| `array_to_buffer A I B` | the elements of `A` go to the places from `I` on |

The module `big_buffers` has two more, for programs that work on the digits of long integers:

| Goal or function | Meaning |
|---|---|
| `big_to_buffer Z K B` | `B` holds the digits of `Z` >= 0 to the base 2^K, the lowest first, then zeros; K is from 1 to 63. An error if they do not fit |
| `buffer_to_big K B` | the number with these digits (a function). They may be larger than the base: each is read as a number from 0 to 2^64 - 1 |

`tests/transform_test.edoxa` multiplies long integers with them, by a number theoretic transform.

A place that does not exist is an error, not a failure. `at` and `put` are compiled to a comparison with the
size and one load or store. `examples/sieve_buffer.edoxa` finds the primes below ten million in a tenth of a second.

**A goal that fails has changed nothing.** Going back does not undo a `put`. So the compiler refuses
a program in which this could be noticed:

- After a change, no goal may fail while the buffer is still in use. *Before* its first change, a predicate may test and fail.
- No change may follow a goal that may have several solutions, nor stand in a branch of `;`, or in one of several
  clauses that match the same call. Write `( C -> A ; B )`.
- No change may stand in `not`. It may stand in the condition of `->`, if nothing after it can fail there.

```
last.edoxa:7: error: >(X, 3) may fail after the change of the buffer B at line 6 (put(0, X, B))
  (a buffer keeps its changes when a goal fails, so no goal may fail after a change while the buffer is still in use)
```

The goal of `with_buffer` may itself fail at any time, as may all that follows it: the buffer is gone then, and
nobody sees it. So from outside `with_buffer` only computes, and can be used in checks and in `approximate`.
What *cannot fail* is told in §13.2. Three cases that it does not see: the call of a predicate value, so
no `map` after a change; `get_array` and `set_array`, which fail for a missing element; and a result that is given to a variable which
may have a value already. Take a new variable, and compare it after `with_buffer`.

**A buffer stays in its goal.** It can only be an argument of a predicate or function whose type says `buffer`
there. It cannot be in a list or another term, sent through a channel, printed, compared with `=`, returned by a function, used by goals side by side (`|`), by a
closure (a new process, `map`, `findall`) or by a clause of `=>`, and a predicate that takes one cannot be tabled. The
other way round is fine: a process may have a `with_buffer` of its own. `explain` shows the calls of `put` as steps; `explain_not` cannot look into a loop
that changes a buffer, and the program is refused.

### 14.19 Real numbers that can be kept

The type `creal` is a part of the language, as the processes are: a program that uses it needs no `accumulate`. A `precise` has a meaning only inside of `approximate`. A `creal` is the number itself, that is, how to
compute it: it can be made anywhere, put into a list or sent to a process, and asked for any number of digits later.

```edoxa
module kept.

type main  o.
main :-
    X = sqrt (creal 2) + exp (creal 1),                         -- only says how to compute it
    print (digits X 30), nl,                                    -- 4.132495390832140284161976195562
    print (digits (X * X - 0.1) 5), nl,                         -- 16.97752
    ( compare_within X 4.13 (ratio 1 1000) = greater -> print "above 4.13" ; print "not above, or too close" ), nl.
```

| Name | Meaning |
|---|---|
| `4`, `0.1`, `creal N`, `creal_ratio Q` | exactly the number that is written (§13.11), an `int`, a `rational` |
| `+` `-` `*` `/` `~` `abs` `min` `max` `sqrt` `exp` `log` `sin` `cos` `arctan`, `creal_pi` | as in §14.17; they compute nothing |
| `X ^ N` | a power; the `int` N may be negative, and `X ^ 0` is 1 whatever X is. For another exponent, and X > 0: `exp (Y * log X)` |
| `limit F` | the number x with abs (F n - x) =< 2^-n for all n >= 0; F is a function from `int` to `creal`. You answer for the bound |
| `number G` | the number for which G holds, a predicate of one `precise`, as in `approximate`: a whole loop as one number |
| `from_exact X` | an `exact` (§14.15) as a `creal` |
| `digits X N` | N decimal places as a text, wrong by less than one unit of the last one; an error if 2^20 bits do not suffice |
| `approximation X Eps` | `between Lo Hi`: X is in this interval, whose width is at most Eps; `unknown` if 2^20 bits do not suffice |
| `compare_within X Y Eps` | `less`, `greater`, `near` (no further apart than Eps, perhaps equal), or `undecided` if 2^20 bits do not suffice |
| `precise_of X` | X as a `precise`, inside of `approximate` |

- **No `accumulate`.** A module that uses one of the names `creal`, `creal_ratio`, `creal_pi`, `rcons`, `rtail`, `rtest`, `rlimit`, and sees no declaration of it, gets the library module `creals` with all names of this section and
  the literals. A module that declares the name itself, or accumulates one that does, keeps its own. Programs that use none of them pay nothing; the others take about half a second longer to compile. `accumulate creals` may still be written.
- **Every answer is true of the number**, but the interval may be narrower than asked for, if more is known from a request before.
- **A literal needs a type.** In `X * 2` the 2 is a `creal` because X is one. Where nothing says so, write `creal 2`: `sqrt (creal 2)`.
- **There is no `<`**, `=` between two numbers is an error, and so is sorting them (§13.10): for equal numbers no number of digits suffices. Use `compare_within`, or `surely_above`.
- **Constants with constants** are computed when the number is made, as long as numerator and denominator stay below 2^56: `creal 1 / 3 + 1 / 2` is the fraction 5/6, and is printed as that.
- **A number made only by `+ - * /`, `~` and `abs` knows its first 64 bits at once**, computed when it is made, in a few nanoseconds. So a test such as `rtest`, or a request for a few places, mostly starts no run. Making a number never stops and never reports an error:
  for `1 / creal 0` the error comes when somebody asks for the number.
- **`print` shows the formula** and computes nothing more: `print X` above writes `sqrt 2 + exp 1`, and 0.1 is shown as `1/10`. So do `term_to_string`, traces and error messages. A formula
  has at most 200 characters; what is too deep is shown as `...`, as in `4 * ... * (1 - ...)`. A number that is used twice is written twice. For the value use `digits` or `approximation`.
- **1/0 can be made**; the requests for it give `unknown`, `undecided` or an error. So does a divisor that is 0 without being known to be, as X - X.
- **A number that is used twice is computed once** in each run, also if the uses are far apart. When a request ends, only the numbers that were asked for keep
  their result: the same question again, or fewer digits, costs next to nothing.
- **Speed and memory.** The map of §14.17 takes 0.4 ms for 60 steps, 6 ms for 1,000 and 0.24 s for 10,000: 1.2 to 1.7 times as long as with `precise`. Each operation
  takes memory as long as the number is kept. For a loop of many millions of steps use `number`, which keeps only the result:

  ```edoxa
  type orbit  int -> precise -> precise -> o.
  orbit N X R :- ( N = 0 -> R = X ; orbit (N - 1) (precise 4 * X * (precise 1 - X)) R ).

  X = number (x\ orbit 1000 (precise_ratio (ratio 43 64)) x), print (digits X 7), nl          -- 0.5097670; needs precise_reals too
  ```
- **`number` and `limit` run G and F several times**, so these must only compute (§14.17). The compiler refuses others. If G has no solution, the request is an error.
- **Choices are made once.** If G uses `rtest`, several numbers may be right answers. The first run that decides a test settles which answers it offers, and all later runs offer the same ones, so
  `number G` is one number, however many digits are asked for. This holds for the tests in the process that runs G. It does not hold for tests in processes that G starts, nor for a G that goes by how narrow
  an `approximation` happened to be: such a number may change. In `limit F` the bound must hold for every answer that a test in F may give.

**The constructs of LRT**, the language for real numbers of Marcial-Romero and Escardó, work on `creal` too. With them a program gives a number bit by bit, and may call itself for the rest for ever:

```edoxa
func one  creal.
one = rcons [0, 1] one.                                 -- the number x with x = (x + 1) / 2

func average  creal -> creal -> creal.                  -- (X + Y) / 2, for X and Y in [-1, 1]
average X Y = rcons [(I + J - 4) / 4, (I + J) / 4]
                    (average (rtail (third I) X) (rtail (third J) Y)) :-
    I = third_of X, J = third_of Y.
func third_of  creal -> rational.                       -- 0: in [-1, 0]; 1: in [-1/2, 1/2]; 2: in [0, 1]
third_of X = ( if rtest (~ 1 / 2) 0 X then 0
               else ( if rtest 0 (1 / 2) X then 1 else 2 ) ).
func third  rational -> list rational.
third I = [(I - 2) / 2, I / 2].
```

| Name | Meaning |
|---|---|
| `rcons [A, B] M` | the number that is A where M is -1, B where M is 1, and in proportion between; M is cut off at -1 and 1. M is an expression that is computed later, if more than [A, B] is asked for. The bounds are `rational`, -1 =< A =< B =< 1 |
| `rcons [A, B] G X` | the same with a goal: X is A where the goal G gives -1, B where it gives 1, and in proportion between; what G gives is cut off at -1 and 1. The bounds are `rational`, -1 =< A =< B =< 1 |
| `rtail [A, B] X` | the inverse: -1 below A, 1 above B, in proportion between; A < B |
| `rtest L R X` | a condition, L < R. If it holds, X < R; if it does not, X > L. Between L and R either may come |
| `rtest L R X S` | the same with the answer: S is `left`, a right answer if X < R, or `right`, one if X > L; both, one after the other, if both are known to be right. L < R |
| `rlimit F` | `limit F` under its name in this family |
| `surely_above X D Tol` | it is proved that X > D; if it fails, X < D + Tol. D and Tol are `rational`, Tol > 0 |
| `surely_below X D Tol` | it is proved that X < D; if it fails, X > D - Tol |
| `angle X Y` | an angle of the point (X, Y), which must not be (0, 0), from the x axis: another `atan2` |

- **Only `rcons` waits.** All other arguments are computed where they stand, as everywhere in Edoxa. So `one = rcons [0, 1] one` is a number, but `x = rtail [0, 1] x` calls itself for ever, and so does a function that calls itself outside of an `rcons`.
  `M` must only compute (§14.17), and its variables must have their values where the `rcons` stands. A number is defined by itself through a function, as `one`: `X = rcons [0, 1] X` is an error when it runs.
- **Bounds that are written out are checked by the compiler**: an interval with A > B, or outside of [-1, 1], in `rcons`; also A = B in `rtail`; L >= R in `rtest`; A >= B in `cut` and `inverse`. `0.5`, `1 / 4`, `ratio 1 4` and `~ 1` are written out;
  a variable is not, and then it is an error when the program runs.
- **A condition is asked anew each time.** For X between L and R, `rtest L R X` may hold in one place and not in another. To use one answer twice, take the form with S.
- **`surely_above` is for what must not be wrong**, such as the distance to an obstacle: what is not proved fails. `surely_above X D Tol, ...` may fail though X > D, if X is less than `Tol` above D.
- **`angle` has no continuous formula all around**, so it tests where the point is, at once, and answers with one that is good there: from -120 to 120 degrees, or from 60 to 300. Where both are good, either may come; they differ by a full turn. For (0, 0) it does not
  answer, or reports an error.
- **No bit too many.** G runs only when more than [A, B] is asked for, and only once: its number is kept, with the choices of its tests. `rtest` asks for 1, 2, 3... bits until it can tell. So `loop X :- loop X.` in
  an `rcons` does no harm to a test that [A, B] decides.
  Nor to an `rtail` that cuts all of [A, B] off: `rtail [ratio 0 1, ratio 1 1] X` is -1 if X is between -1 and -1/2, whatever G does. The steps are whole bits: an interval a hair wider than 2^-n may be asked for the next bit.
- **Numbers of any size** may stand in them. `rtail [ratio 0 1, ratio 1 1] (X * X)` is 2 X² - 1 for X in [-1, 1].
- **Use the operations where there is one.** `average` above gives its result one bit after the other; `(X + Y) / 2` computes them all at once. The logistic map as `rtail [ratio 0 1, ratio 1 1] (X * X)` takes 1.0 to 1.6 times as long as
  `2 * X * X - 1`; with a product written in digits, 10 steps to 20 bits take 3.4 s instead of a few milliseconds.
- **A program that gives nothing never ends**, as `loop`; and one bit more than a program can give may be such a case.
- **An `rtest` outside of `number` and `rcons`** is an ordinary goal: it may answer otherwise when it is run again, if more is known of X by then.

**Numbers given by a cut**, after Marshall (A. Bauer, P. Taylor): a number is known if it can be tested.

```edoxa
cut [ratio 0 1, ratio 2 1] (p\ q\ s\ rtest (p * p) (q * q) (creal 2) s) X       -- the square root of 2
inverse [ratio 0 1, ratio 1 1] (x\ x - cos x) (creal 0) X                       -- x = cos x
```

| | |
|---|---|
| `cut [A, B] Side X` | the number X from A to B of which `Side P Q S` tells, for all rationals P < Q in there: `left` if X < Q, `right` if X > P, either if both hold. A < B are any `rational` |
| `inverse [A, B] F Y X` | the number X from A to B with F X = Y, for a continuous F that always rises there, or always falls. It needs no derivative |
| `rtest_between U V X S` | `rtest` for bounds that are `creal`, U < V |

- **`inverse` is fast**: it guesses, and tests its guess. 2^(1/3) to 3,000 places takes about as long as `exp (log 2 / 3)`. `cut` gains 0.7 bits with each test: 160 places take 0.6 s.
- **The caller answers for `Side`, and for F.** If F rises and falls, or `Side` is wrong, X is some number from A to B. If Y is not between F A and F B, there is an error when digits of X are asked for; but if Y is outside by less than 1/1024 of
  F B - F A, it may not be found, and X is A or B, about.
- **`Side` must always end**, whatever P < Q are, so use `rtest`, not `below`. Both run their goals later, and once: the goals must only compute.

**A function on a whole interval.** These prove something of F x for *all* x from A to B, not for one number:

```edoxa
above_on [0, 1] (t\ 3 * cos t - 2 * t) (~ 1 / 2) (1 / 1000) E,  print E, nl,     -- everywhere
below_on [0, 1] (x\ x * (1 - x)) (249 / 1000) (1 / 10000) E1,  print E1, nl     -- except_at (479/1024)
```

| Name | Meaning |
|---|---|
| `above_on [A, B] F D Tol E` | E is `everywhere`: it is proved that F x > D for all x from A to B; or `except_at T`, where F T < D + Tol |
| `below_on [A, B] F D Tol E` | the same for F x < D, and F T > D - Tol |
| `surely_above_on [A, B] F D Tol`, `surely_below_on` | the same as conditions: they hold if E is `everywhere` |
| `above_in [[A, B], [C, D], ...] F D Tol E`, `below_in`, `surely_above_in`, `surely_below_in` | the same for a function of several numbers, for all x from A to B, all y from C to D, and so on. F gets the list of them, and E is `everywhere` or `except_in [T, U, ...]` |
| `least [A, B] F`, `greatest [A, B] F` | a `creal`: the least or the greatest value of F from A to B, to as many places as are asked for |
| `least_on [A, B] F Eps Lo T` | F x >= Lo for all x from A to B, and F T =< Lo + Eps |
| `greatest_on [A, B] F Eps Hi T` | F x =< Hi for all x, and F T >= Hi - Eps |
| `least_over [[A, B], [C, D], ...] F`, `greatest_over` | the same as `least` and `greatest` for a function of several numbers; F gets the list of them |
| `least_in [[A, B], [C, D], ...] F Eps Lo [T, U, ...]`, `greatest_in` | the same as `least_on` and `greatest_on`, with one place for each interval |
| `zeros [A, B] F Tol` | a `list creal`: all x from A to B with F x = 0, from the left. An error if something is unclear |
| `zeros_on [A, B] F Tol Zs` | the same as a list of `zero_at X` and `unclear P Q`. Nothing is known from P to Q |

```edoxa
print (digits (greatest [0, 3] (x\ x * cos x)) 30), nl,                            -- 0.561096338191045067540403753161
least_on [~ 1, 1] (x\ x ^ 3 - x) (1 / 10 ^ 9) Lo T, print (rational_to_decimal T 4), nl   -- 0.5773
zeros [~ 10, 10] (x\ x ^ 2 - creal_pi) (1 / 100) = [X1, X2], print (digits X2 20), nl      -- 1.77245385090551602730
```

A, B, D, Tol, Eps, Lo, Hi and T are `rational`, A =< B, Tol > 0 and Eps > 0. F is run with intervals that hold all its values for a whole piece of [A, B]. Where that does not tell enough, the piece is cut in two.

- **F is a function from `creal` to `creal` that only computes**, with `+ - * / ^`, `abs`, `min`, `max`, `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan`. It may test its argument with `rtest`; `digits`, `approximation` and `compare_within` of it are errors, and so is
  the argument inside of `limit`, `number`, `cut`, `inverse`, `rcons` or `rtail`. All of these may be used for other numbers.
- **Each answer of a test that may be right is tried**, and `everywhere` holds for all of them. So at the bound of a test the other number has to be above D too, a little beyond that bound: `if rtest 0 (1/10) x then ~ 1 else 1` is only above 0 from 1/10 on. This is so for tests on the argument. A test on another number is taken as it is answered there: make such tests before, outside of F.
- **T is the first place from the left that was found**, not the worst one. If F x lies between D and D + Tol somewhere, either answer may come.
- **An error names a place** where nothing is decided after very many cuts: F has no value there, as 1/x at 0 or the root of a negative number, or Tol is too small. As in §14.17, `sqrt` takes a number that may be a hair below 0 for 0.
- **How long it takes** depends on how close F comes to D. Far from it a few pieces do, in some microseconds. Where F only just stays above D inside of the interval, each digit less in between takes about the same number of pieces again. The intervals have 64 bits, and more where that is not enough.
- **`least` and `greatest` need an F that gives one number for each x**, whichever answers its tests get. 30 places of the value above take some milliseconds, 1,000 places a second or two.
- **Not for every F.** If F is almost constant around its least value, too many pieces may be needed, and there is an error after 100,000 of them: as for `sin x ^ 2 + cos x ^ 2`, or x^2 - x^2, which are constant, but the intervals do not show it. There `least_on` with a larger Eps may help. That T is a
  place where F is nearly least does not say that the least value is taken near T, if it is nearly taken in two places.
- F itself may contain `least` of another function, but not with the argument of F in it.
- **`zeros` finds every zero**, and proves that there are no others. A `zero_at X` is the only zero in an interval around it, in which F rises everywhere, or falls. X is a number like others, with as many places as are asked for. F needs no derivative, and must
  give one number for each x, whichever answers its tests get.
- **What is `unclear`**: a place where F touches 0 without crossing it, as x^2, or crosses it with the slope 0, as x^3, for no number of places tells these from a function that only comes close; a place where F has no value, as 1/x at 0; and zeros that are
  closer together than Tol. All pieces there were cut down to Tol; neighbours are put together. Also, rarely, a single zero that lies exactly on a cut. After 100,000 pieces there is an error, as for a function that is 0 on a whole interval.
- **A zero close to A or B** may be listed though it lies outside by less than Tol: whether sin x = 0 just at 0 or a hair beside it cannot be told. So `zeros [0, 4] sin Tol` has 0 and π.
- For F X = Y take the zeros of F X - Y. While `inverse` takes the caller's word that F rises or falls, `zeros` proves it, and finds all X if there are several.
- **Several numbers.** F takes a list, as `bowl Xs = X ^ 2 + Y ^ 2 - X * Y :- Xs = [X, Y].`; then `above_in [[-1, 1], [-1, 1]] bowl (-1/100) (1/1000) E` gives `everywhere`. Always the interval that makes F most uncertain is cut in two, and the
  place that is found is the first one that the search meets: neither the worst nor always the one with the least x. The number of pieces grows quickly with the number of arguments: two or three are realistic, and after a million pieces there is an error. For `least_over` and `least_in` the limit is 100,000, as for one number.
- **The least value of several numbers** is found fast where it lies at a single place, inside or on the edge: 30 places take some hundredths of a second for two numbers, half a second for a function of three. It is not found, and there is an error, where F is nearly least along a whole line; so for an F with a test whose least values lie all along the bound of this test.
- `examples/robot_arm.edoxa` proves with it that a movement keeps clear of an obstacle, also if each joint is off by up to a tenth of a degree at any moment. That the answers of `above_on`, `above_in`, `least_on`, `least_in`, `least` and `least_over` are right is proved in Lean (`proofs/EdoxaProofs/Box.lean`), if the ends are rounded outwards. So is that the search of `above_on` and `above_in` ends (`proofs/EdoxaProofs/BoxEnds.lean`), if F has a value everywhere on the piece; but for the limits below, and not if a tested number may be exactly a bound of its test where only one of the two answers gives a value above D. The search of `least_on`, `least_in`, `least` and `least_over` ends too (`proofs/EdoxaProofs/LeastEnds.lean`), but for the limits, if F has a value everywhere, and its values in one place, whichever answers its tests get, also at their exact bounds, are less than Eps apart. That `zeros_on` misses no zero and lists none that is not one is proved in `proofs/EdoxaProofs/Zeros.lean`.

### 14.20 Polynomials and their real roots

The module `polynomials` computes exactly with polynomials in any number of variables. They are written as in Singular:

```prolog
module curve.
accumulate real_roots, lists.

func x  polynomial.
x = variable "x".
func y  polynomial.
y = variable "y".

type main  o.
main :-
    ( (x + y)*(x - y) = x^2 - y^2 -> print "equal" ; print "different" ), nl,
    print (polynomial_to_string (substitute (x^2 + y^2 - 1) "y" (x^3))), nl,          -- x^6 + x^2 - 1
    forall (member R (real_roots (x^6 + x^2 - 1))) (print (digits R 20), nl).         -- -0.82603135765418695597
```

| Name | Meaning |
|---|---|
| `variable S`, `constant Q` | a variable with a name; a `rational` as a polynomial. `4` and `0.25` are polynomials where one is expected |
| `+` `-` `*` `~`, `P ^ N` | N is an `int` that is not negative. Write every `*`: `2x` is an error |
| `P / Q` | by a `rational`: `x / 3`, `5/3*x` |
| `P = Q` | decides whether they are equal: equal polynomials are equal terms |
| `polynomial_to_string P` | `2*x^2*y^3 - 5/3*x + 1`, which Singular reads |
| `variables P` | the names that occur, in alphabetical order |
| `degree P S` | the greatest exponent of the variable S; -1 for the polynomial 0 |
| `coefficients P S` | what stands before the powers of S, the highest first: polynomials in the other variables |
| `rational_coefficients P S` | the same as fractions; an error if there is another variable |
| `terms P Ss`, `from_terms Ss Ts` | the terms as a list of `pr Q Es`: a coefficient, and the exponents of the variables Ss; and back, in any order |
| `is_constant P Q` | P is the number Q; fails if there is a variable |
| `derivative P S`, `substitute P S Q` | the derivative for S; P with the polynomial Q for S |
| `remainder P Q S` | what remains of P after division by Q, both in the variable S alone |

`real_roots P` (module `real_roots`, which has `polynomials` and `creals` in it) gives all real roots of a polynomial in one variable, each once, the least first. They are `creal` numbers and can be asked for any number of digits (§14.19).
No root is missed and none is invented, for nothing is estimated: the roots are counted by Sturm's theorem, and the sign of a polynomial at a fraction is computed exactly. 10,000 places of a root of `x^6 + x^2 - 1` take about 5 ms.
The polynomial 0, and one with two variables, are errors. `squarefree P` is the polynomial with the same zeros, also the complex ones, each once.

A root that is a fraction is a `creal` too. Whether two roots of *different* polynomials are equal cannot be asked, as for all `creal` numbers.

### 14.21 Gröbner bases: the program Singular

The module `singular` asks the program [Singular](https://www.singular.uni-kl.de) for Gröbner bases. It has to be installed (`brew install singular`; on Ubuntu the package `singular-ui`); nothing else in Edoxa needs it.

```prolog
module meet.
accumulate singular, real_roots, lists.

func x  polynomial.
x = variable "x".
func y  polynomial.
y = variable "y".

type main  o.
main :-                                                          -- where does the circle meet the curve y = x^3?
    I = [x^2 + y^2 - 1, y - x^3],
    G = groebner rationals lexicographic ["y", "x"] I,           -- [x^6 + x^2 - 1, -x^3 + y]
    forall (member P G) (print (polynomial_to_string P), nl),
    ( same_ideal rationals ["y", "x"] I G -> print "proved" ; print "not proved" ), nl,
    eliminate rationals ["y"] ["x"] I = [Q],
    forall (member R (real_roots Q)) (print (digits R 20), nl).
```

| Name | Meaning |
|---|---|
| `groebner R O Xs Ps` | the reduced Gröbner basis of the polynomials Ps in the variables Xs, a list of names |
| `eliminate R Us Xs Ps` | what follows from Ps for the variables Xs without the variables Us: a Gröbner basis, `by_degree` |
| `normal_form R O Xs Ps Q` | what remains of Q after division by the basis of Ps; 0 if and only if Q is in the ideal |
| `same_ideal R Xs Ps Qs` | Ps and Qs generate the same ideal, *proved by Edoxa* |
| `contains R Xs Ps Qs` | each of Qs is in the ideal of Ps, proved by Edoxa |
| `in_ring R P` | P with its coefficients in R |
| `lexicographic_basis R Xs Ps` | the same as `groebner R lexicographic Xs Ps`, mostly much faster; only for finitely many common zeros |
| `one_variable_each R Xs Ps` | for each of Xs a polynomial of the ideal in this variable alone; `[1]` if there is no common zero; only for finitely many |

- **The coefficients R:** `rationals`; `modulo P` for a prime below 2^31, where the coefficients of an answer are 0 to P - 1; `with_parameters ["a", "b"]`, where a and b stand for numbers that are not known.
- **The order O:** `lexicographic`, for solving, where the first of Xs is the greatest; `by_degree` (Singular's `dp`), mostly much faster.
- **A basis is unique**: its first coefficients are 1, and it is sorted. So two lists have the same ideal if and only if their bases for the same R, O and Xs are equal. With parameters the elements are multiplied by their denominators instead.
- **With parameters** a basis is right for all but some values of them: Singular divides by expressions such as `a - 1`, and does not say by which.
- **What has to be believed.** For `same_ideal` and `contains` Singular finds the factors, and Edoxa multiplies them itself: if they succeed, it is true whatever Singular did. If they fail, one has to believe Singular, as also that a
  `groebner` is a Gröbner basis. They are not made for parameters.
- **Errors:** a number that is not a prime, a denominator that the prime divides, a variable that is not in Xs, Singular not found, or a message of Singular in place of an answer.
- A question takes about 10 ms more than the computation, for Singular is started each time. A Gröbner basis can take very long, or all memory; there is no limit of time yet.

The program is started with `run_cmd_input Input Program Args Code Output`, which is `run_cmd` for a program that reads its standard input. It is of use for other programs too.

### 14.22 Systems of polynomial equations: real solutions as exact numbers

The module `real_solutions` gives all real solutions of a system of polynomial equations with fractions as coefficients. The values are `creal` numbers (§14.19), so they can be asked for any number of digits. It needs the program Singular (§14.21).

```prolog
module meet_again.
accumulate real_solutions, lists.

func x  polynomial.
x = variable "x".
func y  polynomial.
y = variable "y".

type main  o.
main :-                                                          -- the circle and the curve y = x^3
    forall (member [A, B] (real_solutions ["x", "y"] [x^2 + y^2 - 1, y - x^3]))
        (print (digits A 20), print " ", print (digits B 20), nl).
```

This prints `-0.82603135765418695597 -0.56362416216125854857` and the same two numbers without the signs.

| Name | Meaning |
|---|---|
| `real_solutions Xs Ps` | the list of all solutions of P = 0 for all P in Ps, each once. A solution is the list of the values of the variables Xs, in this order |
| `proved_real_solutions Xs Ps` | the same, and Edoxa also proves that none is missing; it may take much longer |

- **How.** All solutions, also the complex ones, are described by one number t, a sum of multiples of the variables that is different for each: t is a root of one polynomial, and each variable is a polynomial in t. The real solutions are those with a real t, and
  `real_roots` finds these without any estimate.
- **What has to be believed.** Edoxa itself puts the description into the equations, by exact computation: each answer *is* a solution. That none is missing is believed of Singular by `real_solutions`. For `proved_real_solutions` Singular finds factors, and Edoxa
  multiplies them itself (`contains`, §14.21); it is an error if that does not succeed.
- **Errors:** infinitely many solutions, also if only the complex ones are infinitely many; a variable that is not in Xs; the errors of §14.21.
- As for all `creal` numbers, `=` between two values is refused. Whether a value is 0 is a question for the equations: add it to the system.

## 15. Diagnostics

`edoxac` reports errors with the file and the line. The main classes:

| Error | Example |
|---|---|
| lexical or syntax | `%` comment; `@a F` ("write @a(F)"); an unknown block item |
| undeclared name | a predicate, function, constructor or kind with no declaration |
| type error | an argument whose type does not match; no reading of an overloaded name type-checks; several readings type-check; a predicate where a value is needed: "length is a predicate, not a function: write the goal length L X before, and X here" |
| undefined predicate | a declared predicate without clauses |
| a macro | no pattern fits; a macro without end; other errors in a line that uses a macro name it (§14.11) |
| a check | `check failed: ...`; a solution of `never`; a check that stops, or that does more than compute (§14.9) |
| an incomparable type | `=` between two terms of it (§13.10) |
| `literals f` | f is no function of the module from `int`, from `string`, or from `string` and `int`, to a kind of the module (§13.11) |
| `conversions f` | f is no function of the module from another type to a kind of the module (§13.11) |
| a goal that is run later or several times | in `approximate`, `evaluate` or `rcons`, it does more than compute (§14.17) |
| bounds of real numbers | `rcons [0.5, 0.25] M`, `rtail [0, 0] X`, `rtest 1 0 X` (§14.19) |
| a tabled predicate | it does more than compute; its recursion goes through a goal given to another predicate (§13.9) |
| a constraint | `constrain` with something else than comparisons of `int` (§14.12) |
| blocks | an unknown template; a world not in its state; a nominal not in every state |

A **warning** does not stop the compiler: a function without an equation for some
case (§13.2), a private predicate or function that is never used (§3), `foreign`.

At run time:

- **instantiation error**: arithmetic on an unbound variable;
- **an equation outside the higher-order pattern fragment** that is still open where
  its result matters (§5);
- **an error in a process**: a message or a goal for a new process that is not
  ground, or sending on a closed channel (§8);
- **a condition that sees incomplete answers** of a tabled predicate (§13.9);
- **a constraint that is still open** where its result matters (§14.12);
- **failure of `main`**;
- **failure of a process** that nobody watches (§8.2);
- **deadlock**.

An error in `main` ends the program. An error in another process ends that
process only (§8.2).

The negative tests in `edoxac/tests/errors/` show one example of each.
