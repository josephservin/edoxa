# Edoxa — status and roadmap

Edoxa is a logic programming language for agents, based on the π-calculus:

- λProlog-style logic (Miller & Nadathur): kinds, types, clauses,
  abstractions, `pi`, `sigma`, `=>`;
- π-calculus processes as goals: `!`, `?`, `nu`, `|`, `+`, `bang`, `spawn`;
- agent blocks for Atkinson-style agents;
- compiled with LLVM.

The grammar is in [edoxagrammar.md](edoxagrammar.md).

## Status

| Item | State |
|---|---|
| Grammar (λProlog + π-calculus + agents) | done: [edoxagrammar.md](edoxagrammar.md) |
| Lexer and term reader for the grammar | done (`edoxac/src/lexer`, `edoxac/src/reader`) |
| Front end: declarations, clauses, goals, processes, agent blocks and templates | done (`edoxac/src/front`) |
| Name resolution and type checking for kinds and types | done (`edoxac/src/check`) |
| Mode and determinism inference (replacing declarations) | done (`edoxac/src/check/infer.cc`) |
| LLVM code generation and runtime (CPS, trail, scheduler, channels, `pi`, `=>`, `stop`) | done (`edoxac/src/codegen`, `edoxac/runtime`) |
| Standard library in the new syntax | done: `builtin`, `lists`, `agents`, `karo`, `bratman`, `cl`, `hybrid`, `kelsen`, `ihl` (`edoxac/lib`) |
| Miller & Nadathur ch. 11 in Edoxa | done (`edoxac/examples/miller.edoxa`); same output as before |
| Tests | done: `make -C edoxac test` (`edoxac/tests/run.sh`, `extern.sh`, `explain.sh`, `cli.sh`, `ffi.sh`, `ecosystem.sh`) |
| Language reference, manual, grammar and technical report, with PDFs | done: [edoxac/docs/reference.md](edoxac/docs/reference.md), [dokumentation/edoxalang.md](dokumentation/edoxalang.md), [edoxagrammar.md](edoxagrammar.md), [docs/Edoxa-Technical-Report.md](docs/Edoxa-Technical-Report.md) |
| System and model blocks (Kelsenian norms, IHL models with `@a(F)`) | done (`edoxac/src/front`; modules `kelsen`, `ihl`) |
| Multi-agent IHL models: labelled transitions, per-agent knowledge, communication as refinement (`mkstate`, `iedge`, `ieq`, `iknow`, `comm_step`, `comm_ihl_model`); joint Kelsen models | done (`edoxac/lib/ihl.edoxa`, `edoxac/lib/kelsen.edoxa`; `edoxac/tests/multiagent_ihl_test.edoxa`) |
| Communication between agents: a sender must know what it says (`comm_ihl_model`, `comm_problems`); the steps of the model come from the messages that agents received (module `conversation`) | done (`edoxac/lib/ihl.edoxa`, `edoxac/lib/conversation.edoxa`; `edoxac/tests/comm_test.edoxa`, `conversation_test.edoxa`) |
| The deontic system OS (OS0–OS4, von Wright; from Mascardi, Martelli & Sterling 2003): O, P, F by the meaning of a state, exceptions, conflicts of several norms | done (`edoxac/lib/kelsen.edoxa`; `edoxac/tests/deontic_test.edoxa`) |
| The model K after precedence and exceptions (frame `resolved`): an action complies with the order just when every state of the model allows it | done (`edoxac/lib/kelsen.edoxa`; `edoxac/tests/frames_test.edoxa`) |
| A course of conduct (`conduct`): what an agent may do after what it has done, what it has broken for good and what it must still do; sanctions (`norm ... upon N`) for the delicts, and for the organs that do not apply them | done (`edoxac/lib/kelsen.edoxa`, `edoxac/src/front`; `edoxac/tests/sanctions_test.edoxa`) |
| Norms about actions: "a or b", a duty to refrain, actions not to be done together; what has been left undone (`breaches`); a conflict forbids nothing that has no part in it | done (`edoxac/lib/kelsen.edoxa`, `edoxac/src/front`; `edoxac/tests/actions_test.edoxa`) |
| Higher-order pattern unification, with scoped `pi` constants | done (`edoxac/runtime/term.cc`; `edoxac/tests/patterns.edoxa`, `edoxac/examples/miller_patterns.edoxa`) |
| Garbage collection and constant-stack last calls | done (`edoxac/runtime/heap.cc`, `edoxac/src/codegen`; `edoxac/tests/memory.edoxa`) |
| `int` and `real` as machine numbers, native entries | done (`edoxac/src/codegen/codegen.cc`; `edoxac/tests/numbers.edoxa`; times in report §5.5) |
| Matching of constructors in place, selection of the clause, results of recursive predicates inferred | done (`edoxac/src/codegen/codegen.cc`, `edoxac/src/check/infer.cc`; `edoxac/tests/matching.edoxa`; comparison with SWI-Prolog in report §5.5) |
| Collections shared by the workers | done (`edoxac/runtime/heap.cc`, `sched.cc`; times in report §6.2) |
| Preemption (`--quantum`) and parallel processes (`--workers`) | done (`edoxac/runtime/sched.cc`; `edoxac/tests/fair.edoxa`, `parallel.edoxa`) |
| Input, files, string splitting, program arguments | done (`builtin`; `edoxac/tests/files.edoxa`) |
| Watching and cancelling processes, time limits, buffered channels; TCP with typed terms; maps, arrays, JSON, dates | done (`processes`, `net`, `maps`, `arrays`, `json`, `dates`; `edoxac/tests/faults.edoxa`, `network.edoxa`, `data.edoxa`) |
| Strings that know their length (`byte_at`, `string_index_from`, code points, `to_utf8`); HTTP/1.1 client over TCP and TLS; CSV (RFC 4180, UTF-8, Latin-1, Windows-1252) | done 2026-12-22 (`edoxac/runtime/net.cc`, `csv.cc`; `http`, `csv`; `edoxac/tests/text.edoxa`, `http_client.edoxa`); a scan of 2.3 MB a byte at a time went from 160 s to 0.2 s |
| `foreign native`: primitives called with machine numbers (`size`, `substring`, `string_index`, `string_index_from`, `byte_at`) | done 2026-12-23 (`edoxac/src/codegen/codegen.cc` `foreignNative`, `edoxac/runtime/builtins.cc`; reference §4); the same scan: 179 ms to 6 ms (2.4 ns a byte) |
| Debugger: `edoxac -g`, and LLDB with commands that follow clauses and processes | done (`edoxac/debug`; `edoxac/tests/debugger.sh`) |
| Tracer: `edoxac -g`, then `prog --trace` reports call, exit, redo and fail | done (`edoxac/runtime/tools.cc`; `edoxac/tests/debugger/ports.edoxa`) |
| Debugger built into the runtime: `prog --debug` stops at those events (step, next, out, continue, breakpoints on predicates, backtrace, arguments) and shows where each call is in the source (`ports.edoxa:15`; `main` and calls from the runtime: where the predicate is declared); LLDB stays for crashes in the runtime | done 2026-12-23 (`edoxac/runtime/tools.cc`, `edoxa_site` set before each call by code compiled with `-g`; `edoxac/tests/debugger/steps.txt`; reference §13.7) |
| Proofs about models of the CPS scheme, the trail, the scheduler and pattern unification | done in Lean 4: [proofs/](proofs/), `sh proofs/check.sh` (106 theorems); `=>`, `pi` scope and cancellation added 2026-12-22, the operations of `precise` 2026-12-28 |
| `make install`: a toolchain that can be moved, with `edoxa-lldb` | done (`edoxac/tests/install.sh`) |
| Linux on x86-64 and arm64, besides macOS on arm64 | done; GitHub Actions CI in `.github/workflows/ci.yml` |
| VS Code extension 0.3.0: highlighting checked against the lexer of `edoxac`, DAP server (`vscode-edoxa/dap.js`), baseline LSP server (`vscode-edoxa/lsp.js`) | done 2026-12-24 (`vscode-edoxa/test/dap.js`, `vscode-edoxa/test/lsp.js`) |
| Self-hosted `edoxa` package manager (`edoxa.toml`, `edoxa.lock`, SemVer 2.0.0 prereleases, lazy git checkouts, `[assumes]`/`paradox` checking, sparse HTTP registry `$EDOXA_REGISTRY`, `fmt`/`lint`/`doc`) | done 2026-12-24 (`edoxac/tools/edoxa_cli.edoxa`; `edoxac/tests/cli.sh`) |
| Clean C FFI (`-L`, `-l`, `--link`, `-x c`, auto-include `edoxart.h`, `edoxa_string_value`) | done 2026-12-24 (`edoxac/src/main.cc`, `edoxac/runtime/edoxart.h`; `edoxac/tests/ffi.sh`) |
| `extern` blocks: C and C++ called from Edoxa types alone, with the glue written by `edoxac` and checked by the C++ compiler against the header; pointers freed by the collector, structures by value, callbacks, `...` | done 2026-12-25 (`edoxac/src/extern`, `edoxac/runtime/edoxa_extern.h`, `extern.cc`; `edoxac/tests/extern.sh`; reference §4) |
| One syntax for C: `extern runtime` instead of `foreign`, `edoxaTerm *` for types without a C type, numbers passed as machine numbers; `sqlite` and `zlib` on their C libraries, with no `--link` | done 2026-12-26 (reference §4); adding two integers through `extern`: 26 to 1.1 ns a call. `foreign` still works, with a warning: remove it after the next release |
| Ecosystem libraries: `http`, `http_server`, `regex`, `crypto`, `zlib`, `sqlite` (bound params + multi-row queries) | done 2026-12-24 (`edoxac/lib/`; `edoxac/tests/ecosystem.sh`, `edoxac/tests/http_server_test.edoxa`) |
| Mode declarations (`det`, `semidet`, `multi`, `nondet`) + stronger clause exclusion (compound `sameInput`, nested body unifications, negated guards) | done 2026-12-24 (`edoxac/src/check/infer.cc`, `edoxac/src/codegen/codegen.cc`; `edoxac/tests/det_excl_test.edoxa`) |
| JaCaMo/Moise stack in pure Edoxa: `bdi_cycle` (AgentSpeak reactive BDI + `-!goal` recovery), `artifacts` (CArtAgO-style shared artifacts & workspaces), `moise` (SS/FS/NS organizations compiled to `kelsen.lorder`) | done 2026-12-25 (`edoxac/lib/bdi_cycle.edoxa`, `artifacts.edoxa`, `moise.edoxa`; `bdi_cycle_test`, `artifacts_test`, `moise_test`) |
| Planning in `kelsen` and `schedules`: `choose`, `choose_after`; actions that take time, several teams, planning again, breaking off an action (`choose_schedule`, `choose_fading`, `choose_teams`, `choose_again`, `choose_or_break`) | done 2026-12-23 (`edoxac/tests/planner_test.edoxa`, `schedules_test.edoxa`: compared with all plans on random problems) |
| `explain G P`, `explain_not G R`: the proof of a goal, or why it fails, as a term, with reasons in words (`because`) | done 2026-12-26 (`edoxac/src/check/explain.cc`, `edoxac/lib/proofs.edoxa`, `why.edoxa`; `edoxac/tests/explain.sh`; reference §14.7) |
| Multi-agent IHL & norms helpers (`mas_helpers`: `obs_from_beliefs`, `shared_timeline`, `conduct_log`, `best_norm_option`, `targeted_sanction`) and `cc_multi`/`cc_nondet` mode checks | done 2026-12-25 (`edoxac/lib/mas_helpers.edoxa`, `edoxac/src/check/infer.cc`; `mas_helpers_test`) |
| Rules as data: `rules_of`, `theory_of`, `prove`, `derive`, `compare_rules` (module `meta`) | done 2026-12-26 (`edoxac/src/check/meta.cc`, `edoxac/lib/meta.edoxa`; `edoxac/tests/meta_test.edoxa`; reference §14.8) |
| Values of any kind as JSON and back (`to_json`, `from_json`), and on several lines (`term_to_text`) | done 2026-12-26 (`edoxac/runtime/codec.cc`, `term.cc`; `edoxac/tests/values_test.edoxa`; reference §14.3) |
| `check "..." :- G.` and `never "..." [X] :- G.`: goals that the compiler runs, such as that no two norms are opposed | done 2026-12-26 (`edoxac/src/check/checks.cc`, `edoxac/lib/check__runner.edoxa`; `edoxac/tests/checks_test.edoxa`, `edoxac/tests/errors/check_*.edoxa`; reference §14.9) |
| Values of any kind for tests (module `samples`) | done 2026-12-26 (`edoxac/runtime/codec.cc`; `edoxac/tests/samples_test.edoxa`; reference §14.10) |
| Macros: patterns, declarations, blocks, operators, hygiene, `--expand` | done 2026-12-26 (`edoxac/src/front/macro.cc`; `edoxac/tests/macros_test.edoxa`, `edoxac/examples/contracts.edoxa`; reference §14.11) |
| Warnings for forgotten cases: functions always, predicates with `--warn-cases`; under `det` an error that names the case | done 2026-12-27 (`edoxac/src/check/cases.cc`; `edoxac/tests/errors/cases.edoxa`, `cases_det.edoxa`; reference §13.2) |
| Tabling: `table p.` for predicates and functions; left recursion ends, each call is evaluated once | done 2026-12-27 (`edoxac/src/check/table.cc`, `edoxac/runtime/table.cc`; `edoxac/tests/tabling.edoxa`; reference §13.9) |
| Kinds without equality: `incomparable t.` | done 2026-12-28 (`edoxac/src/check/infer.cc`, `edoxac/runtime/term.cc`; `edoxac/tests/incomparable_test.edoxa`; reference §13.10) |
| Constraints over `int`: `constrain`, `domain`, `all_different`, `cumulative`, `label`, `minimize` | done 2026-12-27 (`edoxac/lib/constraints.edoxa`, `edoxac/runtime/constraints.cc`; `edoxac/tests/constraints_test.edoxa`; reference §14.12) |
| Edoxa calls Rust and Rust calls Edoxa, without the standard library of Rust: `extern rust`, `export rust` | done 2027-01-01 (`edoxac/src/extern/extern.cc`, `edoxac/src/codegen/codegen.cc`; `edoxac/tests/rust.sh`; reference §4; first used in Apodikt's `policy_srv`) |
| One script to build, test and rebuild the PDFs | done: [update_all.sh](update_all.sh) |

The previous version of Edoxa is archived in
`archive/k-v1.tar.gz`.

## Later

- **More for `extern rust`** (reference §4 has what is built). Strings, lists and `Result`; a panic as an error of
  Edoxa instead of the end of the program; starting the runtime from a `main` in Rust.
- **Planning and norms**, what the language and its libraries still lack:
  - durations in the syntax of actions (`lasting 60`);
  - quantities (people, litres of water), which real norms need: `constraints` can
    now say them, but the syntax of norms and `schedules` do not use it yet;
  - in `schedules`: an action that two teams do together;
  - in `choose`, independent parts of a problem multiply the states: plan each part
    by itself.
- **Speed for text, CSV and HTTP: closed (2026-12-23).** The measure was a CSV
  reader in Edoxa (`edoxac/tests/csv_edoxa.edoxa`, argument `bench`) against the
  one in C++. Plain and mixed fields now take about as long as in C++ (490 to
  55 ms, 405 to 75 ms); quoted fields 655 to 170 ms, still 2–3 times C++. The
  steps, their numbers, what was tried and dropped, and what remains: report
  §6.6. Decisions that stand:
  - bulk data is kept flat by the library (`csv_table`, arrays); the terms of
    beliefs, plans, norms and messages stay as they are;
  - text and bytes are one type, `string`: any bytes, UTF-8 by convention,
    checked at the boundaries (`to_utf8`; `valid_utf8` to add). A separate type
    only for a mutable buffer that one process owns;
  - the collector's threshold grows by 2 (smaller steps were measured: slower).

  To reopen only if a real program needs it, largest gain first: a copying
  young generation over exact roots (LLVM stack maps); integers in the
  pointer; marking shared by the workers; a young generation per process.
  Smaller leftovers: `string_index_from` inline; `$dst` for procedures with
  several solutions; small library pieces (parse a number from a slice,
  lowercase, character classes).
- **The debugger, next steps** (after 2026-12-23):
  - show a variable of the clause by its name (`p X`): the tracer knows the
    arguments of a call but not the variables of the clause that runs; `-g`
    could give each clause a table of its slots, as it does for LLDB;
  - *Done (2026-12-24):* stop at a line (`b ports.edoxa:15`) as well as at a
    predicate (`edoxac/runtime/tools.cc`, `vscode-edoxa/dap.js`);
  - *Done (2026-12-24):* the place of each call in `--trace` too, behind an
    option (`--trace-loc` in `edoxac/runtime/tools.cc`);
  - replace the Python of `edoxa_lldb.py` (show terms with a C++ function of the
    runtime, called from LLDB commands), for crashes in the runtime;
  - *Done (2026-12-24):* a Debug Adapter Protocol server on top of `--debug-json`,
    for VS Code (`vscode-edoxa/dap.js`, `vscode-edoxa/test/dap.js`).
- **From the LLVM toolkit, not yet used** (noted 2026-12-23):
  - *Done (2026-12-24):* interactive `?-` REPL via `edoxa repl [file.edoxa]`
    (compile-and-run loop in `edoxac/tools/edoxa_cli.edoxa`, supporting `:use`,
    `:show`, `:clear`, `:quit`, session declarations, and since 2026-12-27 clauses:
    those with `:-` or `-->` as they are, facts and equations with `:add zip(4).`; a
    line that does not compile is refused; tested in `edoxac/tests/cli.sh`). Full LLVM ORC JIT
    still needs the global context/builder/module in
    `edoxac/src/codegen/codegen.h` refactored into a per-query object;
  - *Done (2026-12-25):* `-march=native` and `-mcpu=<cpu>` options in
    `edoxac/src/main.cc` (default stays `generic` for portable builds).
- **Clusters and GPUs.** Static Linux binaries, `--workers`, `-march=native` and typed
  terms over TCP/TLS (`net`) are there. To add:
  - a module `mpi`, with an `extern` block, for messages between nodes;
  - collection pauses with 64 workers and more: measure whether parallel marking or
    a young generation per process is needed;
  - flat buffers of `int` and `real` that C can read without walking a list
    (`edoxac/runtime/edoxart.h`), which a module `cuda` needs too (allocation, copies
    between host and device, cuBLAS), with an `edoxa.toml` hook to run `nvcc`;
  - later, kernels written in Edoxa: a subset without collector, trail, backtracking,
    `pi`, channels or closures, compiled by LLVM for NVPTX or AMDGPU.
- Logic and norms, as Edoxa libraries:
  - Kripke/IHL models and forcing (□, ◇, @, nominals): done (`ihl`, model
    blocks);
  - Kelsenian norms (a precedence preorder, conflict resolution): done
    (`kelsen`, system blocks);
  - deontic O/P: the system OS done (`kelsen`), for states of affairs and for
    actions, with a course of conduct and sanctions; the order of actions, through
    norms with a deadline (below). Remaining: the agent keeps no record itself (the
    program keeps a `conduct`), and the model K looks at the next action alone; a
    sanction says what the organ must do, not to whom;
  - norms with deadlines and costs (after Shams, De Vos, Padget & Vasconcelos 2017): done
    (2026-12-22), `norm n obliges|forbids who does a within N after c`, `costing 5`,
    `desire d when f worth 18`; `weigh`, `plans`, `best_plans` and `choose` in `kelsen`
    (reference §14; `tests/deadlines_test.edoxa`, `choice_test.edoxa`). Remaining: the BDI
    loop (`deliberate`) does not use them yet;
  - ontologies (FIPA): an ontology is a `kind`, and each agent is typed by its
    own; translating between ontologies remains (see "To decide").
- Communication between agents:
  - block syntax for multi-agent models (e.g. `a sees b by ag:act in s`);
  - what the agents know at the start (`Obs`) is still written by hand; it
    could come from their beliefs, but a belief may be false;
  - timelines that several agents share (`hybrid`): at present each agent has its own.
- Determinism of higher-order calls, so that loops over `map` need no `once`:
  done (2026-12-22) for closures written at the call (reference §13.2); a
  closure held in a variable, or captured by a lambda, is still nondet.
- Debugger: breakpoints from VS Code through `lldb-dap`: done (2026-12-22),
  *Edoxa: Debug File* and launch configurations of type `edoxa`
  (`vscode-edoxa/test/debugger.js`).
- Shipping to other computers: done (2026-12-22). `make dist` makes a package with
  LLVM inside `edoxac`, which needs only the system's C++ compiler
  (`tests/dist.sh`; Linux in containers with `tests/linux-dist.sh`, arm64 and
  x86-64); `Formula/edoxa.rb` makes the repository a Homebrew tap (the
  release `v0.1.0`, or `main` with `--HEAD`). Remaining: packages in the release;
  macOS packages need the macOS of Homebrew's LLVM.
- `--profile` of compiled programs: done (2026-12-22): samples each worker every
  millisecond, through the boxes of the tracer, and counts the calls (§13.8).
  It needs `-g`, which is three times slower; sampling the program counter would
  give the self time of optimized programs.
- Proofs: `pi` (the scope check), `=>` (the context in a variable of the
  process) and cancellation (the claim protocol): done (2026-12-22),
  `proofs/Assume.lean`, `Scope.lean`, `Cancel.lean`. Remaining: relate the
  models to the generated LLVM code; `after`, buffered and closed channels.
- **A proved compiler, as CompCert is for C** (noted 2026-12-29, decided by the user: not now, for it is a very large project).
  Edoxa has its small common language in the middle already, LLVM IR; what is missing is the proof that a program and its translation
  mean the same: a formal meaning of the language after type checking and of the part of LLVM IR that `codegen.cc` uses, and a
  simulation between the two, for each step of the compiler. Then the way from LLVM IR to each processor stays trusted, or is proved once
  for each. The models in `proofs/` (CPS scheme, trail, scheduler, unification, scope) are its pieces so far. A cheaper step on the
  way would be to check each translation instead of proving the translator (translation validation, as Alive2 does for LLVM).
  On independence, which is another goal, see "Independence" below.

## To decide

### FIPA: ontologies and messages

*Status: done (2026-12-25) — [edoxac/lib/fipa.edoxa](edoxac/lib/fipa.edoxa), tested by [edoxac/tests/fipa_test.edoxa](edoxac/tests/fipa_test.edoxa) (ontology translations `ont_map`, `ont_total`, `ont_injective`, `ont_strongly_translatable`, `translate_msg` on receipt, `acl_to_heard` bridge into `conversation`, and FIPA-ACL `inform`/`request`/`agree`/`refuse` preconditions).*

Agents with different kinds cannot understand each other's propositions: a
vocabulary is a kind. FIPA, the Foundation for Intelligent Physical Agents,
specifies ontologies, some of them "strongly translatable" into each other, and
messages (FIPA-ACL).

Proposed steps, in this order:

1. **Declared translations** between two kinds, e.g. `citron` ↦ `lemon`. Edoxa
   checks that every concept is translated and that no two become the same, and,
   on finite examples, that the conclusions still hold.
2. **Translation on receipt:** an agent understands a message written in the
   vocabulary of another, building on the module `conversation`.
3. **A small set of message types** (`inform`, `request`, `agree`, `refuse`) with
   their conditions.

Use in law: a Roman-law agent and a common-law agent argue the same case, each
in its own terms.

Open questions:

- Must a translation cover every concept, or may it be partial? What happens to
  a message with a concept that has no translation?
- Must the sender of an `inform` know what it says, as `comm_step` requires now,
  or only believe it? Belief would allow for agents that are honestly mistaken.
  (To check against the FIPA specification, SC00037.)
- Similarity between concepts (Wu-Palmer, Appendix B of the
  [manual](dokumentation/edoxalang.md)) is another way to match vocabularies. A score
  does not say whether a legal conclusion still holds after the translation; it
  could at most suggest translations for a person to confirm.

### Answer set programming (ASP)

*Status: optional bridge done (2026-12-25) — [edoxac/lib/asp.edoxa](edoxac/lib/asp.edoxa), tested by [edoxac/tests/asp_test.edoxa](edoxac/tests/asp_test.edoxa) (`asp_solve` / `asp_solve_one` via `clingo` on `PATH`).*

Edoxa runs the agents; an ASP solver, such as clingo, does the searches over
many combinations, which Edoxa programs have to write themselves. Where it could help:

- **Argumentation:** which sets of arguments can be accepted together (Dung's
  extensions, value-based frameworks).
- **Conflicting norms:** every way to resolve a conflict. `conflicting`
  (`kelsen`) tries the combinations one by one, which is slow with many norms.
- **Planning and timetables**, with constraints and a best solution.

To look at first:

- which of these a program needs. Edoxa does not need a solver to be correct: its
  search can do all of this, but it learns nothing from a failed branch. Compared
  with clingo on plans (2026-12-27, steps of 5 minutes, after `schedules` got a map
  of the facts for its bound): Edoxa is faster in all 14 cases, with up to four teams;
  with six teams it takes 13 s and clingo 39 s; with eight neither proves the best
  plan in 60 s. Limits on resources, such as beds or vehicles, were not compared: a
  solver may be better there. So a solver stays an optional module for the search
  alone; judging and explaining stay in Edoxa;
- how to connect the two: the solver as a library called through `extern`, or as
  a separate program;
- how terms go over: ASP works on finite sets of facts, without Edoxa's functions and
  bound variables;
- an answer set is a whole solution, not a proof: how an agent would explain
  a conclusion it got from the solver.

### Planning with many teams

In `schedules`, each team more multiplies the time of the exact search by about five.
Done (2026-12-27): a search with a limit of time or of states (`choose_teams_within` and
others), which gives the best plan found so far and says how much better one may be.
Open: a limit for `choose_or_break`; a way to stop in the middle of one long step.

### What other languages have and Edoxa lacks

*Status: listed 2026-12-27, each checked with a small program or in the reference;
1–4 are done.* In the order in which they seem worth it:

1. **Warnings for forgotten cases** (Rust, Haskell, OCaml): *done*, below.
2. **Tabling** (XSB, SWI-Prolog, Datalog): *done*, below.
3. **Constraints over numbers** (CLP(FD) in Prolog, MiniZinc): *done* for `int`, below.
4. **Private names in modules**: *done*, see "Private names in modules".
5. **Records with named fields.** The arguments of a constructor have only places, so
   a new one changes every pattern. JSON objects would use the names too.
6. **Type classes or traits**: "any type that has an order". Now the predicate is
   passed by hand. Last, because of what it does to inference and overloading.
7. **Errors as values.** `io_error` gives the reason apart from the failure, and to
   catch an error takes a process. A `result` type, and cleanup that is certain
   (D, idea 2).
8. **Tests beside the code**, run by `edoxa test` (D, idea 1).

Smaller gaps:

- **Numbers:** no type for exact decimals; for money there are `rational` and `rational_to_decimal`.
  See "Exact numbers".
- **Editor:** no "rename" and no "find all references".
- **REPL:** `edoxa repl` compiles again for every query (see "From the LLVM toolkit").
- **Platforms:** neither Windows nor the browser (WebAssembly).
- **HTTP client:** no keep-alive, compression or proxies.

**Design of the warnings (1).** A goal without a clause fails, and in a logic language
that may be meant. The first rule, to warn of any predicate written by cases, was
tried on the 232 programs at hand: all the reports on functions were real gaps
(`best nil _ _`), while those on predicates that were looked at were all meant (a
finished process has no step). So:

- a function is always checked, by the usual algorithm on the matrix of patterns, also
  below the top and over several arguments;
- a predicate is checked if it promises `det` or `multi`, and then a missing case is an
  error; others only with `--warn-cases`;
- a `mode` declaration silences the warning: it says that failing is meant;
- a clause with a test in its body counts as a case that is there.

Not yet: tests in bodies (`X > 0` and `X < 0` without `X = 0`), and an option to make
warnings errors.

**Design of tabling (2).** Linear tabling: a call that comes up again while it is
evaluated gets the answers found so far, and the outermost such call is evaluated again
until nothing is new. It needs no copies of stacks, so it goes with compiled code, the
trail and processes as they are. The decisions:

- the tables belong to a process: no locks, and they go with it;
- a tabled predicate must only compute, and reach no predicate that `=>` extends: the
  answers would depend on the assumptions. The compiler checks both;
- a condition in the recursion must see complete answers: checked at run time, where it
  depends on the data (`win` on a graph without cycles is right), and an error otherwise;
- the call is evaluated with new variables, so that constraints of the caller do not
  narrow the answers kept for others.

Checked against a bottom-up evaluation in Python on 1,200 random systems of rules. Not yet:
new answers only in each pass (semi-naive), which would make long chains linear; keeping
only the best answer (the shortest path); tables shared by processes; closures as
arguments; well-founded negation.

**Design of constraints (3).** The variables are ordinary `int` variables, and the
constraints stand on the trail beside the delayed equations, so backtracking removes
them and binding a variable wakes them. The compiler hands `constrain (X + Y =< 10)` to
the runtime as a term. The state is copied when it changes, not changed in place: simple,
and fast enough for hundreds of variables. What is still open in a condition, a collected
solution or at the end is an error, as for equations.

Checked against brute force on 1,650 random problems. Not yet: `real` (litres; linear
constraints with the simplex method); "either ... or" and "if ... then" as constraints;
other orders for `label`; constraints in norms, and `schedules` with limits on shared
resources by way of `cumulative`; memory of old domains in a loop that never backtracks.

### Classic programs as tests

*Status: done 2026-12-27.* Eight small programs that every language
is tried with, each a file of its own in `edoxac/examples/`, written as the reference suggests. `edoxac/tests/run.sh` runs each
in a small size, and several in a larger one. An argument gives another size.

| Program | What it tests | Larger size, by hand (macOS arm64) |
|---|---|---|
| `factorial` | basic recursion; factorial and Fibonacci | fib 35: 0.06 s |
| `ackermann` | deep recursion, the cost of a call | ack 3 11: 0.9 s; ack 3 13: 14 s, 3 MB |
| `even_odd` | mutual recursion, a name used before its declaration, last calls | 100 million steps: 0.2 s, 1 MB |
| `sieve` | loops and arrays | up to 1 million: 0.6 s, 118 MB; 5 million: 4.1 s, 423 MB |
| `binary_trees` | allocation and the collector | depth 18: 0.3 s, 90 MB |
| `n_queens` | backtracking | all solutions for 11: 0.14 s |
| `word_count` | strings, maps, files | 500,000 words (2.3 MB): 1.2 s, **1.6 GB** |
| `evaluator` | kinds, patterns, a grammar, errors as values | 20,000 nested parentheses: 0.03 s |

**What went well:** patterns, functions with `if`, grammars (`-->`) and names used before their
declaration need nothing special. Recursion that is not a last call goes 10 million deep (1.1 GB in
all); at 100 million the program stops with "stack overflow: the recursion is too deep".

**What was awkward or missing**, in the order in which it seems worth mending:

1. **Overflow:** *done 2026-12-27.* 21! was wrong, without an error (`-4249290049419214848`). It is now an error
   at run time (`--wrap-ints` and `wrap_add` ... wrap around), and `bigints` has integers of any size.
2. **Memory of `map`.** A list of numbers takes about 100 bytes for an element; `map` over it adds about
   390 more, a loop of one's own about 170. The closure in `map` is called through a variable, so `map` is
   nondet, and probably keeps what it needs to come back. It is most of the memory of `word_count`.
3. **An error that did not say what is wrong:** *done 2026-12-27.* `printf "%d" [i (length L)]` gave only
   "type error in printf(...)"; now "length is a predicate, not a function: write the goal length L X before,
   and X here" (`partial` in `typecheck.cc`, `edoxac/tests/errors/no_value.edoxa`).
4. **Small things missing in the library:** `bool` (the sieve declares a kind of its own); `length` as a
   function; lower case and classes of characters (letter, digit); a range of numbers `[A, ..., B]`.
5. **Arrays** are persistent: each `set_array` copies a path. A mutable array that one
   process owns would make the sieve faster and smaller. Designed 2026-12-28: "Buffers".

### Exact numbers

*Status: done 2026-12-27*: `bigint`, `rational` and `exact` (reference §14.13 to §14.15).

**Design of `exact`** (`edoxac/lib/exact_reals.edoxa`, written in Edoxa). A number is a goal that gives its next step
and the rest. An operation is a cube of eight `bigint`, (axy + bx + cy + d) / (exy + fx + gy + h), as Gosper
describes it. The decisions:

- a step is a term, or *bounds* on the rest: without them nothing could be computed from sqrt 2 * sqrt 2,
  whose first term can never be told. An operation puts out bounds if four steps of its inputs give no term;
- an input that ends is set to infinity;
- the corners are compared as exact fractions; the input that they differ in most is read next;
- bounds are rounded outwards, by at most an eighth of their width, to a multiple of 1/2^k (Edalat and Potts, 1997,
  warn of integers much larger than what they say): deep expressions take less than half the time;
- arctan, log and exp of a `rational` are continued fractions with positive parts only (Jones and Thron, 1980, §6.1),
  so each step is a proven bound. arctan above 1 goes by pi/2, log by powers of 2; exp puts its first steps
  together until no number is negative. Squaring e^(x/2) instead would compute it twice;
- a request gives an interval that is proven, and has a limit;
- a type of its own beside `real`, without `=` and `<`, which cannot be decided.

`cont_frac` of Hsin-Hao Yu (Python) was read as a model, not copied: its 64-bit and floating-point numbers
go wrong after some 85 terms, and an input that ends stops it.

Checked against Python on random expressions, also with the functions: the decimals, and that the interval after a few
steps holds the number. The second is needed: a wrong bound corrects itself when more is read, and the decimals do not show it.

Not yet: roots, logarithms and sines of an `exact` (Lester's reals, functions from a precision to an integer, 2012, may
suit them better); an arc tangent near 1 to a thousand places in little time; keeping the terms that were computed;
rounding a result to the nearest decimal for certain.

### Real numbers as a native type: precision by restarting

*Status: design of 2026-12-27. The examples marked "tried" ran in prototypes in Edoxa, without a change to the
compiler. Two layers: the LRT core, for the theory, done 2026-12-27 (module `lrt`, reference §14.16), and `precise`, for
speed: `limit`, `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan`, `precise_pi` and `from_exact`: steps 1 to 3 done 2026-12-28 (module `precise_reals`, reference §14.17).*

#### The LRT core

LRT (Marcial-Romero and Escardó, 2007) is PCF with a type `I` of the reals in [-1, 1] and three constructs. Edoxa
has all the rest of its grammar:

| LRT | Edoxa |
|---|---|
| nat, bool, t -> t | `int`, a type with two constructors, `->` |
| variables, constants, (+1), (-1), (= 0), if | the same or `+`, `-`, `=`, `( C -> P ; Q )` |
| λx:t.P, application, Y | `x\ P`, application, recursion |
| I | `unit`, new |
| cons[a,b](P) | `cons [A, B] P R`, new: R is the image of P under the increasing affine map of [-1, 1] onto [A, B] |
| tail[a,b](P) | `tail [A, B] X`, new: the left inverse, cut off at -1 and 1 |
| rtest l,r (P) | `rtest L R X S`, new: S is `left` if X < R, `right` if X > L; between them both are solutions |

- **P in `cons` is a goal** (`unit -> o`), run only when it is needed: LRT is call by name, and its programs have no base
  case. `evaluate G Eps` allows so many `cons`, one inside the other, and starts again with twice as many if the interval is
  still too wide. This is the scheme of Marcial-Romero, Hernández et al. (2014), but with the number found by trying.
- **Too few is not failure:** see decision 1 below. But here the whole run must not stop either: in the average of x and an
  average, the inner number is known to N bits, the outer `cons` uses up one with each step, and no N is enough. So the
  nearest `cons` ends there and keeps [A, B], which is what LRT says of `cons` of an undefined program. It runs P as a process,
  since an error ends all of a process. 4,000 `cons`, one inside the other, take 0.3 s.
- **The rules.** (1) cons of cons is the composition of the affine maps; (3) to (5), tail of cons, are the
  cut-off inverse; (10) and (11) are the two solutions of `rtest`; the others are those of the language. Rule (6), a tail
  that needs more of its argument, is the next run of `evaluate`.
- Tried: `faverage` of the papers, clause by clause; it gains one bit with each `cons`. For 1/4 and 1/4, `findall`
  goes four ways and finds one interval, which is what the papers prove: many paths, one number.
- **For a proof:** whether the adequacy theorem of LRT holds for this reading, with `rtest` as a relation.

#### `precise`, for speed

**Why a second type.** `exact` gives terms and proven intervals, but does not store them: a number that is used twice is
computed twice. The logistic map, x := 4x(1 - x) from 43/64, uses x twice in each step. To 6 places:

| Steps | `exact` | prototype |
|---|---|---|
| 15 | 16.5 s | < 0.1 s |
| 60 | not feasible: the time doubles with each step | 0.001 s |
| 1,000 | | 0.1 s |
| 3,000 | | 2.8 s |

`exact` also has no roots, logarithms or sines of its own numbers. It stays, for continued fractions.

**The idea.** A `precise` is an interval that holds the number, with ends n/2^k, computed at once and rounded outwards. The
whole computation runs with a fixed number of bits. If they do not suffice, it is stopped and run again with twice as many
(iRRAM's method). Repeated doubling costs little more than the last run alone. The language around it is that of LRT
(Marcial-Romero and Escardó, 2007): reals, and a test that may answer either way where both answers are right.

```edoxa
type orbit  int -> precise -> precise -> o.
orbit N X R :- ( N = 0 -> R = X ; orbit (N - 1) (4 * X * (1 - X)) R ).

main :- approximate (R\ orbit 1000 (precise_ratio (ratio 43 64)) R) (ratio 1 1000000) = between Lo Hi, ...
```

**Names** (module `precise_reals`)

| Name | Meaning |
|---|---|
| `precise N`, `precise_ratio Q`, `from_exact X` | an `int`, a `rational`, an `exact` |
| `+` `-` `*` `/` `~` `abs` `min` `max` | |
| `limit F` | the number x with abs (F n - x) =< 2^-n for all n; F is a function from `int`. The caller answers for the bound |
| `sqrt` `exp` `log` `sin` `cos` `arctan`, `precise_pi` | of any `precise` |
| `below X Y` | true if X < Y, false if X >= Y; if the bits do not tell, the run stops and starts again |
| `rtest L R X S` | for L < R: S = 0 is a right answer if X < R, S = 1 if X > L; between them either. It never runs for ever |
| `approximate G Eps` | G is a predicate of one `precise`; the result is an `enclosure` no wider than Eps, or `unknown` at the limit of bits |

**What it means.** Read G over the real numbers, `rtest` as a relation and `limit` as the limit. If `approximate G Eps` is
`between Lo Hi`, there is a real x in [Lo, Hi] for which G holds. If G ends on every such reading, never
compares equal numbers with `below` and never divides by zero, some number of bits suffices. This is what a correctness proof has to show, and what tests can check.

**Decisions**

1. *Too few bits is not failure.* It would be natural to let the goal fail and to backtrack to more bits, but `not` and
   `else` would take the failure for "false". Tried: 1/3 < 1/3 + 2^-200 cannot be told with 64 bits, and
   `( not (below X Y) -> ... ; ... )` must not take the first branch. So the run is stopped as a whole. An
   error in a process does just that: `approximate` runs G as a process and starts it again. Failure keeps its
   meaning: G is false.
2. *The number of bits is a clause.* `precision 64 => G` holds inside G only, may be nested, and functions see it (tried).
   Nothing has to be passed on. It is private in the module, or a result could depend on it.
3. *`rtest` gives S and does not check it.* With few bits it may find only one of two right answers, so
   `not (rtest L R X 0)` proves nothing: a call with S known is an error. If the interval reaches over all of
   [L, R], neither answer is proven, and the run starts again (the prototype wrongly fails there). For the same
   reason `findall` promises only answers that are right, not all of them.
4. *G only computes.* It is run several times, so it must not print, send or read. The compiler refuses such a goal
   (reference §14.17). G cannot bind variables outside: the answer is the interval.
5. *Equal numbers.* `below X X` starts again until the limit of bits, and the answer is `unknown`: equality cannot be decided.
   `=` on two `precise` is refused, by the declaration `incomparable precise.` (reference §13.10).
6. *The form of an interval:* a middle and a small error with one exponent, (M ± R) 2^E, where M is a `bigint` and R an `int`.
   A product is then one large multiplication instead of four, and very large and very small numbers keep their digits. The
   prototype has two ends and a fixed point, and loses both advantages.

**Steps**, each with its own tests

0. *Done:* the LRT core as module `lrt`, with `average`, and with Plume's product, quotient, `limit` and numbers M * 2^E for the
   whole line. The logistic map from 43/64 to 7 places, 10 steps: 32 s. A `cons` costs about 40 µs, half of it for giving the stack of
   its process back to the system (`freeStack` in `runtime/context.cc`), which could be done less often. Not done: Plume's
   transcendental functions.
1. *Done:* `shift` and `bit_length` of a `bigint`.
2. *Done:* `precise`, the operators, `approximate`, `below`, `rtest`; the logistic map as an example (60 steps in 0.001 s,
   3,000 in 0.3 s). Otherwise than planned: `rtest` gives `left` or `right`, as in `lrt`, and may be called with S known; the error R is
   a `bigint` of at most 32 bits; a number that says next to nothing (wider than 1 and than half of itself) stops the run, or its
   exponent would grow beyond all bounds.
3. *Done 2026-12-28:* `sqrt`, and `limit`, which takes the largest n for which F n is known to 2^-n with the bits there are
   (it needs a process for each n it tries, since F may stop for too few bits). `exp` by its series, with the argument halved about √P times and the result
   squared as often; `log` from an uncertain value with a third of the bits, corrected by one `exp` with all of them. Both to 10,000 places
   in about 1 s. `sin` and `cos` in the same way, by doubling the
   angle, so that they need no pi. `arctan` as `log`, by one sine and cosine; `precise_pi` by Gauss and Legendre with Salamin's bound for
   the error (Machin's formula took 18 s for 10,000 places, this takes 0.6 s); since 2026-12-29 as `arctan`, see step 12. `from_exact`, by `enclose`.
4. *Done 2026-12-28:* `=` on `precise`, `exact`, `unit` and `line` is refused, by a declaration for any kind: `incomparable t.`
   (reference §13.10); when the program is compiled if both sides certainly have a value, else when it runs. Goals of `approximate`, `evaluate` and
   `evaluate_line` that do more than compute are refused (`repeats p.` in the library, `edoxac/src/check/repeats.cc`; reference §14.17).
5. Measured against iRRAM 2026-12-28 (`dokumentation/lrt-in-edoxa.pdf`, section 8): the need is there.
   *Done 2026-12-28:* the integers (`runtime/mag.h`, tested against GMP by `tests/mag_test.cc`): 64-bit limbs, recursive division, a square root and a gcd
   for long numbers. 10,000 steps of the logistic map: 5.6 s before, 0.8 s now, iRRAM 0.15 s.
   *Done 2026-12-28:* the operations of a ball in C++ (`runtime/bigint.cc`; `tests/ball_test.edoxa` has them in Edoxa and compares). 60 steps: 0.3 ms
   instead of 1.5, 1,000 steps 3.4 instead of 15; now 3 to 4 times slower than iRRAM on the map, 0.5 to 11 times on the constants. The precision stays in a
   clause: looking it up takes about 5% of the time.
6. *Done 2026-12-28:* binary splitting with bit-burst (Brent and Zimmermann, *Modern Computer Arithmetic*, §4.9) for `exp`, `sin`, `cos`, and so for `log` and `arctan`, at
   every length; the proof of the bound and the tests are in the paper, section 8.3. 10,000 places: e 9 ms instead of 57, sin 1 12 instead of 154, log 2 35 instead
   of 112, arctan 1/3 55 instead of 218. Rectangular splitting (§4.4.3) is not needed any more.
7. *Done 2026-12-28:* a number theoretic transform for products, see "Buffers", steps 4 and 5. Toom-Cook 3 was tried in a simple
   version, which gained nothing below 250,000 bits. *Done 2026-12-29:* a careful version does (`mulToom` in `edoxac/runtime/mag.h`): from 50 limbs on, for numbers
   of similar length too, with the steps of Bodrato (2007), the division by 3 without a quotient, and all of the interpolation in one pass. Products of 13,000 to
   67,000 bits take 11 to 25% less time, squares 14 to 27%; e, log, sin, arctan and pi with 10,000 places 10 to 15%. The transform now starts at about 1200 limbs
   (77,000 bits) instead of 700. *Done 2026-12-29:* the innermost loops of sums and of products
   by one limb, in assembly for ARM64, four limbs at a time with the carry of the processor (`addFours`, `addMulFours` in `mag.h`): 0.8 and 1.2 cycles for a limb instead
   of 2.8 (M3). Products of 13,000 to 133,000 bits take about half the time, as do all quotients from 6,600 bits on; at 10,000 places the functions 25 to 40% less. The
   thresholds are now 28 limbs for Karatsuba (56 for squares), 90 for Toom-Cook 3, about 5,000 to 6,000 for the transform (paper, section 8.3). On other processors the loops in C++
   stay, with thresholds of their own. *Done 2026-12-29:* a faster transform for ARM64
   (`edoxac/runtime/transform_fp.h`), as in fft_small of FLINT: modulo three primes just below 2^50, with doubles and fused multiply-add in vectors of two, all remainders
   exact (the bounds are at the top of the file). A digit is a limb. About 3 times as fast as the one modulo 2^64 - 2^32 + 1, which stays for other processors and for
   more than 33 million bits; it starts at about 900 limbs (58,000 bits). 1.1 million bits: 1.7 ms instead of 3.4, as GMP (paper, section 8.3). *Done 2026-12-29:* the
   innermost loops for x86-64 too, with plain `mul`, so for every such processor. llvm-mca predicts 1.8 cycles for a limb of a product on Skylake and Alder Lake, 2.6 to 3.0 on
   Zen 2 to 4, and 1.0 to 1.3 for one of a sum. That is no measurement, and the thresholds are those of the M3. Found on the way: without `volatile`, g++ left out loops whose carry
   is not used, for ARM64 as well (products were wrong; not with clang, which `make` uses). *Open:* to measure on real x86 machines, and `mulx`, `adcx`, `adox` there; the transform
   with doubles for AVX2; lengths 5 * 2^m; Toom-4.
   *Done 2026-12-29:* division by Newton's method (`divNewton`, `inverseNewton` in `mag.h`): products modulo B^L - 1, transforms that are kept (`Cyclic` in both transforms),
   the quotient in two or three blocks. Used from 1,000 to 1,300 limbs (65,000 to 80,000 bits) on, for any shape as an estimate says (`newtonBlock`). 1.1 million bits: 4.4 ms
   instead of 9.5, GMP 5.3; from about 2,000 limbs on faster than GMP (paper, section 8.3). The loops in assembly are now raw strings, one instruction in a line.
   *Done 2026-12-29:* its proof in Lean (`proofs/EdoxaProofs/Newton.lean`), from Newton's step to the quotient in blocks, with all that is cut off and with the products modulo B^L - 1; the transforms
   are not part of it.
   *Done 2026-12-29:* the proof in Lean that the transform with doubles makes no error of rounding (`proofs/EdoxaProofs/Doubles.lean`): the bounds of all steps, and `join`. The model gives the same
   doubles as the C++ code. *Remaining:* that the same program with whole numbers gives the coefficients of the product (roots of unity).
   *Idea for other processors (tried on the M3, not built):* the four inner loops with `unsigned _BitInt(256)`, one text for all processors: 0.39 and 0.44 ns for a limb of a
   sum and a product, in assembly 0.19 and 0.31. Needs `-Xclang -fexperimental-max-bitint-width` and LLVM's clang on ARM64, and g++ was not tried.
   *The same directly in LLVM IR (tried 2026-12-30, not built;* [limbs.ll](dokumentation/prototypes/limbs_ir/limbs.ll)*):* numbers of 256 and 320 bits, so the carries need not be named, and neither a flag of clang nor g++ matters. One text of 60 lines gives code for ARM64, x86-64, RISC-V,
   POWER, s390x, LoongArch and WebAssembly. On the M3, ns for a limb: product 0.38 (assembly 0.31, C++ 0.73), sum 0.27 (0.18, 0.73); 4,000,000 random cases right. llvm-mca for x86-64: 2.0 cycles for a limb of a product on Skylake, 4.0 on Zen 4
   (our assembly 1.8, and 2.6 to 3.0). On the other processors nothing was run. So: assembly stays for ARM64 and x86-64, and this would be the loops for all others, in place of C++. Whoever builds the runtime needs `llc` of LLVM, which `edoxac` needs anyway.
   *Where LLVM IR loses time (2026-12-30, M3):* at the edge of the block. IR has no carry flag, so LLVM moves the carry into a register and back each time round, and with 320-bit numbers it adds twice, once for the carry and once for the number. Written as one chain of
   `llvm.uadd.with.overflow.i64`, a sum of 48 limbs takes, in ns for a limb: 0.36 with 320 bits, 0.29 with blocks of 4, 0.23 with 8, 0.19 with 16; assembly 0.18. So: longer blocks, not another language.
   *The product (2026-12-30;* [chains.py, chains.cc](dokumentation/prototypes/limbs_ir/)*):* a chain for the lower halves, one for the upper halves with the limb carried in, blocks of 4. M3, ns for a limb of 16 / 48 / 192: 0.35 / 0.31 / 0.32, assembly 0.30 / 0.30 / 0.32, 320 bits 0.39 / 0.37 / 0.37.
   Blocks of 8 are as fast if `clang` compiles them, and up to twice as slow if `llc` does: the order of the instructions is LLVM's choice. 2,400,000 cases right. Other processors, not run: cycles for a limb by llvm-mca, instructions where it was not used:

   | | product, C++ | 320 bits | chains of 4 | sum, C++ | 320 bits | chains of 8 |
   |---|---:|---:|---:|---:|---:|---:|
   | Skylake, cycles | 8.0 | 2.0 | 2.0 | 8.0 | 1.3 | 1.9 |
   | Zen 4, cycles | 3.0 | 4.0 | 2.7 | 2.6 | 2.2 | 1.8 |
   | RISC-V, instructions | 14.0 | 18.3 | 15.5 | 12.0 | 13.3 | 8.8 |
   | POWER9, instructions | 10.0 | 9.5 | 9.8 | 8.0 | 5.8 | 4.6 |
   | s390x z15, instructions | 13.0 | wrong | 11.3 | 12.0 | wrong | 13.8 |

   So the product with chains of 4 is the best or near it nearly everywhere; on RISC-V, which has no carry flag, it brings nothing. For the sum no form is best everywhere: LLVM does not find the carry of s390x in a chain. The form with 320 bits is *wrong* on big-endian processors such as s390x: it loads four limbs as one number, and there the first limb would be the upper one. The chains load limb by limb and are right.
   What keeps Edoxa itself from other processors is not the loops, which have a C++ version, but the switch between processes in `edoxac/runtime/context.cc`: assembly for ARM64 and x86-64, and an `#error` for all others. Assembly stays for ARM64 and x86-64. To be built when there is a processor of another kind to run it on.
   *Against GMP 6.3.0 on the M3, 2026-12-30* (time / time of GMP; random numbers of n limbs of 64 bits, quotient of 2n by n, root of 2n):

   | Limbs | product | square | quotient | gcd | root |
   |---:|---:|---:|---:|---:|---:|
   | 1 | 1.1 | 1.1 | 1.0 | 2.4 | 7.0 |
   | 10 | 1.5 | 1.7 | 1.7 | 1.3 | 4.9 |
   | 100 | 1.1 | 1.1 | 1.1 | 2.1 | 2.4 |
   | 1,000 | 0.9 | 0.9 | 1.0 | 3.3 | 1.1 |
   | 3,000 | 0.8 | 0.8 | 0.8 | 5.0 | 1.1 |
   | 30,000 | 0.7 | 0.8 | 0.7 | | 0.8 |

   *Open, by weight:* the gcd of long numbers, for `rational` (a half-gcd, Möller 2008: quasi-linear); roots of short numbers; products of 4 to 30 limbs.
8. *Done 2026-12-28:* `approximate` takes the number of bits for the next run from the width that the last one has reached, and doubles it only if a run stopped (`more_bits` in the library; `edoxac/tests/precise_bits_test.edoxa`).
   10,000 places: √2 0.41 ms instead of 1.45, π 5.2 instead of 21.9, arctan 1/3 12 instead of 52 (paper, section 8.3). The logistic map gains nothing: its runs stop on the way.
9. *Done 2026-12-28:* literals, `4 * X * (1 - X)` and `0.1` for 1/10, by a declaration for any kind, `literals precise, decimal.` (reference §13.11; `literal` in `edoxac/src/check/typecheck.cc`; `edoxac/tests/literals_test.edoxa`,
   `tests/errors/literals*.edoxa`). A literal is an `int` or a `real` wherever that reading is possible, so older programs keep their meaning. *Done 2026-12-29:* for `bigint`, `rational` and `exact` too,
   and whole numbers of any length: the lexer keeps the digits of a number beyond 64 bits (`Term::isInt`), and a function `string -> t` in `literals` makes a number of them, or else the one for
   decimal numbers (`edoxac/tests/number_literals_test.edoxa`, `tests/errors/number_literals.edoxa`). Not declared for `line`.
10. *Done 2026-12-28:* printing. `print` shows `between Lo Hi` as `1.41421356 +- 5e-9`, one number as `5` or `3/8` (`showInterval` in `edoxac/runtime/bigint.cc`; reference §14.15); `precise_to_decimal G N` gives N places. `edoxac/tests/intervals_test.edoxa`
   checks that 5,520 intervals lie inside of what is shown. Recognised by the name `between` with two rationals, so another type with such a constructor is shown in the same way.
11. *Done 2026-12-28:* a trial run for computations that stop (`trial` in the library, `roundTrial` in `edoxac/runtime/bigint.cc`; a negative number of bits asks for it). After the run with 64 bits has stopped, the goal runs once with 64 bits while the error
   may grow without end; the width says how many bits to try, and nothing else. It gives up at `below`, `rtest`, `exp`, `log`, `sin`, `cos`, `arctan`, `limit`. The logistic map, 10,000 steps: 190 ms instead of 576, iRRAM 152; 3,000 steps 17 instead of 27 (paper, section 8.7).
   Growth factors below 2 were calculated and bring nothing on average.
12. Soundness of `precise`, in Lean without Mathlib, for every ordered field (`proofs/EdoxaProofs/Ball.lean`; `sh proofs/check.sh` also compares the model with the runtime on random balls). *Done 2026-12-28:* rounding, `+` `-` `*` `/`, `abs`, `below`, `rtest`, expressions made of them, and that no exponent overflows.
   The last found an error: `1 / (2^(2^63) + 1/3)` was `3.000 +- 0.008`; exponents are limited to about 2^62 now. *Done 2026-12-28 too:* `min`, `max`, `sqrt`, compared with the text of the library itself. *Done 2026-12-29:* `limit` and the loop of `approximate` (`proofs/EdoxaProofs/Loop.lean`): the answer is right whatever the trial run says, and the loop ends. *Done 2026-12-29 too:* `exp` with its series and binary splitting (`proofs/EdoxaProofs/Exp.lean`), for every function with e(x+y) = e(x)·e(y) whose values for abs x <= 1 are the limits of 1 + x + ... + x^n/n!; 10,000 results of `exp` and 5,000 of `exp_pieces` agree with the library. *And* `log` (`proofs/EdoxaProofs/Log.lean`), where nothing is assumed of the first guess; 5,000 results agree with the library. *And* `sin` and `cos` (`proofs/EdoxaProofs/Trig.lean`), for every pair of functions with the formulas for sums, sin odd, cos even, cos 0 = 1 and the series of sin for 0 < x <= 1; 10,000 results of `sin` and `cos` and 10,000 of `sin_pieces` agree with the library. *And* `arctan` (`proofs/EdoxaProofs/Arctan.lean`), from the formulas for sums alone, without a derivative; 10,000 results of `arctan` and 5,000 of `arctan_near` agree with the library. *And* π (`proofs/EdoxaProofs/PrecisePi.lean`), which is computed in the way of `arctan` for this, since the bound of Salamin for the arithmetic-geometric mean needs elliptic integrals: 10.9 ms instead of 4.5 for 10,000 places. So all functions of `precise` are proved. *And* that no sum of exponents, places or terms inside of the functions overflows 64 bits (`proofs/EdoxaProofs/Fits.lean`), for up to 2^20 bits; for this `sin`, `cos` and `arctan` of a tiny number take a short way, x +- x^3 and 1 +- x^2 (`edoxac/tests/precise_extremes_test.edoxa`). *And* `from_exact` with the arithmetic of `exact` below it (`proofs/EdoxaProofs/Gosper.lean`): if the steps of a number are right, its ball holds it. That they are right is proved for rationals, square roots, and sums, differences, products and quotients of numbers with right steps; 6,250 results of `enclose` and `from_exact` agree with the library. *Open:* that the continued fractions of `exact_e`, `exact_pi`, `exact_arctan`, `exact_log` and `exact_exp` have the values they are named after.

**How to check it**

- every interval holds the number, with few bits too, compared with Python at 100 digits more: the test that found the
  wrong roundings of `exact`, which the decimals did not show;
- `exact` and `precise` agree where both can compute;
- deliberate errors in copies of the module are noticed;
- time against iRRAM on the same computer: the logistic map of Marcial-Romero, Hernández et al. (2014). Measured 2026-12-28, see step 5.

**Limits.** A loop that runs until two equal numbers differ does not end. Bits that suffice for one part are used for
all. A wrong bound given to `limit` gives a wrong interval: only a proof can exclude it.

**Open, to decide**

- *Native parts.* The grammar is that of the language, so steps 0 to 3 need no change to the compiler. The checks of step 4 and the
  literals of step 9 are in the compiler.
- *The names* `precise`, `below`, `approximate`; or those of LRT.
- *What is new here?* Real PCF, LRT, ERC (Park et al., arXiv 1608.05787) and Clerical (Bauer, Park and Simpson, arXiv 2409.11946) are
  functional or imperative. One search found no logic language with exact reals; that needs a proper review of
  the literature. A candidate: answers of `rtest` as solutions of a relation, with failure kept apart from too few bits.

### `creal`: real numbers that can be kept

Designed 2026-12-29; all five steps are done (reference §14.19). *Computable reals*, for the name: `exact` is taken by the continued fractions, and `ereal` means the reals with +∞ and -∞ elsewhere.

**Why.** `precise` computes without floating point, but only inside of `approximate`: a `precise` is an interval with a fixed number of bits, and has no meaning
outside of the run. So √2 cannot be made in one place, put into a list, and asked for 50 digits in another. A `creal` can. It is the number itself, that is, how to
compute it. `precise` stays, as the engine below it and for long loops.

```edoxa
accumulate creals.

main :-
    X = sqrt (creal 2) + exp 1,              -- computes nothing; sqrt 2 alone could also be a precise
    Xs = [X, X * X, 0.1],                    -- a value like any other; 0.1 is 1/10
    print (digits X 50), nl,                 -- computes, with as many bits as it takes
    ( compare_within X 4.13 (ratio 1 1000) = less -> print "below 4.13" ; print "not below, or too close" ), nl.
```

**Names** (module `creals`)

| Name | Meaning |
|---|---|
| `4`, `0.1`, `creal_ratio Q`, `from_exact X` | exactly the number that is written (`literals`, reference §13.11), a `rational`, an `exact` |
| `+` `-` `*` `/` `~` `abs` `min` `max` `sqrt` `exp` `log` `sin` `cos` `arctan`, `creal_pi` | as for `precise`; they compute nothing |
| `limit F` | F is a function from `int` to `creal`; the bound is that of `precise` |
| `number G` | the number for which G holds, G a predicate of one `precise`: a whole loop as one number |
| `precise_of X` | X as a `precise`, inside of `approximate` |
| `approximation X Eps` | an `enclosure` no wider than Eps, or `unknown` |
| `digits X N` | N decimal places as a text, wrong by less than one unit of the last one |
| `compare_within X Y Eps` | `less`, `greater`, `near` (no further apart than Eps), or `undecided`, as for `exact` |

**What it means.** A `creal` stands for one real number, or for none, as 1/0 does. Every answer is true of that number. There is no `<`: for equal numbers it could not
end. `=` between two of them is an error (`incomparable creal.`), and so is sorting.

**Decisions**

1. *A number is a graph, not a tree.* Each operation makes a node with its operands. A node that is used twice must be computed once, as the logistic map shows, from 43/64 to 6 places
   (prototype in Edoxa, 2026-12-29; time of a request with the making of the nodes):

   | Steps | without a slot | with a slot in each node | `precise` |
   |---:|---:|---:|---:|
   | 10 | 1.7 ms | 2.1 ms | 1.2 ms |
   | 15 | 85 ms | | |
   | 18 | 671 ms | | |
   | 1,000 | not feasible | 8.9 ms | 6.7 ms |
   | 3,000 | | 26.5 ms | 20.4 ms |
   | 10,000 | | 212 ms | 200 ms |

   So the graph costs about a third where numbers are short and 6% where they are long. (Single runs; the first line includes warming up.)
2. *The node is an object of the runtime*, a handle like a buffer, with the formula and the slot in it. The design had only the slot there and the node as a structure. That would have failed: a process and a channel get a copy
   of their terms, and a structure that is used twice is copied twice (measured: 20 levels 24 ms, 22 levels 155 ms). The prototype did not show it, since it made its nodes inside of the run. Copying stops at a handle. A logic variable
   as the slot is not possible either: a process takes no goal with unbound variables, and a channel no such message.
3. *What a slot holds:* a ball, and the number of bits it was computed with. A request for P bits may use a ball made with P bits or more. The ball is computed first and stored in one step, and one with fewer bits never replaces one with more. So a process that is stopped
   leaves nothing half done, and two processes that compute the same node store two right answers, one after the other.
4. *The trial run* (step 11 above) needs slots as well, or its time would double with each step. But its balls prove nothing. They have a slot of their own in the node, which is read only by a trial with
   the same number of bits. **This is the one place where a mistake would give wrong answers**, so it gets a test and a theorem of its own.
5. *Memory.* 10,000 nodes with 20,000 bits each are 25 MB. When a request ends, the slots that it has filled are emptied, except the one of the number that was asked for. So the same question again costs nothing, and
   fewer digits cost nothing. More digits mean a new run, from the bits of the last one on.
6. *No recursion over the graph.* 10,000 nodes in a chain overflowed the stack of a process (64 MB) in the prototype. The nodes are first put into an order in which operands come first, and then computed in a loop.
7. *The nodes name their operation* (`plus X Y`, `root X`) instead of holding a function of `precise`. So a number can be printed as a formula, written with `to_json` and sent to another machine, with new, empty slots. Only `number G` and
   `limit F` hold code, and cannot be sent.
8. *Answers are right, but not unique.* After a request for 1,000 digits, `approximation X (ratio 1 10)` may give a narrower interval than before it. In one process this is the same in each run of the program. If several processes
   share a number, the interval may depend on which one was first. To avoid this, a slot could keep only the number of bits, and each request would compute once more; the first version keeps the ball.
9. *No simplification.* `X - X` is computed, and is an interval around 0. Whether two formulas are equal cannot be decided, and rules for some of them would only surprise.

**Steps**, each with its own tests

1. *Done 2026-12-29:* the node in the runtime (`edoxac/runtime/nodes.cc`: make, formula, look up, store, empty), with the rule for negative numbers of bits, so no library code can get it wrong. `edoxac/tests/nodes_test.edoxa`, also with the collector at
   every opportunity and with 8 workers; four deliberate errors are noticed. Filling a node counts as computing (`computes` in `edoxac/src/check/checks.cc`). For step 2: `incomparable` needs a kind with a constructor, so a `creal` is a private constructor around a node.
2. *Done 2026-12-29:* the module (`edoxac/lib/creals.edoxa`) with `+` `-` `*` `/` `~` `abs` `min` `max`, literals, `precise_of` (planned as `value`), `approximation`, `digits`, `compare_within`. The order of the nodes and the cleaning after a request are in
   `edoxac/runtime/nodes.cc`; the runs are those of `approximate` (`graph_approximate` in `edoxac/lib/precise_reals.edoxa`). An int is computed once for all runs, trials too: its ball is a point. A number that was asked for itself keeps its ball also when a later request
   cleans below another one. Measured (medians of 7; making the nodes included): 60 steps 0.50 ms (`precise` 0.31), 1,000: 5.9 (3.5), 3,000: 28 (18), 10,000: 236 (187), so 1.6 and 1.26 times; the goals were 2 and 1.2. A sum of 1,000,000 terms, 2,000,000 nodes, takes 2.5 s and up to 1.8 GB.
   An int takes about 150 bytes, by the layout of its objects. 3,000 random graphs (57,000 numbers, three widths each) agree with exact rationals; `edoxac/tests/creals_graphs_test.edoxa` has 60 of them. Four deliberate errors in the slots are noticed, among them both ways to mix up trial and proven balls.
3. *Done 2026-12-29:* `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan`, `creal_pi`, `limit`, `number`, `from_exact`. `number` and `limit` are declared `repeats`, so arguments that do more than compute are refused. The formula of `limit F` holds the function: numbers that F
   takes from outside are computed when F asks for them, not in the order of the nodes. 900 numbers from random formulas agree with `bc` to 35 places. A chain of 100,000 `sqrt (X + 1)` takes 0.37 s (`precise` 0.21), 10,000 `sin (X + 1)` 0.29 s (0.28), 10,000 digits of pi 6.4 ms (6.3).
4. *Done 2026-12-29:* printing (`showCreal` in `edoxac/runtime/nodes.cc`). `print X` shows the formula as Edoxa writes it, cut at the greatest depth with which it has at most 200 characters. It computes nothing. 898 printed formulas were compiled again, and gave
   the same 35 digits. Not done: `to_json` of a `creal` (decision 7), which stops with an error.
5. *Done 2026-12-29:* the proof in Lean (`proofs/EdoxaProofs/Graph.lean`): whatever any number of processes have looked up, computed, stored and emptied, in any order, each ball that a run with p > 0 bits has for a node holds its number, and nothing below was divided by 0 (`reach_sound`). What a trial stores is any ball at all there.
   So `approximation` is right (`request_sound`) and ends if its runs do (`request_ends`), and `less`, `greater`, `near` are true (`compare_sound`). Assumed: the functions such as `exp`, as for `precise`; that loading and storing a slot are atomic. The rules of the slots are compared with `edoxac/runtime/nodes.cc` on 5,000 random sequences of 40 steps
   (`proofs/slots.edoxa`), which notice four deliberate mistakes. Not modelled: the order of the nodes, `digits`, and the text of `by_formula`.

**When it is good enough.** 10,000 steps of the map take at most 1.2 times the time of `precise`, and 60 steps at most twice; a chain of 1,000,000 nodes does not overflow; a million small numbers in a list take less than 200 bytes each.

**How to check it**

- random formulas, with nodes used several times, compared with `precise` and with Python at 100 digits more;
- the same request before and after requests for more and for fewer digits, and from several processes at once;
- a deliberate error in the rule for the trial is noticed;
- `approximate` refuses nothing that only reads a `creal`: filling a slot must not count as an effect (reference §14.17).

**Limits.** A graph takes memory for each operation, so a loop of a billion steps belongs into `number G`. A formula keeps all its operands alive. `compare_within` needs an Eps: nobody can always say whether two such numbers are equal.

**Decided 2026-12-29:** `creal` is accumulated like the other number types; whether it is known without that is decided once it has proved itself. Point 8 stands: a slot keeps the ball.

### LRT as the language of real numbers

*Status: design of 2026-12-29, with a prototype in Edoxa (`dokumentation/prototypes/native_lrt`); the library and the runtime are not changed. The theorems below are aims, not
results. That the amendments are new has not been checked in the literature.*

**The aim** (the user's, 2026-12-29): exact real arithmetic native in Edoxa, based on LRT, that is on Real PCF with the sequential test `rtest` in place of the parallel conditional. Today LRT
is a module of its own (`lrt`), faithful and slow, and `precise` and `creal` are fast but have only `rtest` from it. The two are to become one: **LRT is the language, `precise` the
engine, `creal` the memory.**

#### What has to change in LRT

The types, λ, recursion, `cons`, `tail` and `rtest` stay. Four things are added:

1. **Operations as constants.** In LRT a sum or a product is a program of `cons`, `tail` and `rtest`, which gains a bit with each step and asks several times for each part. New: a constant f for each continuous
   function of the library, with a function F on intervals: x in J implies f(x) in F(J), and F(J) becomes as small as one likes when J does. They add speed, not meaning.
2. **The number of bits is part of the evaluation.** LRT has small steps, each of which makes the interval a little smaller. New: M ⇓ₙ J, "M is in the interval J, no wider than 2⁻ⁿ", where every rule says how many bits
   it asks of its parts, and may round outwards. With H = (b - a)/2:
   - `cons [a, b] M` ⇓ₙ [a, b] if b - a ≤ 2⁻ⁿ, *without running M*; else M is asked for n + log₂ H bits, fewer than n;
   - `tail [a, b] M` asks for bits until what is left after cutting off is no wider than 2⁻ⁿ. n - log₂ H bits are always enough, but M may be unable to give them where fewer suffice (found by the proof of completeness, step 4); f(M) asks for k bits, with k as large as F needs;
   - `rtest l r M` asks for 0, 1, 2, ... bits, until J is below r or above l, and never for more.
   LRT's rule that a `cons` of a `cons` is one `cons` stays, as the way to remember how far a number has come.
3. **Sharing, with remembered choices.** LRT is call by name: a variable that is used twice is computed twice, and if there is an `rtest` in it, it may be two different numbers. New: `let x = M in N`, where x is *one* number.
   Then a computation may be repeated with more bits, but **its choices may not be made again. The choices are remembered, not the precision.** Each `rtest` inside a number has a place σ for its answer. The first evaluation that
   decides it writes it down, and all later ones read it. This is right, for the answer says something true about its argument, and that argument is one number too.
   For fixed choices σ, a program is one number, ⟦M⟧σ; the set of values that LRT gives it is made of these.
4. **`limit` and the whole line.** `limit F`, where F n is wrong by at most 2⁻ⁿ, asks F (n + 1) for n + 1 bits. An endless chain of `cons` is a special case of it. The type is the whole line; [-1, 1] is a part.

**The grammar** (`+` marks what is new)

```text
  Types       s, t ::= nat | bool | real | s -> t        + real, the whole line, for I
  Programs    M, N, P ::=
        x | \x:s. M | M N | Y M
      | n | true | false | (+1) M | (-1) M | (=0) M | if P then M else N
      | cons[a,b] (M) | tail[a,b] (M) | rtest l,r (M)
+     | q                     a rational number
+     | f (M1, ..., Mk)       f one of + - * / min max abs sqrt exp log sin cos arctan pi
+     | let x = M in N        x is one number, with its choices; M : real
+     | limit (M)             M : nat -> real
  a, b, l, r, q are rational; -1 =< a =< b =< 1, a < b for tail, l < r
```

`cons` cuts its argument to [-1, 1] first, for `real` is the whole line: only so is `cons[a,b] (M)` in [a, b] whatever M is, and may be answered without running M. The grammar of Edoxa does not change: these are names,
and `let` is `X = ...`.

**Theorems to aim at**

- *Soundness.* If M ⇓ₙ J with the choices σ, then ⟦M⟧σ is in J, and is one of the values that LRT allows for M.
- *Coherence.* All answers that one number ever gives, for any n, in any order and from any processes, hold one and the same real number.
- *Completeness.* If M converges strongly in the sense of the LRT paper, then for each n there is an answer. No budget is needed, and no condition on it: the draft in section 7 of the paper needs both.
- *Conservativity.* A program of LRT without `let` and without the new constants has the same values as before. With `let` it has some of them, and all if no `rtest` is under a variable that is used twice.

What this costs: the adequacy proof of the paper is for small steps and call by name, and has to be done again for ⇓ₙ and for `let`. The powerdomain (Hoare's) stays; `let` is its usual extension of functions to sets. The
engine half of soundness is proved in Lean already, operation by operation (`proofs/EdoxaProofs/Ball.lean` and the others).

One point is open: f(M) may ask for more bits than its caller needs. For a real number this costs time only. For a program that is only partly defined it could run for ever where LRT answers; so f must look first at
what is known without asking.

#### What the prototype shows

- **The difference from LRT is gone** (counterexample M of section 7 of the paper): `rtest 0 1/2 (cons [-1, -1/2] Ω)` answers `left` at once; before, there was no answer within 25 s.
- **No budget and no starting again.** A number is asked once, for the bits that are needed.
- **Asking for too much does harm, so the bits must be exact.** With a single bit too many in the rule of `tail`, `product` never ended; with `rtest` asking for its bits at once instead of one by one it was the same danger.
- **480 answers** for 240 random programs of `average`, `product`, `negate`, `cons`, `tail` with nested and shared numbers hold the exact rational, and are as narrow as asked.

The logistic map as z := 2z² - 1, written `tail [0, 1] (z * z)`, to 20 bits (whole programs, best of up to three runs, on the M3):

| Steps | `lrt` today | prototype, `product` as a program of LRT | prototype, `*` as a constant | `creal` alone |
|---:|---:|---:|---:|---:|
| 1 | 83 ms | 16 ms | 4 ms | |
| 4 | 777 ms | 122 ms | | |
| 10 | 5.5 s | 2.0 s | 4 ms | 4 ms |
| 15 | | 9.0 s | | |
| 1,000 | | | 51 ms | 10 ms |
| 3,000 | | | 165 ms | 24 ms |

So remembering alone makes LRT only 3 to 6 times faster, and it stays hopeless for long computations. **The constants (amendment 1) make the difference.** A first prototype without amendment 2, in which each number asked for twice the
bits it had, stopped with an error at 20 steps, since every layer doubled the bits again. For the average of √½ and π/4, taken twice, to 800 bits: 84 ms, `lrt` 199 ms.

**A mistake in the library was found on the way.** `number G` runs G anew for each number of bits, and makes the choices of `rtest` anew. With a bound that only many bits can tell from the argument, one and the same `creal` was
1.73205 when asked for 5 digits and 1.41421... for 40 (`dokumentation/prototypes/native_lrt/changing.edoxa`). That contradicts "every answer is true of the number" (reference §14.19). The proof in Lean is not wrong: it
takes for granted that a node has one value, and this program breaks that. `approximate` is not concerned, for its answer comes from a single run.

#### Decisions proposed

1. *One type.* `rcons`, `rtail` and `rtest` work on `creal`; no type `unit` beside it. `rcons [A, B] P X` with P a goal `creal -> o`. The module `lrt` stays as it is, as the reference to test against.
2. *A node remembers three things:* the best interval, as now; for a goal, the number that it gave; for `number G`, the choices of its tests. The first stored result of a goal or a test stays, also when two processes come
   at the same time. For intervals the order does not matter, but here it does.
3. *`number G`:* the answers of `rtest` in a run are written down in order; a later run reads them in the same order. This works only if the order depends on nothing but these answers. So tests inside of library functions, whose
   number depends on the bits, must not be counted.
4. *`rtest` as a goal keeps its two solutions.* Only inside of a number is one chosen and kept.
5. *The compiler refuses* effects in the goals of `cons` as it does for `number` (`repeats`), though they run once: when they run depends on who asks.
6. *First in Edoxa, then in C++.* The nodes exist (`runtime/nodes.cc`); only the first-one-stays rule has to be added to them.

#### Steps

1. *Done 2026-12-29:* `number G` remembers its choices (`edoxac/runtime/nodes.cc`: `node_run`, `node_test`, `node_settle`; `rtest` in `edoxac/lib/precise_reals.edoxa`), reference §14.19, `edoxac/tests/creals_choices_test.edoxa`. What is
   remembered of a test is *which answers it offered*, left, right or both, for the goal may go back into it. Tests count only in the process that runs G: `limit` and `approximate` start others, with more or fewer tests in each run.
   Three deliberate mistakes are noticed: nothing remembered, tests of other processes counted, a second process that does not take what the first has settled. Not covered: tests in processes that G starts itself.
2. *Done 2026-12-29:* `rcons`, `rtail`, `rtest` and `rlimit` on `creal`, with the rules of ⇓ₙ (`edoxac/lib/creals.edoxa`; `graph_ask`, `graph_until`, `asked_from` in `edoxac/lib/precise_reals.edoxa`; reference §14.19; tests
   `creals_lrt_test`, `creals_lrt_programs_test`). The goal is met: the logistic map as `rtail [0, 1] (X * X)`
   takes 10 ms for 1,000 steps, 27 for 3,000, 177 for 10,000, which is 1.0 to 1.6 times as long as `2 * X * X - 1`.
   - *Two numbers of bits.* A run computes with B bits, and a node is asked for P. For graphs of operations alone the two are the same, as before. A node with an `rcons` or `rtail` below it (`careful` in `nodes.cc`) is asked only for
     what is wanted, since one bit more may never come. If less is delivered than was asked for, for errors grow in an operation, P is raised.
   - *Found with random programs and by hand:* 64 bits asked for where 20 were wanted; a factor above 1 that no larger B repairs, only a larger P; the map 2^58 X + M that a chain of `rtail` becomes, computed with too few bits; [-1, -1/2]
     a hair wider than 1/2, because its ends were rounded. Each has a test.
   - *A chain of 30,000 `rtail`* overflowed the stack: now the runtime puts the nodes in order with the number of bits of each (`node_asked`), as it does for operations. Only through the goal of an `rcons` does a request still go by recursion.
   - *By the way:* starting and ending a process takes a quarter of the time: the pages of its stack are given back only if it has used them (`freeStack` in `edoxac/runtime/context.cc`; 300,000 processes 1.4 s, before 4.5 to 6.6 s).
3. *Done 2026-12-29:* the programs of the papers (`average`, `product`, `quotient`, `limit`) on `creal`, as in `lrt` but for the names of the constructs and the check of the divisor (`edoxac/tests/creals_papers_test.edoxa`).
   384 random programs with them, some one inside of the other, at 6, 24 and 12 bits: all 1,152 answers hold the exact rational, as do those of `lrt` at 6 bits. Every path through the tests leads to the same number (22 paths
   of four programs). Whole programs, in ms, `lrt` / `creal`:

   | Bits | `average` | `product` | `quotient` | `limit` |
   |---:|---:|---:|---:|---:|
   | 10 | 4 / 3 | 12 / 12 | 8 / 6 | 10 / 5 |
   | 20 | 5 / 4 | 47 / 25 | 19 / 12 | 15 / 11 |
   | 40 | 7 / 4 | 170 / 81 | 62 / 35 | 67 / 45 |

   So numbers given bit by bit gain only a factor of 1.5 to 2 at 40 bits, and twice the bits take about four times as long (`product` 0.46 s for 100 bits, 1.8 s for 200). They are for what has no operation; where there is one, use it.
4. Lean: the language, ⟦M⟧σ and ⇓ₙ; soundness and coherence. Then completeness, the hardest, for which strong convergence has to be defined first.
   - *Soundness and coherence done 2026-12-29* (`proofs/EdoxaProofs/Lrt.lean`, 12 theorems, run by `proofs/check.sh`). The language is the whole grammar above, with λ, Y, `let` and `limit`. σ is a function from *addresses*, the paths
     through the evaluation: a variable of λ is computed at a new address wherever it is used, one of `let` always at the address of its `let`. That is the difference between call by name and sharing.
   - *Soundness:* each answer holds the number of its program, and each answer of a test is right. *Coherence:* any answers of one program have a number in common; in a complete field one number is in all of them, and no other one if there is an
     answer for each ε. Coherence does not assume that the program has a number, but it is without `limit`, for whose bound the programmer answers.
   - *A mistake of the first version:* soundness spoke of all programs at once. `Y (λx. x + 1)` has no number, so the assumption could never be met, and the theorem said nothing. Now it is about the parts of one program, and `top_valued` shows
     that a program which calls itself for ever meets it.
   - *Completeness done 2026-12-30* (`proofs/EdoxaProofs/LrtComplete.lean`, 17 theorems in `check.sh`). *Strong convergence*, after definition 6.5 of the paper on LRT: for every *honest* σ the run of LRT, which asks for nothing and runs all that can be
     run, comes to intervals as narrow as one likes. σ is honest if it never insists on an answer that is not seen to be right while the other one is; these are the choices that a strategy can make. Theorem: M converges strongly if and only if
     for every honest σ and every ε there is an answer. There are honest σ for each preference, so a program that converges has *one* set of choices with an answer for every ε: a remembered choice never has to be taken back.
   - *The proof found a mistake in the rule of `tail`.* `tail [0, 1] (cons [-1, -1/2] Ω)` is -1 in LRT, by its rule (3). Our rule asked M for n - log₂ H bits, which never come. Now what counts is how narrow the image is. The library had the
     same mistake: `digits (rtail [0, 1] X) 5` with `rcons [-1, -1/2] loop X` ran for ever.
   - *`rtail` repaired 2026-12-30* (`tail_value`, `tail_steps` in `edoxac/lib/creals.edoxa`; `tailWaits`, `settle` in `edoxac/runtime/nodes.cc`; `edoxac/tests/creals_rtail_test.edoxa`). A number known to lie outside of [a, b] gives -1 or 1 at once. Otherwise X is asked for
     one bit after the other, until all is cut off, or what is left is narrow enough, or nothing is cut off: then all bits are needed. This is only done if there is an `rcons` in X whose goal has not run, or gave a number with an `rcons` in it; without that all bits come.
     In a long chain one bit tells nothing: if a run stops for that, the next one begins with 16 times as many. Times of the logistic map unchanged (10,000 steps over an `rcons`: 0.26 s); but the papers' `limit` takes 2.5 to 3 times as long (40 bits 115 ms, before 45).
     *Still open:* steps are whole bits. An `rcons` a hair wider than 2^-n, with nothing below it, is asked for the next bit and does not answer; so with `rtest`.
   - *What it does not say:* an answer exists, but not every order of asking finds it. If a part of a program does not converge, one that asks it for too much waits for ever. That `Known` is what the small steps of LRT reach is proved since 2026-12-30, for programs of LRT (next point).
   - *Conservativity done 2026-12-30* (`proofs/EdoxaProofs/LrtOld.lean`, 11 theorems in `check.sh`). LRT's own small steps, with substitution, for programs without rational constants, operations, `let` and `limit`. The same truth values and natural numbers
     (`same_bool`, `same_nat`); what LRT reaches is an answer (`reached`); an answer is reached by LRT but for any δ > 0 (`answered`; `point` shows why δ). Without `let` no address is met twice, so remembered choices change nothing. Fourteen deliberate mistakes each broke the proof.
     The rule of `tail` for intervals that overlap is missing in the printed lists of the papers of 2009, 2012 and 2014; the program in the paper of 2009 has it, and Real PCF.
   - *Not proved:* that the values are those of LRT's powerdomain (for programs of LRT it follows on paper from theorem 5.10 of 2007; the new constructs have no such semantics yet); that the strong convergence of LRT is ours; what a program *with* `let` keeps of its values; that the library follows the rules. It knows a test by its place in the run of a goal and not by an address.
5. *Done 2026-12-30.* The paper: section 7 with the new theorems in place of the draft. (The amended language is in section 9.3 since 2026-12-29.)
   *Speed, before step 6* (measured 2026-12-29): long numbers are ready, many short ones are not. The logistic map with `creal` takes 1.3 to 1.7 times as long as with `precise`, which is between 0.7 and 3.3 times iRRAM. But a sum of
   1,000,000 terms 1/n to 10 places takes 2.55 s and 1.7 GB, for every operation stays as a node. To do: smaller nodes, and nodes computed in C++ without going through Edoxa for each; giving up the graph below a number that nobody else
   holds; doubles as a first try, with intervals, for short numbers.
6. *Done 2026-12-30.* **Into the language itself, as the π-calculus is** (asked by the user on 2026-12-29). The π-calculus needs no `accumulate`: `!`, `?`, `|`, `+` and `nu` are read by the parser, checked by the compiler and run by the runtime.
   The same for LRT, after step 2, when the rules have proved themselves in a library:
   - *always there:* the type of the real numbers, its operations, its literals, and `rcons`, `rtail`, `rtest`, `rlimit`;
   - *what a library cannot do:* in `rcons [a, b] M`, M is written as an expression and the compiler makes the goal that runs later, as LRT's call by name wants it, so `one = rcons [0, 1] one` is a program; an interval with
     a > b, or `rtest` with l >= r, is an error of the compiler if the bounds are written out; `rtest l r X` may stand as a condition;
   - *names, decided by the user on 2026-12-29:* **`rcons`, `rtail`, `rtest`, `rlimit`**, with r for real, for `cons`, `tail`, `rtest` and `limit` of LRT. `tail` and `limit` are common words in programs that have nothing to do
     with real numbers. (`_cons_` cannot be a name: a word that begins with `_` is a variable.) Step 2 uses these names already; the module `lrt` keeps the old ones;
   - *types, decided by the user on 2026-12-29:* **`real` stays the type of the floating-point numbers, and `creal` is the type of the exact ones.** So the type `real` of the grammar above is `creal` in Edoxa.

   *How it was done.* The numbers stay in `edoxac/lib/creals.edoxa`; the compiler does what a library cannot (`edoxac/src/check/reals.cc`, `delay` in `edoxac/src/check/typecheck.cc`):
   - *no `accumulate`:* when all modules are read, one that uses `creal`, `creal_ratio`, `creal_pi`, `rcons`, `rtail`, `rtest` or `rlimit` and sees no declaration of it gets `creals`. To load it always would cost each program 0.5 s of compilation and 150 KB; so a program without them compiles in 0.1 s as before.
     Programs with these names for something else keep their meaning;
   - *`rcons [a, b] M`* is a function whose second argument is typed as an expression and becomes the goal `x\ x = M`. Beside it stays the predicate `rcons Ab G X`;
   - *`rtest l r X`* is a condition: once, and true for `left`;
   - *bounds that are written out* are computed by the compiler, also `1 / 4` and `ratio 1 4`; no new keywords.

   *Not call by name:* only `rcons` waits. `rtail [0, 1] x` in the definition of x itself never ends, as in LRT; but an argument that is not used is computed all the same, which LRT would not do.
   Tests: `lrt_language_test`, `real_names_test`, and `real_bounds`, `real_goal`, `real_type` in `edoxac/tests/errors`.

   *`X ^ N` for `creal`*, done 2026-12-30: N is an `int`, also negative; a chain of squarings of the nodes that exist, so neither the runtime nor the proofs change (`creals.edoxa`, `creals_power_test`).
   *How `^` binds, changed 2026-12-30* (decided by the user): tighter than `*` and the sign, and still to the left, as in Singular 4, with which polynomials are to be exchanged; compared: `x^2*y^3`, `-x^2`, `-3^2`, `2^3^2` = 64 (`edoxac/src/reader/ops.cc`, `power_binds_test`). It bound as `+`, to the left, so that `1 + x ^ 2` was (1 + x)^2,
   without a warning. In this repository two places had another value for it: `creals_functions_test` and `proofs/loops.edoxa`, where the new reading is what was meant. Strings are joined as before. Programs elsewhere that
   rely on the old reading change their results.

### The speed of `creal` with many short numbers

*Status: done 2026-12-30. It came before step 6 of the section above, LRT in the language itself.*

A `creal` keeps a node for each operation, so it can never be as fast as `precise`. But it took 5 to 9 times as long, and the arithmetic itself was only 10 to 20% of that. The rest: 37% garbage collection, and calls, lists, copies and
the search for the number of bits, for each node, in Edoxa.

1. *Done 2026-12-30:* the runtime computes + - * / ~ abs, fractions and whole numbers itself, one node after the other (`node_advance` in `edoxac/runtime/nodes.cc`), and leaves all others to `edoxac/lib/creals.edoxa`. `edoxac/tests/creals_simple_test.edoxa`; of eleven deliberate mistakes seven are noticed, the
   other four only cost time.
2. *Done 2026-12-30:* each finished process asked the system whether its stack had pages to give back (`mincore`), which was half of the time of small requests, for each one is a process. Now the last four in the pool are asked about only when more come or the program has nothing to do (`edoxac/runtime/context.cc`).
   To start and to end a process takes 0.9 microseconds instead of 5.1, in every program.

| ms, whole programs, best of 7, M3 Max | before | now | `precise` |
|---|---:|---:|---:|
| 1/1 + ... + 1/100,000, 15 places | 684 | 243 | 144 |
| 60 linear equations | 407 | 166 | 48 |
| 10,000 numbers, 15 places of each | 214 | 99 | |
| 10,000 `rtest` | 100 | 43 | |
| logistic map, 1,000 steps | 10.8 | 6.9 | 6.3 |
| logistic map, 10,000 steps | 113 | 74 | |
| the same with `rtail`, 10,000 steps | 103 | 96 | |
| `limit` of the papers, 40 bits | 118 | 121 | |

3. *Done 2026-12-30:* the programs of LRT had gained nothing. Four changes:
   - `rcons` and `rtail` keep middle and half width of their interval in the node (`edoxac/lib/creals.edoxa`), instead of working them out for each bit;
   - *`rtail J (rtail I X)` is `rtail K X`*, where K is that part of I that J is of [-1, 1]: what the inner one cuts off, the outer one cuts off too. `limit` makes chains of them, and each bit went through the whole chain. Now a chain is one node. Proved in `proofs/EdoxaProofs/LrtTails.lean`:
     the number is the same (`tail_tail`), and nothing more is asked for (`tail_tail_ask`);
   - fractions with numerator and denominator below 2^56 are computed without long numbers, and those with a power of 2 below without a gcd (`edoxac/runtime/bigint.cc`), in every program. So the type of the intervals stayed `rational`: M * 2^E as a type of its own was not needed;
   - the runtime computes H * X + M, and an `rtail` that need not wait (`node_advance`).

   Tests: `edoxac/tests/creals_tails_test.edoxa`, `edoxac/tests/rational_short_test.edoxa`; of fourteen deliberate mistakes ten are noticed, and the other four do no harm to an answer.

| ms, whole programs, best of 7, M3 Max | before | now |
|---|---:|---:|
| `limit` of the papers, 40 bits | 120 | 22 |
| the same, 100 bits | 1498 | 127 |
| product of the papers, 40 bits | 71 | 47 |
| quotient of the papers, 40 bits | 34 | 23 |
| logistic map with `rtail`, 10,000 steps | 164 | 86 |
| the same map without `rtail` | 72 | 72 |

   What is left: product and quotient make many small numbers and goals, so their time is that of calls and terms, not of arithmetic.

### Smaller and faster `creal`

*Status: designed 2026-12-30, asked for by the user on that day. It serves the main aim: native exact real arithmetic has to be usable for ordinary loops too.*

**Where it stands.** 1/1 + ... + 1/1,000,000, whole programs, M3 Max, measured 2026-12-30:

| | time | memory |
|---|---:|---:|
| `creal`, only building the graph | 0.82 s | 763 MB |
| `creal`, 10 places | 1.92 s | 1,671 MB |
| `precise` in `approximate`, the same places | 0.74 s | 111 MB |
| `real`, 64-bit floating point, no guarantee | 0.09 s | 2 MB |

**Why.** Each term makes four nodes (`1`, `N`, `/`, `+`), and the profile shows no arithmetic worth mentioning; more than half of the time is garbage collection.

- *A node is five objects* of together about 190 bytes: the term `made N`, the handle, the slot object, the formula, and the formula once more before it is copied.
- *The collector sees each node again and again.* The slot object is of the kind that the runtime changes, so every minor collection traces all of them, also the old ones.
- *A ball is five objects* of about 170 bytes more: its structure, two long numbers, an exponent, and the pair with the number of bits. All balls of a run stay until the request ends.
- *A request makes a list of all nodes* that it has to compute, and a table to find them.

**What does not change.** The language, the answers and the proofs: a node still has an operation, operands and slots, and a slot never holds a wrong ball (`proofs/EdoxaProofs/Graph.lean`). What a number *is* stays in memory as long as somebody may ask for more digits.
So the memory grows with the number of operations. For loops that need only the last number, `number` stays the answer.

**The steps**, each with its own measurements, each of use alone:

1. **One object for a node.** The handle, the operands and the slots in one cell of 64 bytes. The formula is made again as a term when Edoxa asks for it, which it does only for what the runtime does not compute itself. The cell is traced exactly, and a store into it marks its
   card (`edoxa_remember`), so a minor collection looks only at nodes that were changed. *Expected:* building in a third of the memory, and in half of the time.
   *Done 2026-12-30* (`Node` in `edoxac/runtime/nodes.cc`, `trace` in `heap.cc`). The sum above: building 0.40 s and 394 MB instead of 0.64 s and 763 MB; with 10 places 1.31 s and 1,445 MB instead of 1.91 s and 1,672 MB (both measured one after the other).
   The memory became half, not a third.
2. **Fewer nodes.** The whole numbers from -256 to 1023 exist once. Constants with constants are computed at once, if numerator and denominator stay below 2^56: `1 / creal N` is then the fraction 1/N. A division by 0 stays a node. It prints as `1/3` either way.
   *Expected:* two nodes for each term of the sum instead of four.
   *Done 2026-12-30* (`folded`, `constantNode` in `edoxac/runtime/nodes.cc`; `edoxac/tests/creals_constants_test.edoxa`; before that 30,000 random pairs against exact rationals). A short fraction stands in the node as two machine numbers.
   The sum: building 0.26 s and 221 MB, with 10 places 0.96 s and 732 MB (before step 1, measured again in the same hour: 0.70 s and 767 MB, 2.05 s and 1,676 MB). Ackermann 2 80 of the race: 5.0 ms instead of 22.7; the logistic map gains about 10%.
   Two things were found. *Fractions that give 0 are not computed ahead:* `1 / (1/3 - 1/3)` would be a division by exactly 0, an error that stops the program, where `approximation` has answered `unknown` so far. *The place for the choices of an `rcons` was a node `whole 0`*,
   and would have been one place for all of them, now that this number exists once; it is a node of its own again. A constant prints as its value: `73/30`, not `1 / (3/7) + 1/10`.
3. **A first ball in the node itself.** What a run with 64 bits gives, computed at once when the node is made, in machine words: M (64 bits and a sign), R (32 bits), E (32 bits), 16 bytes in the cell. So most small requests, and most `rtest`, need no run at all.
   - *Not `double`.* It was my first proposal, but its rounding would have to be proved anew, and 53 bits are too few for the sum above. M, R, E are the balls that exist already. The operations are those of `edoxac/runtime/bigint.cc` with 64 bits, so they have to give the same ball to the last bit.
     This can be compared with random numbers, and `proofs/EdoxaProofs/Ball.lean` holds for them. What does not fit into the words gets no first ball, and is computed as today.
   - *Making a number then computes something*, about 5 to 10 ns. Nobody can see it: it never stops, and it reports no error. For 1/0 there is no ball, and the error comes when somebody asks, as now.
   - Nothing for numbers with an `rcons` or `rtail` in them, which must not be asked for a bit too many; and nothing yet for `exp` and the like, and what depends on them.
   *Done 2026-12-30* (`edoxac/runtime/ball64.h`; `first`, `makeFirst`, `node_tells` in `edoxac/runtime/nodes.cc`; `from_known` in `edoxac/lib/precise_reals.edoxa`). A request that is met by what is known starts no process; else it tells how many bits to take. `rtest` compares in machine numbers.
   The sum with 10 places: 0.21 s and 231 MB instead of 0.91 s and 695 MB, so the goal below is met for the time, and nearly for the memory. The logistic map is as fast as before.
   *Checked:* 12.8 million random operations against `bigint.cc`, 0 differ (the first version had a wrong error for division by a point, found so); `edoxac/tests/first_balls_test.edoxa` compares more than 30,000 in random graphs. For 1% of the random divisions there is no first ball although it would fit.
   The Lean model of the slots does not have the first ball as such. For it a first ball is a run with 64 bits that has been done early, and again after each cleaning.
   *Ackermann gained little:* 2 80 takes 4.2 ms instead of 5.0, 290 ns for a call. No run is left in it; the profile shows the language itself: `1 / 4` and `3 / 4` in the test are divided anew in each call, about 200 of the 290 ns by a rough measurement. *For it:*
   the compiler computes constant expressions of `rational`, `bigint` and `creal` once.
   *Done 2026-12-30* (`edoxac/src/check/constants.cc`, `constantCall` in `codegen.cc`, `edoxac/tests/constants_test.edoxa`). Each such expression is a function without arguments, computed when it is first reached and then kept. Ackermann 2 80 of the race: 1.5 ms (iRRAM 0.09), Ackermann 3 9 with `bigint`: 796 ms
   instead of 1,118 (GMP 225). What a constant holds stays in memory until the program ends.
4. **Runs without lists.** For more than 64 bits: the runtime goes through the graph with a stack of its own and gives up the ball of a node when the last one that needs it is done, if nobody has asked for that node itself. So a run keeps only the balls it still needs, not one for each node.
   The order of the nodes needs 8 bytes for each, instead of a list cell of 32 and a table.
   *Done 2026-12-30* (`node_plan`, `node_go`, `node_give` in `edoxac/runtime/nodes.cc`, `compute_run` in `edoxac/lib/precise_reals.edoxa`), a little differently: the balls of a run are its own and not in the slots, so no other process can take one away or lose one. Each has a place, which is
   overwritten when the last node that needs it is done; in it are words, not terms, so nothing is left for the collector. A node costs 16 bytes in a run. Numbers with an `rcons` or `rtail` in them are computed as before.
   The price: two requests in one `approximate` for numbers that share a part compute that part twice, unless somebody has asked for it itself.

   | | before | after |
   |---|---:|---:|
   | 1,000,000 terms, 30 places | 0.85 s, 757 MB | 0.54 s, 345 MB |
   | 200,000 terms, 1,000 places | 0.30 s, 328 MB | 0.21 s, 159 MB |
   | logistic map, 10,000 steps, 20 places | 0.10 s, 106 MB | 0.09 s, 13 MB |
   | sum of 100,000 roots, 30 places | 0.59 s, 252 MB | 0.48 s, 193 MB |
   | 20,000 nested roots, 30 places | 0.09 s, 90 MB | 0.08 s, 94 MB |

   *Checked:* the steps of the Lean model allow a slot to be emptied at any time and a ball to be only in the hand of a run, so `Graph.lean` still covers it. `edoxac/tests/creals_shared_test.edoxa`: 400 processes ask for numbers of one graph; random graphs with the collector at every step.

**A race** (`edoxac/examples/race/race.py`): `creal` against iRRAM and `bigint` against GMP, on Ackermann's function and the logistic map; the best of 5 runs after step 1, without the start of the programs, all answers equal.

| | N | Edoxa, ms | iRRAM or GMP, ms |
|---|---:|---:|---:|
| Ackermann 2 N, N a real number | 80 | 22.7 | 0.096 |
| Ackermann 3 N, N a real number | 4 | 18.0 | 0.076 |
| logistic map, 20 places | 1,000 | 3.4 | 1.3 |
| the same | 10,000 | 117 | 158 |
| Ackermann 3 N, naive, whole numbers | 9 | 1,124 | 225 |
| Ackermann 4 N, numbers up to 65,536 bits | 2 | 175 | 9.7 |
| logistic map as an exact fraction | 20 | 7.9 | 12.5 |

- *Long numbers are won, short ones lost.* With real numbers, Ackermann is a test (`rtest`) for each call, and each test starts a run in a process: 1.7 microseconds for one call, against 7 nanoseconds. Step 3 is for this: the first ball decides nearly all of these tests without a run.
- *Short `bigint`* take 5 times as long as in GMP, which changes a number in place, while each result here is a new object. 2 R + 3 with 65,536 bits, 18 times: a product and a sum for each step, each with a new number of up to 8 KB. Not in the steps above; see "Short and long `integer`" below.

*Since 2026-12-31 FLINT with Arb takes part too: `creal` takes as long in the mean (0.17 to 4.4; before `exp` with few places was built it was 1.1, up to 11), `integer` 1.7 times (0.74 to 3.7).* *Since 2026-12-30 the race has twelve classic algorithms for `creal` and eight for `integer`; the table and a plot are in section 8.2 of `dokumentation/lrt-in-edoxa.md`.* iRRAM is up to 1.5 times faster (Ackermann), `creal` up to 4 times with functions of many places. GMP is up to 3.7 times faster, most with numbers of a few hundred to a few thousand bits.

*On 2026-12-30 the user renamed `bigint` to `integer` (module `integers`); this plan and the file `runtime/bigint.cc` keep the old word, and `bigint` still works as an abbreviation.*

**Goal:** the sum above in less than 0.25 s and 200 MB, that is faster than `precise`; no program slower than today by more than 5%.

**Not planned:** throwing away the graph below a number that is known well enough. Somebody may always ask for more digits, and then it would be gone. (A variant that forgets on purpose, `settled X`, could come later if a program needs it.)

**How each step is checked.** All `creals_*` tests and `nodes_test`, also with `--gc-stress` and 8 workers, since steps 1 and 4 change what the collector sees; random graphs against exact rationals, as before; for step 3 the balls against those of the long arithmetic, bit by bit; the table
of measurements of the section above, before and after.

### Short and long `integer`

*Status: designed 2026-12-30, asked for by the user on that day. All four steps built 2026-12-30 (results below the steps).*

**Where it stood.** An `integer` was always the structure `$big` with one string: sign, length, and the bytes of the number, the highest first, so that the order of the strings is the order of the numbers. Nothing else in the runtime has to know what a number is, but each operation copies its arguments out of the strings, computes, and makes two new objects, also for 1 + 1. The profile of the naive Ackermann function shows copies, allocation and unification, and no arithmetic.

**The idea.** *An `integer` that fits in 64 bits is stored as the cell of an `int`; any other as today.* The types keep the two apart, so no program can see it. The form is always the same for the same number: short if and only if it fits. So two equal numbers are still equal as terms, and unification, tables and the keys of maps need nothing new.

**What the prototype shows** (M3 Max, 2026-12-30, nanoseconds for each call or turn of a loop):

| | today | short cells, operations as calls | operations and literals inline | `int` |
|---|---:|---:|---:|---:|
| Ackermann 3 9, naive, a call | 69.5 | 19.1 | 7.0 | 3.9 |
| `S + 3` | 42.2 | 5.1 | 3.7 | |
| `S * 7` | 45.7 | 5.0 | 3.8 | |
| `S = 0` | 32.8 | 21.9 | 0.6 | |
| `S < 0` | 15.8 | 7.7 | 6.5 | |

In the race (`examples/race`, a program of its own for each number, median of 5) Ackermann 3 9 goes from 795 ms to 126 ms; GMP needs 225 ms. All other cases stay as they are, within 3%: those with `creal`, the exact logistic map, and Ackermann 4 2, whose numbers are long.

The answers agree. The tests give 438 passed and 5 failed; the five are `integer_test` and its variants, for one reason, the order of short and long numbers in `sort` (step 1). 220 lines of sums, products, quotients and comparisons around 2^31, 2^63 and 2^64 are the same as today.

**What has to know of it**

- *The standard order* (`compareTerms`), used by `sort`, `compare` and maps: a long number stands before every short one if it is negative, and after it if not. This is the one place where forgetting it gives a wrong answer silently. The prototype has not done it.
- *Reading and printing:* `isBig`, `isNegativeBig` and `showBig` in `term.cc`; a negative short number needs parentheses where a negative long one has them.
- *Rationals:* numerator and denominator are integers and take the short form too. The fast paths for short fractions (`shortBig`, `termOfWide`) then read a machine number instead of a string.
- *Everything that writes terms out or reads them in.* Looked at while building: `to_json`, messages between programs and saved terms do not take an `integer` at all ("has no constructors"), so nothing changes there; the debugger shows a short one as it shows an `int`.
- *The smallest `int`, -2^63:* it fits, and is short everywhere.

**Steps**

1. *The short form in the runtime.* `get`, `termOf`, the comparisons, the standard order and the list above. No change in the compiler. A test program runs each operation on numbers near the borders and compares with the long way.
2. *Operations inline.* `+`, `-`, `*`, `<` and the other comparisons: two short arguments and no overflow are done in place, everything else calls the runtime. The compiler already does this for `str_byte` (`inlineForeign`). `S < 0` gained little in the prototype; find out why.
3. *Literals.* A literal that fits is the cell itself instead of a constant that is kept and looked up, so `N = 0` is one comparison.
4. *Long numbers.* X + X with 65,536 bits takes 1,745 ns against 329 in GMP, and 2 X + 3 takes 3,539 against 669: about five times. The bytes are turned around and copied on the way in and on the way out, and there are temporary numbers besides. Instead: words of 64 bits, the lowest first, in one object of the heap, read where they are and written directly into the new object. The order of the bytes then no longer gives the order of the numbers, so `compareTerms` needs a case for them.

**Built: steps 1 to 3.** The same measurements, the last row from the race, the median of 5:

| | before | now | `int` |
|---|---:|---:|---:|
| Ackermann 3 9, naive, a call | 69.5 ns | 6.9 ns | 4.0 ns |
| `S + 3` | 42.2 ns | 3.8 ns | |
| `S * 7` | 45.7 ns | 3.7 ns | |
| `S = 0` | 32.8 ns | 0.6 ns | |
| `S < 0` | 15.8 ns | 0.7 ns | |
| Ackermann 3 9 in the race (GMP: 225 ms) | 790 ms | 118 ms | |

- *`S < 0`* was slow because of two things that have nothing to do with integers. The literal was bound to a variable first; now it stands in the call. And a test of the runtime without results counted as a goal that may bind variables, so a condition set a mark and undid it; now it does not (`foreignCall` in `codegen.cc`). The second also helps tests in C of `extern` blocks.
- *`div` and `mod`* of short numbers are short in the runtime too, but not inline.
- *The test* (`tests/short_integers_test.edoxa`) needs no second way in the runtime: X + Y is compared with (X + K) + (Y - K) for K = 2^200, and so on for the other operations. It takes 24 numbers at the borders in all pairs and signs, and 4,096 random pairs of 9 to 72 bits, and checks also the order, `sort` and the keys of maps.

Steps 1 to 3 belong together and are worth it alone. Step 4 is independent of them and touches the balls of `creal`, whose mantissas are the same long numbers.

**Built: step 4.** Tried in a prototype first, then built in the same form (2026-12-30):

| nanoseconds | before | now | GMP |
|---|---:|---:|---:|
| X + X, 100 bits | 42 | 22 | 22 |
| X + X, 1,000 bits | 116 | 19 | 24 |
| X + X, 8,000 bits | 281 | 54 | 50 |
| X + X, 65,536 bits | 1,775 | 418 | 327 |
| 2 X + 3, 1,000 bits | 199 | 41 | 29 |
| 2 X + 3, 8,000 bits | 474 | 108 | 117 |
| 2 X + 3, 65,536 bits | 3,344 | 805 | 621 |

GMP makes and frees a number for each result here, as Edoxa does. Ackermann 4 2 in the race goes from 122 ms to 60 ms (GMP, which changes one number in place: 9.7), the exact logistic map from 7.9 to 7.6 ms. The cases with `creal` do not change; sorting 100,000 of them takes 201 MB instead of 182.

- *The representation is simpler than expected.* `$big` keeps its string: the words, the lowest first, and one last byte for the sign. Equal numbers have equal strings, so `edoxa_unify`, maps and hashes need nothing; only `compareTerms` asks `compareBig`.
- *`+`, `-` and `*` read the words where they are and write into the new string.* All other operations still copy (`get`, `termOf`), but no longer turn the bytes around. They can follow one by one, where a measurement asks for it.
- *The heap was a part of the problem.* An object of more than 8 KB took a block of 64 KB of its own, so numbers just above 65,536 bits caused eight times as many collections. Classes of 7, 6, 5, 4, 3 and 2 objects in a block (up to 32 KB) take 2 X + 3 from 1,400 to 990 ns; a product by one word without the general way takes it to about 810.
- *Correct as far as tested:* a random program of 6,000 rounds with numbers of 1 to 70,000 bits and all operations gives the same checksum as the present version. All 444 tests pass.

The debugger reads the new form, and `tests/short_integers_test.edoxa` checks the order of long numbers by sign, length and digits.

**Goal.** After step 3: Ackermann 3 9 in less than 150 ms in the race, faster than GMP. After step 4: 2 X + 3 with 65,536 bits at most twice the time of GMP. No program slower than today by more than 5%.

**What it does not do.** An `integer` stays slower than an `int`: each result above 1,023 is a new object of the heap, and the overflow is tested. GMP stays faster on long numbers that are changed in place, which a language without assignment does not do.

**Checks.** All tests on macOS and Linux, also with `--gc-stress`; the comparisons with the proofs (`proofs/check.sh`), since the ball operations take their numbers through `get`; the race before and after each step.

### `integer` where long meets short

*Status: built 2026-12-30, asked for by the user on that day.*

**Where it stood.** Ackermann 4, the factorial, Fibonacci's numbers and Euclid's algorithm took 3.3 to 6.6 times as long as in GMP in their longest runs.

**What it was.**

1. *A loop through an `if` kept all its numbers.* `fibonacci N A B = ( if N = 0 then A else fibonacci (N - 1) B (A + B) )` was compiled as `( .. ; fibonacci .. V ), Result = V`. So the call was never the last thing to do, and every step left a frame on the stack, with its numbers: 246 MB for 100,000 steps, where two numbers are needed. Now `X = ( if C then A else B )` gives X its value inside of each branch (`iteTo` in `flatten.cc`), as `X = f ..` always did for a function. The same loop holds nothing, and a loop of 30,000,000 steps runs in constant memory. This helps every `func` that loops through an `if`, not only those with `integer`, and is most of the gain.
2. *`2 * R + 3` wrote the number twice.* If an argument of `+` or `-` was made by `+`, `-` or `*` in the same function and occurs nowhere else, the sum takes its place (`ownIntegers` in `codegen.cc`, `addTerms` in `bigint.cc`). A number made before a choice is left alone, since the next solution needs it.
3. *A product by one word* went over the number twice, first with zeros. Now once (`mulN` in `mag.h`, with assembly for ARM64 and x86-64); the first row of the schoolbook product uses it too.
4. *`mod` in Euclid's algorithm* copied both numbers, shifted both, and shifted the rest back, for a quotient of two or three bits. A quotient of one word is now found from the upper words, with nothing shifted (`divToLimb`). `div` and `mod` by a short number read the long one where it is.

| ms, race, median of 7 | before | now | GMP |
|---|---:|---:|---:|
| Ackermann 4 2 | 64.7 | 13.2 | 9.5 |
| factorial of 10,000 | 10.1 | 5.5 | 2.8 |
| Fibonacci 100,000 | 49.2 | 22.9 | 15.0 |
| Euclid 10,000 | 4.30 | 1.17 | 0.87 |
| Machin, 10,000 places | 30.9 | 24.4 | 14.1 |

In the mean `integer` takes 1.2 times the time of GMP, before 1.6, and at most 3.7 times, before 6.6.

*Tried and left out:* less young data between two collections (8 MB instead of 32), so that it stays in the cache. It made no difference once the numbers were no longer kept.

*What is left:* with numbers of a few hundred to a few thousand bits a new object for each result still costs 2.5 to 3.7 times. A loop that hands its number on and does not look at it again, as `factorial (N - 1) (R * big N)`, could change it in place too: see the next section.

*Checks:* `tests/integers_in_place_test.edoxa` computes each sum nested and once more with every number on the way still in use, for 18 numbers in all triples, and tests choices, clauses, long loops with 128 MB, and divisions with quotients of all lengths; eight deliberate mistakes are noticed. `tests/mag_test.cc` compares `mulN` and `divToLimb` with GMP, on ARM64 and x86-64, with `clang++` and `g++`.

### The running number of a loop in place

*Status: designed 2026-12-30, asked for by the user on that day; prototype 2026-12-31 (step 1, below); the compiler part is not built. It does nothing for `creal`, whose long arithmetic is in the runtime.*

**Goal.** `integer` with numbers of a few hundred to a few thousand bits, now 2.5 to 3.7 times slower than GMP in the factorial and Fibonacci's numbers, in less than twice its time. (A hope, not measured.) With long numbers there is less to gain: a bare loop in C++ that changes one number takes 3.0 to 3.7 ms for the factorial of 10,000, Edoxa 4.3 to 5.5; for Fibonacci 100,000 it takes 15 to 20 ms, Edoxa about 20.

**The idea.** *The caller promises nothing.* The compiler makes a second version of a loop, for running numbers that belong to the loop alone. The first turn is in the version of today: it reads the number of the caller and makes a new one. That one is seen by nobody else, so the call goes to the second version, which may overwrite it, and which calls itself.

**What the compiler has to know**

1. *The last use on each path.* Today a number has to occur exactly once after it was made (`ownIntegers`). In `fibonacci (N - 1) B (A + B)`, B is used twice, but A ends with the sum, which can take its place; and in an `if` each branch has its own last use.
2. *Which arguments of the call are new*, one flag for each: made by `+`, `-` or `*` in this turn, or owned already and handed on, and only once. Only the combinations that occur get a version.
3. *Nothing that comes later may see the old value.* If a goal after the change can fail, and another clause or branch then reads the number, the answer is wrong, silently. So a number may be overwritten only where no other clause can still be tried, and not when a choice lies between its making and its use. Loops that are functions with one equation and an `if` are the first case, and perhaps enough.

**What the runtime needs.** A product in place (`mulN` allows it), with a spare word at the top: a number that is made for a loop gets some room to grow, and moves to a larger object when it is used up. A number that leaves the loop may keep that room, or is copied if it is much.

**Steps.** (1) A prototype by hand: the factorial with a second version written in C++ or in the IR, to see what is to be gained at 100, 1,000 and 10,000. Stop here if it is less than a factor of 1.5. (2) Last uses, and the second version for functions with one equation. (3) More clauses, if a program asks for it.

**Checks.** Each loop once more with all numbers on the way kept in a list, which must be unchanged at the end; choices and failing clauses after a change; the number of the caller after the loop; `--gc-stress` and 8 workers; deliberate mistakes in each of the three rules.

**The prototype** (2026-12-31). A copy of the runtime in which each sum and product overwrites its first argument, and a new number gets a quarter more room than it needs. That is right for these two loops only, so it shows the gain and not a way to build it. It also showed that `big N` is slow: it makes a variable, calls the runtime and unifies, although the cell of an `int` is a short `integer` already; and the product then misses its short way. This was put right by hand in the LLVM IR of the factorial. Microseconds, best of 2 runs, each the mean of many turns in one process:

| | today | `big N` direct | in place | both |
|---|---:|---:|---:|---:|
| factorial 100 | 4.0 | 2.4 | 2.9 | 1.3 |
| factorial 1,000 | 66 | 49 | 52 | 36 |
| factorial 10,000 | 4,260 | 4,120 | 3,700 | 3,610 |
| Fibonacci 1,000 | 29 | | 15 | |
| Fibonacci 10,000 | 395 | | 225 | |
| Fibonacci 100,000 | 20,800 | | 15,800 | |

In place alone gains 1.4, 1.3 and 1.2 for the factorial, below the 1.5 that was asked for, and 1.9, 1.8 and 1.3 for Fibonacci's numbers. `big N` alone gains 1.7, 1.3 and 1.0, and needs no analysis that can go wrong. *It is built (2026-12-31):* `inlineInteger` in `codegen.cc` makes the cell and calls nothing; test `big_of_int_test`. The rest waited until 2027-01-01: see the next section.

### The weak spot of `integer`: a few hundred to a few thousand bits

*Status: plan of 2027-01-01, asked for by the user on that day; nothing of it is built.* It takes up the section before this one, whose prototype gained less than the factor of 1.5 that was asked for with the factorial, and more with Fibonacci's numbers.

**Where it stands**, with `23e9346`, the cases of the race on an M3 Max, in ms, the median of 11 processes, in turns with GMP:

| | `integer` | GMP | factor |
|---|---:|---:|---:|
| factorial of 100 | 0.009 | 0.004 | 2.3 |
| factorial of 1,000 | 0.090 | 0.031 | 2.9 |
| factorial of 10,000 | 4.93 | 2.63 | 1.9 |
| Fibonacci, 1,000 sums | 0.033 | 0.011 | 3.0 |
| Fibonacci, 10,000 sums | 0.577 | 0.156 | 3.7 |
| Fibonacci, 100,000 sums | 19.8 | 13.8 | 1.4 |
| Machin, 1,000 places | 0.293 | 0.139 | 2.1 |
| Machin, 10,000 places | 22.0 | 12.9 | 1.7 |
| Lucas and Lehmer, 500 bits | 0.147 | 0.075 | 2.0 |
| Lucas and Lehmer, 8,000 bits | 67.3 | 63.3 | 1.1 |

**What is known of the cause.** Each result is a new object, while the program for GMP changes one number in place. Fibonacci with 10,000 sums took 395 microseconds in the prototype's measurement, where one process repeats the loop, and takes 577 here, where it runs once. A likely reason is memory that the process touches for the first time. The prototype took 225 in place.
With Machin and Lucas the share of division is not known.

**Steps**, each measured by itself and committed by itself

0. *Where the time goes.* A profile of the factorial of 1,000, Fibonacci 10,000, Machin 1,000 and Lucas 500: new objects, first use of memory, calls, arithmetic. The same arithmetic in a bare C++ loop shows what can be reached. Steps 1 to 3 are put in order by what this says.
1. *More numbers that are used once.* `ownIntegers` knows sums, differences and products. A quotient is one as well: in `S + T div big K` the sum can take the place of the quotient. And in `(S * S - 2) mod M` the remainder can be formed in the place of the number that is divided. This is the analysis that exists, so the risk is small.
2. *The running number of a loop in place*, as designed in the section before: a second version of the loop, which owns its numbers and may overwrite them. Only functions with one equation and an `if`; the first turn leaves the number of the caller alone. In `fibonacci (N - 1) B (A + B)` the sum goes into A, so two numbers take turns. Such a number gets a quarter more room than it needs.
3. *The arithmetic itself*, if step 0 finds it slower than that of GMP at these lengths: division by one word, and products of 4 to 30 limbs, which are open since 2026-12-28.

**Goal.** Fibonacci at most 2.0 times the time of GMP, the factorial at most 2.2, Machin and Lucas at most 1.5, at all lengths of the race. These are hopes; the prototype speaks for the first two only. No other case slower by more than 5%.

**When to stop.** Step 2 stays only if Fibonacci with 10,000 sums gains at least 1.5 and the factorial of 1,000 at least 1.2. Otherwise it is taken out again, for it is the one step that can make an answer wrong without a message.

**What must not go wrong in step 2**

- a number that the caller, another clause, a closure, a process or a list still holds is never overwritten;
- nothing that can fail or be tried again stands between the change and the next turn;
- a number that leaves the loop does not keep much unused room.

**Checks.** `tests/integers_in_place_test.edoxa` with each loop once more, all numbers on the way kept in a list and unchanged at the end; the number of the caller after the loop; choices and failing clauses; `--gc-stress` and 8 workers; all suites on macOS and Linux; `proofs/check.sh`, since balls use the same arithmetic; deliberate mistakes in each of the three rules, which the tests have to notice. Then the race again, and the table of the paper.

**Not part of this:** the gcd of long numbers (a half-gcd, Möller 2008), which helps `rational` and not these cases. All of it stays without external libraries, as the user wishes; for each new algorithm the article it comes from is named, from a journal where there is one.

### `creal` with short numbers

*Status: designed 2026-12-30, asked for by the user on that day. All four steps are built (2026-12-30), step 3 without its last part.*

**Where it stands.** In the race against iRRAM, `creal` wins where numbers are long and loses where they are short. Ackermann's function with a real argument does no arithmetic worth mentioning: each number is a whole number below 1,024, and each test is far from its bounds. Milliseconds, median of 7, before the steps below:

| | `creal` | iRRAM | factor |
|---|---:|---:|---:|
| Ackermann 2 80 | 1.41 | 0.093 | 15 slower |
| Ackermann 3 4 | 1.22 | 0.075 | 16 slower |
| logistic map, 1,000 steps | 2.20 | 1.27 | 1.7 slower |
| the same, 10,000 | 86 | 154 | 1.8 faster |

**Where the time goes.** The profile shows no arithmetic, but the way to it. Nanoseconds for one of each, in a loop:

- *`rtest`, 114.* The first ball of the number answers at once. But before it is asked, two closures are made, the bounds are compared as fractions, a run around the test is looked for, a variable is bound to the answer, and a mark is set and undone.
- *`X + 1`, 33.* The library makes the term `plus X Y`, the runtime reads it, finds that the result is a constant, and the term is garbage. Then the fractions n / 1 are added as fractions, with a gcd and divisions of 128 bits.

**The prototype** gives both a direct way:

| | today | prototype |
|---|---:|---:|
| `rtest`, ns | 114 | 24 |
| `X + 1`, ns | 33 | 13 |
| `rtest (X + 1)`, ns | 148 | 34 |
| Ackermann 2 80, ms | 1.41 | 0.41 |
| Ackermann 3 4, ms | 1.22 | 0.32 |
| logistic map, 1,000 steps, ms | 2.20 | 2.18 |

The sum of a million terms, the sum of 100,000 roots, nested roots and Fibonacci give the same digits and are not slower. All 444 tests of the prototype pass.

**Steps**

1. *`+`, `-`, `*`, `/` as functions of the runtime* (`edoxa_creal_add` and so on), which take the two numbers and give the new one, without a formula in between; with a short way for whole numbers. As in the prototype. `~` and `abs` in the same way.
   *Done 2026-12-30* (`operation` and `folded` in `edoxac/runtime/nodes.cc`; `edoxac/lib/creals.edoxa`).
2. *`rtest` asks the first ball first* (`edoxa_creal_tells`), and only if that says nothing goes the way of today.
   *Done 2026-12-30* (`tells` in `edoxac/runtime/nodes.cc`). The answers seen at once are not written down; the others are, as before.
   *Checked:* `edoxac/tests/creals_first_test.edoxa`: numbers whose goals ask 60 tests, some seen at once and some not, 20 places compared, for few and for many digits, and for five processes at the same time while others compute the numbers in the tests; with 8 workers too. A version that also uses what earlier requests have left, which the proof forbids, fails in it.
   *Measured,* old and new in turns, best and median of 7: Ackermann 2 80 1.36 and 1.39 → 0.47 and 0.53 ms (iRRAM 0.10 and 0.11), 3 4 1.12 and 1.33 → 0.31 and 0.34 ms (0.066 and 0.071), the logistic map with 1,000 steps 2.20 and 2.36 → 2.14 and 2.18, with 10,000 87.8 and 89.4 → 85.5 and 85.7. In a loop: `rtest` 119 → 24 ns, `X + 1` 35 → 13 ns. The sum of a million terms takes 0.52 instead of 0.51 s (median of 9). The same digits.
3. *What is left around the operations.* *Done 2026-12-30.* After steps 1 and 2, a call of Ackermann's function took 26.6 ns: three marks for conditions, each of them four functions inside of each other; the bounds, read through five functions; and a cell `made` for each result.
   - *A mark is one function* that reads the process of the worker directly. It does not wait, so the worker cannot change inside.
   - *No mark where nothing can be delayed.* A condition such as `M = 0` between two known numbers, or a call of a runtime function whose results go to new variables, needs neither the mark nor the question whether something is still open (`settles` in `edoxac/src/codegen/codegen.cc`). Conditions with other calls keep theirs.
   - *The bounds* of `rtest` are read in place if both parts are short.
   - *The cells `made` of the whole numbers from −256 to 1,023* exist once, as their nodes do (`SmallTable` in `edoxac/runtime/nodes.cc`).

   | | steps 1 and 2 | step 3 | iRRAM |
   |---|---:|---:|---:|
   | Ackermann 2 80, ms | 0.375 | 0.245 | 0.087 |
   | Ackermann 3 4, ms | 0.291 | 0.185 | 0.070 |
   | logistic map, 1,000 steps, ms | 2.12 | 2.03 | 1.19 |
   | the same, 10,000 | 86.7 | 86.3 | 150 |
   | Ackermann 3 9 with `integer`, ms | 113 | 79 | (GMP: 227) |
   | `rtest`, ns | 24 | 13 | |
   | `X + 1`, ns | 13.4 | 8.0 | |

   Best of 7; the single operations best of 2. A call of Ackermann's function takes 18.8 ns with the changes of the runtime alone, 16.2 ns with those of the code generator too. The same digits; the 448 tests pass. The marks help every program, not only `creal`.
   *Checked:* `edoxac/tests/delayed_numbers.edoxa`, conditions on a number that an unknown function gives (`F 1 = N`): there the equation is delayed and must be settled before the condition counts as true. The compiler before gives the same output, and one that never asks fails in it. *Left out:* `creal` without the cell `made` at all. It would save 32 bytes for each other number, but touches the type, its messages and the library.
4. *A first ball for other operations.* A test on a number with `sqrt`, `min`, `max` or π in it started a run, and so did every further operation on such a number.
   *Done 2026-12-30* for `sqrt`, `min`, `max` and π (`smaller`, `larger`, `root` in `edoxac/runtime/ball64.h`), the same balls as those of `precise` with 64 bits. Nanoseconds to make a number and test it:

   | | before | now |
   |---|---:|---:|
   | `min x 5` | 3,290 | 130 |
   | `max x 5` | 3,800 | 140 |
   | `sqrt x` | 3,800 | 150 |
   | `creal_pi * x` | 34,000 | 120 |

   Adding up 100,000 square roots takes 0.22 instead of 0.40 s, 20,000 roots inside of each other 0.04 instead of 0.07 s; sums and the logistic map are as fast as before. The digits are the same. To make a root takes 130 ns instead of 66, for the ball is computed at once.
   *Checked:* `edoxac/tests/first_balls_test.edoxa` compares more than 30,000 balls in random graphs to the last bit; the model and its proof have the four too (`proofs/EdoxaProofs/Tests.lean`), and that the ball of π is the one proved right (`pi_ball`, `pi_stands`); `proofs/tells.edoxa` compares them.
   *What one sees:* `rtail` knows of more numbers that nothing is cut off, so `rtail [0, 1] (sqrt (1/2))` prints as `2 * sqrt (1/2) - 1`, the same number. Tests that took `sqrt` for a number without a first ball take `exp (log x / 2)` now.
   *Left out then:* `exp`, `log`, `sin`, `cos`, `arctan` (9 to 75 microseconds for a test). A ball computed at once would have made each such number slow to make, also where nobody asks. They have one since they are fast, see "First balls for `exp` and the other functions". H * X + M belongs to `rcons` and `rtail`, which must not be asked for a bit too many.

**Is it still right?** *The answers of a test inside `number` or a goal of `rcons` are written down,* so that each later run gives the same ones. With step 2 those that the first ball gives are not. They need not be: the first ball depends only on how the number is made, not on the bits of a run or on what other processes have found. So the same test in the next run finds the same ball and gives the same answer, and also leaves out its place in the list. This is proved in Lean (`proofs/EdoxaProofs/Tests.lean`, 2026-12-30; until then no proof covered the tests that are written down by their place): all runs of a goal that come to an end give the same number (`runs_agree`), in whatever order several processes run it, also if some tests are answered at once, and it is a number that the goal gives with right answers (`run_right`); what the first ball or a constant tells is right (`tells_right`); both together for `creal` are `creal_one`. The proof also shows the limit (`must_be_fixed`): a ball that is kept in a slot depends on what was asked before, so it may *not* be used in this way. The answers of the first ball are compared with those of the runtime on random formulas (`proofs/tells.edoxa`). Assumed, not proved: that a goal depends on nothing but the answers of its tests, which the compiler checks. A test program runs such goals with 8 workers (step 2).

**Goal.** Ackermann 2 80 in less than 0.4 ms, that is less than five times the time of iRRAM; no other program slower by more than 5%. After steps 1 and 2 it takes 0.38 to 0.47 ms at best, about 4.5 times iRRAM; after step 3 0.25 ms, 2.8 times: reached.

**What it does not do.** iRRAM computes with one global precision and starts the whole program again when it does not suffice. So a real number there is little more than two machine numbers on the stack. A `creal` can be kept, sent and asked again, so it stays an object of the heap. A factor of two to four on such programs will probably remain.

### Long loops with `creal`

*Status: built 2026-12-30, asked for by the user on that day.* In the race, iRRAM was up to 5.3 times faster in long loops with short numbers. Three causes, each found by measuring:

1. *A run with 65 to 120 bits computed with long integers*, although 20 places after 100,000 steps take about 100 bits, and each root went back to the library. Now `edoxac/runtime/ball128.h` does `+ - * /`, `min`, `max` and `sqrt` in machine numbers, the same balls to the last bit; where something does not fit, the long way is taken.
2. *A quotient had all bits of the run*, also if its operands were good for fewer (`goodBits` in `edoxac/runtime/bigint.cc`). The rule is in the Lean model too (`goodBits` in `Ball.lean`); the proof did not depend on the number of digits.
3. *Too many runs*, where the trial run is misled. Now a run writes down how far it came (`Watch`, `node_hint` in `edoxac/runtime/nodes.cc`), and two that stopped tell how many bits to try, eight times as many at most. In `Loop.lean` such a hint is any number.

And `creal N`, `min`, `max` and `sqrt` make their node without a formula, as `+` does.

| | before | now | iRRAM |
|---|---:|---:|---:|
| harmonic sum, 100,000 terms, ms | 59.9 | 23.4 | 10.8 |
| 10,000 nested roots, ms | 17.7 | 2.85 | 3.29 |
| sorting 10,000 roots, ms | 30.5 | 15.6 | 55.5 |
| Muller, 1,000 steps, ms | 23.1 | 6.7 | 5.4 |
| Muller, 10,000 steps, ms | 3,720 | 1,127 | 1,296 |

*Checked:* 11 million random operations against GMP (`edoxac/tests/ball128_test.cc`; run it after each change of `ball128.h`), `edoxac/tests/short_runs_test.edoxa`, three deliberate mistakes noticed; all suites. *What is left:* `exp` with few places (done, next section), Ackermann (3), and the memory of the graph (47 MB for 100,000 terms).

### Functions with few places

*Status: built 2026-12-30, asked for by the user on that day.* `exp`, `log`, `sin`, `cos`, `arctan`, `precise_pi` and `sqrt` are written in Edoxa. For few bits their steps took much longer than the arithmetic: Simpson's rule was 4.2 times slower than in iRRAM.

- `edoxac/runtime/functions.h` has them in C++, step by step as `lib/precise_reals.edoxa`, for up to 2,048 bits; the same balls to the last bit. With more bits the text in Edoxa runs (`exp_here` and so on), where other processes get their turn. *Library, C++ and Lean models belong together: change all three.*
- With up to 120 bits they compute in machine numbers (`ball128.h`, now for 4 bits and more).
- `node_go` calls them directly, without going back to the library.
- `Mag` copies its ten limbs as a whole instead of calling `memmove`.

| µs each, two runs | `exp` | `sin` | `log` | `arctan` |
|---|---:|---:|---:|---:|
| 5 places, before | 8.8 | 13.3 | 39 | 64 |
| 5 places, now | 1.8 | 1.9 | 6.5 | 12.5 |
| 20 places, before | 17.6 | 28 | 82 | 128 |
| 20 places, now | 4.2 | 6.5 | 12.7 | 21.6 |

In the race, Simpson's rule with 1,000 double pieces takes 9.45 ms instead of 39.4 (iRRAM: 9.53). `creal` is faster in 19 of 36 cases, and takes 0.97 times the time of iRRAM in the geometric mean.

*Checked:* `edoxac/tests/functions_test.edoxa` compares C++ and library on 10,000 balls with 1 to 2,048 bits, and the series by themselves; `proofs/check.sh` compares the C++ with the Lean models; 16 million random operations of `ball128.h` against GMP, half of them with few bits. Deliberate mistakes in the exponents, the number of terms and the pieces were noticed. *What is left:* Ackermann (2.9 times slower), the harmonic sum (2.1), the memory of the graph.

### Smaller and faster nodes

*Status: built 2026-12-30, asked for by the user on that day.* In the race iRRAM led in Ackermann's function (2.9 times) and in the harmonic sum (2.1 times), and `creal` held much memory. Each term of the sum made three nodes, and each node a second cell, the creal `made N`.

1. *Constants inside of the operations.* A constant with a numerator below 2^30 and a denominator below 2^31 stands in the node of `+ - * /` as one word, where the pointer to the operand was (`packed` in `edoxac/runtime/nodes.cc`). So `S + 1 / creal N` keeps one node, not two, and a run has no entry for the constant. The cell of `made N` is a part of the node's own cell, for a pointer into a cell keeps the cell. Counting (`N - 1` for small whole numbers) finds its result in a table at once. A fraction with a short denominator is divided by the processor, not by a function for 128 bits.

| | before | now |
|---|---:|---:|
| harmonic sum, 100,000 terms, ms | 25.3 | 16.9 |
| Ackermann 2 80, ms | 0.243 | 0.191 |
| harmonic sum, 1,000,000 terms, ms | 313 | 228 |
| the same, MB | 409 | 246 |

With 100,000 terms the process needs 42 MB instead of 47, but that is mostly garbage: the collector starts after 32 MB.

*Checked:* `edoxac/tests/creals_packed_test.edoxa`, against exact fractions, with constants at the ends of what fits, on both sides of each operation, and below an `rtail`; five deliberate mistakes noticed; 30 million random divisions as before; all suites.

2. *A node of 80 bytes instead of 112*, with its `made N`; a constant 64 instead of 96. A node has no number any more: its address says which one it is, and it is printed as `<<node>>`. The two slots for balls are made when the first ball comes, which most nodes never see. Constructor, arity and flags share one word, and the operation follows from the constructor. The working lists of a run are given back as soon as they are not needed.

| | at first | after step 1 | after step 2 |
|---|---:|---:|---:|
| harmonic sum, 1,000,000 terms, MB | 409 | 246 | 207 |
| the same, ms | 313 | 228 | 199 |
| sorting 100,000 roots, MB | 147 | 145 | 127 |
| 100,000 nested roots, MB | 48 | 48 | 39 |

In the race `creal` now takes 0.92 times the time of iRRAM in the geometric mean, Ackermann's function up to 2.4 times, the harmonic sum 1.5. *What is left:* of the 207 MB about 80 are nodes, about 40 the lists of the run, and the rest is garbage that waits for the collector. A creal keeps its graph, for somebody may ask for more digits; a long loop in `number G` keeps only the result.

### The harmonic sum

*Status: built 2026-12-31, asked for by the user on that day.* It was the last loop with short numbers, apart from Ackermann and Muller, where iRRAM led (1.1 to 1.4). Of 135 ns for one term, 43 went into the first ball of the node and 36 into the same sum with more bits in the run.

- *Not taken: first balls only when somebody asks.* This sum asks for no first ball but the last. But that one says how many bits the run takes, so all the others would have to be computed all the same, in a walk of their own.
- *A sum where x has all its bits and y ends below it* (`addBelow` in `ball64.h` and `ball128.h`): both get the exponent of x less 2, so x has two zeros at the end, and the rounded sum is x plus y, shifted. One shift and one addition instead of lengths, shifts and roundings with 128 bits.
- *n / d with less than 2^31 above and below*: moved so that the first quotient has 32 digits, two divisions of the processor give 64 of them, three give 96; it took four and five. The error is always 2.

The balls are the same to the last bit, so the proofs stand as they are.

| one term, ns | before | now | iRRAM | Arb |
|---|---:|---:|---:|---:|
| making the node | 74 | 46 | | |
| the run | 61 | 40 | | |
| both | 135 | 86 | 107 | 69 |

In the race the sum takes 0.84 to 0.89 of the time of iRRAM, all of `creal` 0.68 in the mean (0.71 before), and 0.95 of that of Arb.

*Checked:* 360 million random operations against the code before, 0 differ. That found two mistakes, both where y ends exactly two places below x, so that nothing of it is cut off. `edoxac/tests/ball128_test.cc` now tests `+`, `-` and `n / d` of `ball64.h` too, and sums of this kind; 34 million operations against GMP. Ten deliberate mistakes: eight were noticed; one changes nothing for fractions in lowest terms, and one was a test that could never fail, which is gone.

*What is left:* a term makes three cells (N, 1 / N and the sum), and a run looks for each node in memory twice.

### First balls for `exp` and the other functions

*Status: built 2026-12-31, asked for by the user on that day.* A test on a number with `exp`, `log`, `sin`, `cos` or `arctan` in it started a run, and so did a test on every number made of it. Since these functions take less than 0.1 µs with 64 bits (`edoxac/runtime/quick.h`), the first ball can be computed at once.

- *The ball that a run with 64 bits gives*, to the last bit (`firstCase` in `functions.h`), in machine words. For what `quick.h` is not for (0, log 2, very small angles) it goes the long way.
- *It must never stop the program.* There a function reports an error or asks for more bits. So there is no first ball for `exp`, `sin` and `cos` above 2^20 and `arctan` above 2^64, nor where little is known of the argument, or where `log` has no value. Such a number starts a run, as before, and there the error is reported.
- *The node is made without a formula*, as for `sqrt`, and *a run with 64 to 112 bits* takes the function in machine words too (`shortCase`).

| one number, ns | make, before | now | make and test | now | in a sum, 6 places | now | 15 places | now | 30 places | now |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `exp` | 53 | 92 | 2,780 | 125 | 323 | 165 | 492 | 323 | 883 | 708 |
| `log` | 55 | 146 | 2,580 | 183 | 397 | 241 | 658 | 474 | 1,143 | 990 |
| `sin` | 57 | 99 | 2,900 | 132 | 354 | 172 | 577 | 343 | 1,149 | 945 |
| `cos` | 61 | 98 | 2,870 | 270 | 374 | 170 | 597 | 357 | 1,148 | 941 |
| `arctan` | 61 | 136 | 2,860 | 166 | 404 | 223 | 665 | 445 | 1,126 | 932 |

A sum is faster too, though each number takes longer to make: the first ball of the sum now says how many bits the run needs. In the race Simpson's rule with 1,000 double pieces takes 1.17 ms instead of 1.60, 0.12 of the time of iRRAM and 1.3 times that of Arb (1.8 before).

*Proved:* the model of the first ball has the five functions (`Fn` in `proofs/EdoxaProofs/Tests.lean`), and `first_sound`, `tells_right` and `creal_one` hold with them (`fn_holds`).
*Checked:* 10 million random balls against the code before, also wide ones and those next to the limits: 0 differ, and no first ball stops the program. This found one case that did: for an exact ball with an exponent above 0 these functions ask for more bits, though none are missing. `edoxac/tests/first_balls_test.edoxa` compares the balls in random graphs, `proofs/tells.edoxa` what they tell with the model.
*What one sees:* `rtail [0, 1] (exp (-1))` prints as `2 * exp (-1) - 1`, the same number. Tests that need a number without a first ball take `sin 3000000` now.
*Left out:* H * X + M, as before, `from_exact`, `limit` and `number`, whose goals only a run can compute.

### Counting with `creal`

*Status: built 2026-12-30, asked for by the user on that day.* Ackermann's function with a real argument was the slowest case against iRRAM, 2.4 times. All its numbers are whole and below 1,024. They were made only once already, but to get from N to N - 1 took six calls: take the node out of the creal, look at it, read the number, look the result up.

- *The address is the number.* The whole numbers from -256 to 1023 now stand side by side in a fixed array (`edoxa_small_creals` in `nodes.cc`), 64 bytes apart, each made when it is first needed. Compiled code adds the distances (`inlineCreal` in `codegen.cc`) and reads only the tag of the result, which says that it has been made. Where one of the numbers is not in the array, the runtime does the operation as before.
- *`rtest` with such a number* and bounds with less than 2^30 above and below takes 64-bit arithmetic (`tinyBound`).
- *A copy of a term shares what cannot change:* a structure without variables is returned itself (`copyTermWith`). Before, the constant 1 in N - 1 was a copy, and not the one in the array. This also saves memory in lists of solutions, messages and tables.
- *`edoxa_undo`* returns at once if there is nothing to undo.

| Ackermann 2 80 | before | now | iRRAM |
|---|---:|---:|---:|
| run again and again in one process, ms | 0.197 | 0.10 to 0.11 | |
| in the race, ms | 0.225 | 0.146 | 0.100 |

In the race Ackermann's function now takes 1.4 to 1.5 times the time of iRRAM, before 1.6 to 2.4. All of `creal` takes 0.23 to 1.6 times, 0.87 in the mean, before 0.92.

A run of the race is the first one of its process, so it also pays for memory that is touched for the first time.

*What was left:* a mark before each test and the undo after it, about a fifth of the time. See the next section.

*Checks:* `tests/creals_small_test.edoxa`: sums and differences of 21 numbers at the borders in all pairs, tests with close, equal and long bounds, and six processes that need the same numbers for the first time; also with 8 workers and `--gc-stress`. Five deliberate mistakes are noticed.

### Tests decided in compiled code

*Status: built 2026-12-31, asked for by the user on that day.* Ackermann's function with a real argument was the last case where iRRAM led clearly, 1.5 times. Of 8.3 ns for a call, 34% went into the comparison with the two bounds, which were taken apart each time, and 23% into the mark before the test, its undo and the call of `rtest`.

For an `if` whose condition ends in `rtest L R X`, and has only constants and operations on `creal` before it, the compiler (`condition`, `quickTest` in `codegen.cc`) now makes three steps:

1. *The address.* If L and R are constants such as 1/4 (`fractionOf` works them out) and X is one of the whole numbers from -256 to 1023, X is below R or else above L, and its address says which: one comparison. There is no mark, and the bounds are not looked at.
2. *The first ball* (`edoxa_creal_side` in `nodes.cc`), for all other numbers and bounds. It binds and delays nothing, so there is no mark either.
3. *The way of before*, with a mark, if only a run can tell. There the errors are reported too.

If both sides are right, the answer is left, as before. A constant such as `creal 1` is known by its address too, so N - 1 is one addition.

| Ackermann 2 80, µs | before | now | iRRAM |
|---|---:|---:|---:|
| again and again in one process | 112 | 46 | |
| the first run of a process | 142 | 82 | |
| in the race | 142 | 74 | 96 |

In the race Ackermann's function takes 0.77 and 0.84 of the time of iRRAM with 10,000 calls, 1.1 to 1.4 with 500 to 3,000. All of `creal` takes 0.63 in the mean (0.68 before) and 0.87 of the time of Arb (0.93), and is faster than iRRAM in 27 of 36 cases.

*What is left:* what a process pays once, about 25 µs, for 20 pages of memory that it touches for the first time in `ack` and `digits` (0.75 µs each). iRRAM pays such costs too. Touching them before the clock starts would only make the race look better.
*Not taken:* `rtest` with a side, and `rtest` with more goals after it in the condition; they go the way of before.

*Checked:* `edoxac/tests/creals_quick_test.edoxa`: 14 pairs of bounds with whole numbers at both ends of the table and beyond, conditions that compute the number, bind something, stand in `not` or have more goals, tests that need a run, and the errors; also with `--gc-stress` and with 8 workers. The compiler before gives the same output, also with `-O0`. Of six deliberate mistakes four are noticed; the other two changed no answer in it (a guard against overflow, and a state that is the same anyway).

### The logistic map with few steps

*Status: built 2026-12-31, asked for by the user.* With 1,000 steps the logistic map took 1.6 times the time of iRRAM. Building the graph is only 3% of it.

- *The trial run* (`runtime/trial.h`) only looks for the number of bits. Its error was a whole number of thousands of bits; now a number has 64 bits, and its error is a floating-point number with an exponent of its own. As before, a trial proves nothing.
- *Sums and products* of up to 128 limbs (`runtime/raw.h`) are computed on the words of the balls where they are, with nothing made in between. The results are the same bit by bit, so the proofs hold for them as before. Longer numbers go the old way.
- *The order of a run* takes one walk over the graph instead of six: it writes down the operands of each node by their numbers, and the rest works on these lists.

| Logistic map, steps | 100 | 1,000 | 10,000 |
|---|---:|---:|---:|
| in the race, before, ms | 0.174 | 2.04 | 84.7 |
| in the race, now, ms | 0.124 | 0.746 | 64.2 |
| iRRAM, ms | 0.151 | 1.27 | 152 |

The Hilbert matrix with 40 rows gains too (10.7 ms, iRRAM 13.5). All of `creal` now takes 0.23 to 1.5 times the time of iRRAM, 0.79 in the mean, before 0.87.

*Checks:* `tests/raw_test.cc` (by hand, after each change of `raw.h` or `trial.h`) compares both files with the old functions: 2.5 million sums and products, every word and every stop the same, and 3 million trial operations with about the same number and error. Ten deliberate mistakes are noticed. It found one in the first version: 1 ± 2^-40 became 1 ± 1 when a trial was handed to a function of the library, which would have spoilt the guess.

### The functions with few places

*Status: designed 2026-12-31 with a prototype of `exp` ([quick.h](dokumentation/prototypes/quick_functions/quick.h)). All three steps are built and proved, for `exp`, `sin`, `cos`, `log` and `arctan`. Asked for by the user after the comparison with Arb.*

**Where it stands.** Nanoseconds for one call, in a sum of 1,000 of them with `creal` (less than 100 of these are for the sum), and in Arb by itself with 96 bits:

| | 10 places | 20 places | 50 places | Arb |
|---|---:|---:|---:|---:|
| `exp` | 1,480 | 4,750 | 6,440 | 190 |
| `sin` | 2,080 | 10,600 | 12,400 | 190 |
| `log` | 4,690 | 11,800 | 15,700 | 220 |
| `arctan` | 10,300 | 22,100 | 32,500 | 210 |

**Where the time goes.** Binary splitting is for long numbers. Here it works with dozens of numbers of one or two limbs, and each is an object with its own rounding. `log` and `arctan` call `exp` or `sin` and `cos` several times over, with more bits each time.

**The idea.** For up to 112 bits: fixed point with 128 bits, a table and a short series. No object is made and nothing is rounded on the way; all errors together are bounded once, at the end.

- *`exp`:* x = k log 2 + i/32 + j/1024 + u with u < 2^-10. Two tables (24 and 32 numbers) and 11 terms of the series.
- *`sin`, `cos`:* the same with π/2 in place of log 2, and tables of both. The two together, since each needs the other.
- *`log`:* x = 2^k m; m times two numbers from a table is 1 + u with a small u, and the logarithms of these two are in a table. Then a series.
- *`arctan`:* the direction (1, x) is turned back by i/32 and j/1024, which takes products only; then one division and a series. For |x| > 1 it is π/2 minus that of 1/x.

What does not fit goes the way of today: more bits, an error above 1/4, a large argument, or one so close to 0 that too few bits would be left.

**The prototype** of `exp`: 42 ns for one, in Arb 190. 386,000 random results with 40 to 112 bits, compared with Arb: none lies outside of its ball. In a sum with 20 places 4,750 → 514 ns, `log` through it 11,800 → 6,760. Simpson's rule, ms:

| Double pieces | today | prototype | FLINT |
|---|---:|---:|---:|
| 10 | 0.20 | 0.11 | 0.08 |
| 100 | 1.03 | 0.23 | 0.13 |
| 1,000 | 9.1 | 1.65 | 0.86 |

With 50 places nothing is gained, since the run then needs more than 120 bits. A second step with 256 bits would help there.

**What must not be lost: the proof.** `exp`, `sin`, `cos`, `log` and `arctan` are proved sound today, for a model that gives the same balls. A new way gives other balls, so it needs its own proof:

1. the product of the upper halves is too small by less than 3 units, never too large;
2. the rest of the series after 11 terms (there is such a lemma in `Exp`);
3. the sum of all errors, for `exp` below 32 units;
4. the tables: each number is checked by the kernel against the proved `exp`, `sin`, `log` and `arctan` with more bits, so nobody has to believe a program that wrote them.

**Steps**

1. `exp` in `runtime/quick.h`, called by `functions::exp`; with the model and the proof. *Done 2026-12-31.* 40 ns by itself; in a sum with 20 places 4,750 → 500 ns, `log` 11,800 → 6,700; Simpson with 1,000 double pieces 9.1 → 1.6 ms (iRRAM 9.5, Arb 0.88). In the race `creal` takes 0.71 times the time of iRRAM (0.80 before) and as long as Arb (1.1 before). `proofs/EdoxaProofs/Quick.lean`: `exp_sound`, the tables (computed again by the kernel), `quick_fits` (128 bits are enough); e^t is wrong by less than 13 units, and the ball has 20. `proofs/check.sh` compares the balls, e^t before rounding, and the digits of the tables. `tests/quick_test.cc` compares with Arb, by hand. The library's own text stays the way for more bits (`expLong`), and `functions_test` checks that the two ways meet.
2. `sin` and `cos`; then `log`; then `arctan`, each with model and proof. *`sin` and `cos` done 2026-12-31:* `quick::sinCos`, the pair in 35 ns (Arb 130); in a sum with 20 places a sine 10,200 → 620 ns, an arc tangent through it 21,300 → 10,500. Only one series: cos u = 1 − 2 sin² (u/2). `proofs/EdoxaProofs/QuickTrig.lean`: nothing is assumed of π, the kernel shows that the table's π/2 has a sine near 1 and a cosine near 0. An angle below 2^(p − 119) goes the long way, since too few bits would be left. The race hardly moves, for only one of its tasks has a sine. *`log` done 2026-12-31:* not the way above, but a guess and one correction: `quick::log` finds T near log m with 64-bit integers, a table and six terms, then d = m·e^(−T) − 1 with the proved `exp`, and log m = T + d − d²/2. 57 ns (Arb 132); in a sum with 20 places 6,700 → 680 ns. `proofs/EdoxaProofs/QuickLog.lean`: nothing is assumed of the guess or its table, a bad one fails the test of d and goes the long way. The race does not move, since its logarithms begin at 50 places. *`arctan` done 2026-12-31:* `quick::arctan`, a guess y as for `log`, then the point (a, b) with b/a = x turned back by y with the proved sine and cosine, and one quotient; a is a power of two, so there is no other long division, and above 1 y is π/2 − t. 87 ns (Arb 121); in a sum with 20 places 10,300 → 650 ns. `proofs/EdoxaProofs/QuickArctan.lean`: nothing is assumed of the guess, its table or π. 15 million results against Arb, none outside. Below 2^(p − 116) and above 2^64 it goes the long way.
3. The same with 256 bits, for 30 to 60 places. *Designed 2026-12-31, below; all are built and proved.*

**256 bits.** The prototype ([quick256.h](dokumentation/prototypes/quick_functions/quick256.h)) is the `exp` of step 1 with four limbs for two, for 113 to 244 bits; a sum of 1,000 numbers with D places asks for about 3.4 D + 40 of them. Three tables in place of two (i/32, j/1024, l/32768), so that u < 2^-15 and 13 terms are enough. A product of the upper halves takes 10 products of limbs and is too small by less than 7 units (not 5, as the prototype said; the proof found that). 6.9 million random results against Arb, none outside; the largest error was 27 units of 2^-254, and 40 were counted; with 7 it is 56.

84 ns by itself, 74 if the last terms take only 128 bits, Arb with 240 bits 197. Eleven ns are not worth a second kind of product in the proof, so: 256 bits for all. In a sum of 1,000 `creal`, and for Simpson's rule with 1,000 double pieces, µs for one function or piece:

| Places | `exp` now | prototype | Simpson now | prototype |
|---:|---:|---:|---:|---:|
| 30 | 4.8 | 0.95 | 9.4 | 2.4 |
| 50 | 5.6 | 0.95 | 11.3 | 2.5 |
| 60 | 6.0 | 6.0 (242 bits, the limit was still 240) | 11.8 | 2.6 |
| 66 | 6.5 | 6.4 | 12.3 | 12.3 |

`log` through it, 50 places: 8.0 → 3.8.

- *The code:* `runtime/quick256.h` with its own tables; `functions::exp` asks `quick`, then `quick256`, then `expLong`. The ball comes in and goes out as a long one, for `Ball128` ends at 120 bits.
- *The proof:* the lemmas of `Quick.lean` speak of h = 2^-128 and of products that lose 3 units. They are to be stated for any h = 2^-n and any loss, and used twice; only the table checks (with 300 bits), the count of errors and 'enough bits' are done again. `log` and `arctan` assume nothing of their guess, so theirs carries over.
- *The guess of `log` and `arctan`* has about 50 right bits; for 256 a second step is needed: first the 128-bit function, whose ball need not even be believed, then the correction with 256 bits. Its square is then below 2^-220, so the term d²/2 stays and d³ goes.
- *`exp` done 2026-12-31:* `runtime/quick256.h`, called by `functions::exp256`. In a sum of 1,000 `creal` 0.9 µs with 30 to 60 places (5.3 before with 50), Simpson 2.3 (11). `proofs/EdoxaProofs/QuickExp256.lean`: `exp_sound` for all three ways, the tables computed again by the kernel, `fits256`; `Unit`, `prod_near` and `powers_near` in `Quick.lean` now speak of any h. 19 million results against Arb, none outside, the largest error half of what is counted. The race hardly moves, since its task with 50 places has the other functions too.
- *`sin` and `cos` done 2026-12-31:* `quick256::sinCos`, called by `functions::sinCos256`. Two tables (i/32, j/1024) and the sine to u^19; a third table would save 2 of 31 products. In a sum with 50 places a sine takes 1.2 µs (10.3 before), an arc tangent through it 3.8 (15.0), a logarithm 3.8 (8.0, through `exp`). `proofs/EdoxaProofs/QuickTrig256.lean`: `sinCos_sound` for all three ways, `alternate_near` for a series with changing signs of any length, `trig_fits256`; nothing is assumed of π. 13 million pairs against Arb, none outside, the largest error a quarter of what is counted. An angle below 2^(p − 244) goes the long way.
- *`log` done 2026-12-31:* `quick256::log`, called by `functions::log256`: the guess with 64 bits, one step with 128 (`quick::logRest`), one with 256. In a sum with 50 places 1.1 µs (3.8 through `exp`, 8.0 before that). `proofs/EdoxaProofs/QuickLog256.lean`: `log_sound` for all three ways; nothing is assumed of the first two steps, since |d| < 2^-110 is tested. 11 million results against Arb, none outside. A result below 2^(p − 245), so for x next to 1, goes the long way; log 1 is exact. The comparison with the model found that t above 1/2 did not fit into a signed number, so that x a little above a power of 2 always went the long way.
- *`arctan` done 2026-12-31:* `quick256::arctan`, called by `functions::arctan256`: the guess with 64 bits, one step with 128 (`quick::arctanTurn`), one with 256, and a quotient of three limbs by four. In a sum with 50 places 1.1 µs (3.8 through `sin` and `cos`, 15.0 before that). `proofs/EdoxaProofs/QuickArctan256.lean`: `arctan_sound` for all three ways; nothing is assumed of the first two steps, their tables or π, since |e| < 2^-110 is tested. 19 million results against Arb, none outside; the error counted, 540 units of 2^-256, is about eight times the largest found. All of twelve deliberate mistakes were noticed. Below 2^(p − 244) and above 2^64 it goes the long way.
- *Order:* `exp`, then `sin` and `cos`, `log`, `arctan`, each with model, proof, comparison and Arb, as before.

**Checks.** Each function against Arb on random balls, also at the borders of the tables and next to multiples of log 2 and π/2; the model against the runtime, bit by bit, as `proofs/check.sh` does for the others; the race; deliberate mistakes in the tables, the reduction and the error.

### The functions with 80 to 1,300 places

*Status: designed 2026-12-31 with a prototype ([fixed.h](dokumentation/prototypes/quick_functions/fixed.h), [test_fixed.cc](dokumentation/prototypes/quick_functions/test_fixed.cc)); steps 1 and 2, `exp`, `sin` and `cos`, built on the same day; step 3 is not taken. Asked for by the user: with 1,000 places the functions were the last case where Arb led by far, 3.8 times in the race.*

**Where it stands.** Above 244 bits the work is done by binary splitting. µs for one call with √2, in the C++ runtime and in Arb:

| Places | `exp` | Arb | `log` | Arb | `sin` | Arb | `arctan` | Arb |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 60 | 0.20 | 0.22 | 0.27 | 0.19 | 0.30 | 0.24 | 0.38 | 0.23 |
| 80 | 5.9 | 0.29 | 7.7 | 0.25 | 14 | 0.33 | 14 | 0.30 |
| 300 | 19 | 2.3 | 29 | 2.0 | 39 | 2.3 | 56 | 2.7 |
| 1,000 | 73 | 13 | 103 | 16 | 140 | 21 | 190 | 26 |

There are two losses. Binary splitting starts too early: it is made for tens of thousands of places, and next to 80 places it is 20 to 50 times slower than Arb. And above 2,048 bits, some 600 places, the library does the same steps in Edoxa, for twice the time.

**The idea.** Fixed point as in `quick256.h`, but with n limbs, n = 5 to 72, and only two new functions, `exp` and the pair `sin`, `cos`. `log`, `arctan` and π already go through these two, with three times the bits in each step, and gain by themselves.

- *Reduction:* by log 2 or π/2, then three tables (i/32, j/1024, l/32768), so u < 2^-15.
- *Series:* the powers up to u^m with m about the root of the number of terms, then Horner's scheme in u^m (Paterson and Stockmeyer). In between there are only products and quotients by one limb. With 1,000 places `exp` has about 160 terms and 25 long products.
- *Fewer limbs:* a term that is later multiplied by a high power of u needs only its upper limbs. That saves a quarter.
- *`log` and `arctan`* start from the result with 256 bits instead of from 8, for an argument cut to 250 bits. The proofs hold for any start, since the error is computed from what is left.
- *π* is read from the table that the reduction needs anyway.
- *The limit* `FunctionBits` goes from 2,048 to 4,500 bits. A call then keeps its worker for less than 0.1 ms, which other processes do not notice. For more bits the library goes on as today.

**What the prototype shows.** µs, in the runtime; for the first four the factor to Arb in brackets:

| Places | `exp` | `log` | `sin` | `arctan` | π |
|---:|---:|---:|---:|---:|---:|
| 80 | 0.57 (1.9) | 2.5 (9.7) | 1.0 (3.2) | 3.4 (12) | 0.05 |
| 300 | 2.4 (1.0) | 8.1 (4.0) | 4.3 (1.9) | 11 (3.9) | 0.08 |
| 1,000 | 20 (1.5) | 35 (2.2) | 35 (1.8) | 55 (2.1) | 0.10 |

A whole request to `creal` with a new argument, from the graph to the digits, now → prototype:

| Places | `exp` | `log` | `sin` | `arctan` | the expression of the race |
|---:|---:|---:|---:|---:|---:|
| 100 | 14 → 7 | 17 → 10 | 22 → 8 | 24 → 11 | 59 → 17 |
| 300 | 31 → 13 | 40 → 19 | 52 → 15 | 68 → 21 | 165 → 39 |
| 1,000 | 148 → 45 | 200 → 61 | 237 → 60 | 376 → 81 | 895 → 179 |

20,000 random balls with 245 to 4,445 bits against Arb: all contain the number, none is wider than expected. The largest error of the parts was 9 units of the last limb (without the short product below); a ball of 512 units costs nothing, since the lowest limb is there for that.

**Not taken.** Only the upper half of a long product, less than 10% and up to 24 limbs only, with a larger error and a proof of its own. The cosine as √(1 − sin²): 20% above 700 places, but slower below 300, so there would be two ways. Tables made at the first use: they would save 167 KB in each program (15%), but a short program would pay some 0.3 ms, and the proof would have to speak of a memory. With two tables in place of three it is about 110 KB, and `exp` with 1,000 places takes 18% more. *Decided by the user:* three.

**The proof.** As for 256 bits the model does the same steps and must give the same balls. New is that n is a variable:

1. a product cut to n limbs is too small by less than one unit: simpler than with 256 bits, since the whole product is formed;
2. the series as a loop, with the invariant "a / c is the sum of the terms so far, wrong by less than k units", for any n, any m and any signs;
3. the terms with fewer limbs: what is cut off is below one unit after the powers that still come;
4. the rest of the series from the number of terms (`terms` has this lemma in `Exp`);
5. the tables with 4,608 bits, computed again by the kernel. All of them at once may be too slow; then the first number of each table by `expLong`, and each other one as a product with it, whose error is known;
6. `log` and `arctan`: the other start needs no lemma (`logStep_sound` holds for any y).

**Steps**

1. `exp` in `runtime/fixed.h`, with tables, model, proof, comparison and Arb; `FunctionBits` = 4,500 here and in the library; the start of `log`.
   *Done 2026-12-31, but for the start of `log`*, which moves to step 2, since the library and its model must change with it. `fixed::exp` is asked after `quick256`. µs in the runtime (Arb): 80 places 0.45 (0.29), 300 2.4 (2.3), 1,000 20 (13; before 73); `log` with 1,000 places 37 (16; before 103). Through `creal`, before → now: `exp` 100 places 14 → 7, 1,000 148 → 46; `log` 1,000 200 → 65; the expression of the race 59 → 47, 165 → 130, 895 → 427. A program is 67 KB larger. 
   *Proof:* `proofs/EdoxaProofs/Fixed.lean` (`exp_sound`), for any number of limbs, any length and both signs of the series, so that step 2 can use it; the error is at most 64 units of the last limb. `FixedTables.lean`: e^(1/32768) and log 2 by `expLong`, the other numbers as powers, checked by the kernel in 9 s.
   *Checked:* 1,250 results of the part and the whole function against the model, 0 differ; 8 million random numbers against Arb (`edoxac/tests/fixed_test.cc`, by hand, also with sanitizers and with plain limbs): all inside, the largest error 4.2 units. Where -x lies next to a multiple of log 2 the function refuses, and the long way is taken. Of 14 deliberate mistakes the comparison notices 9; two change only the time, one a limit that is never reached, one a sign that only `sin` and `cos` will use, and the last, a lost borrow, is found by `fixed_test`.
2. `sin` and `cos`; the start of `arctan`; π from the table.
   *`sin` and `cos` done 2026-12-31.* `fixed::sinCos` is asked after `quick256`; an angle near 0 takes more limbs in place of the long way. The cosine is 1 - v d²/2 with d = sin(u/2) / (u/2), a series in v/4 with the same powers and four times the factors: 2 products more than a series of its own, but no new theorem about the cosine. µs in the runtime (Arb): `sin` 80 places 0.8 (0.3), 300 4.7 (2.3), 1,000 38 (21; before 140); `arctan` with 1,000 places 62 (27; before 190). Through `creal` the expression of the race takes 20, 44 and 193 with 100, 300 and 1,000 places; at the start of this plan it took 59, 165 and 895. In the race the functions with 1,000 places take 1.1 times the time of Arb, before 3.8; all of `creal` takes 0.60 of iRRAM and 0.83 of Arb. A program is 117 KB larger.
   *Proof:* `FixedTrig.lean` (`trigF_near`, `sinCos_sound`): the loop is that of `exp`, with changing signs. `FixedTrigTables.lean`: the kernel computes sin and cos of 1/32768 and of the number for π/2 by `sinCosLong`, and all others by adding angles, in 17 s.
   *Checked:* 5,000 more results against the model, 0 differ; over a million random numbers against Arb, all inside, the largest error 4.4 of 64 units. Of ten deliberate mistakes the comparison notices seven. Of the others a wrong rounding of the quarter turns only takes the long way, which `fixed_test` finds; another number of groups still gives right sums; and one unit in the last limb is below what a ball shows.
   *Not taken:* the better start of `log` and `arctan`, and π from the table. The expression of the race with 1,000 places takes 193 µs without them and 179 in the prototype with them, which is not worth two more proofs and a second text of these steps.
3. The last step of `log` and `arctan` in fixed point too, for 80 to 200 places, where they are still 5 to 12 times behind Arb. Only if step 2 shows that it matters. *Not taken:* the gap in the race is closed; more speed here would serve few programs.

**Checks.** The comparison of the model with the runtime bit by bit, with all n from 5 to 72; Arb by hand on random balls, at the borders of the tables and next to multiples of log 2 and π/2; the largest numbers in every limb, for the carries; two processes at the same time on several workers, since the prototype's buffers are static and must become the worker's own; x86-64 with the plain loops; deliberate mistakes; the race.

### What a program with exact reals lacks: the robot arm

*Status: found 2026-12-31 by writing [robot_arm.edoxa](edoxac/examples/robot_arm.edoxa), asked for by the user; items 1 to 4 are built.* The arm has two links in the plane and a round obstacle. The program proves that the links are clear of it on a whole movement.

1. *Done:* `angle X Y`, which C calls `atan2`. Two formulas share the plane; the two answers may be a full turn apart, which for a joint is another movement.
2. *Done:* `Q * X` for a rational Q, by a declaration for any type, `conversions creal_ratio.` (reference §13.11). A clause is read with conversions only if it has no types without, so no program changes its meaning. Polynomials take rationals in the same way.
3. *Done:* `surely_above X D Tol` and `surely_below`: what is not proved fails.
4. *Done:* `X < Y` with a `creal` says why there is no `<`, and what to use.
5. Designed (next section), the most useful one: to prove something for a whole interval. The program works out by hand how far the arm can move in a part of its way. With a number that is only known to lie in [A, B], the bounds of `F X` would come from the operations themselves.
6. Open: `real_solutions` takes only polynomials with rational coefficients, so a hand at (sqrt 2, 1) cannot be asked for.
7. Open: it needs the program Singular, for two circles too.
8. Open, small: `printf` has no format for a `creal`; a parameter of an abstraction cannot be a pattern (`[X, Y]\ ...`); `X = sqrt 2` needs `creal 2`.

### Whole intervals: a function on all numbers from A to B

*Status: designed 2026-12-31, asked for by the user after the robot arm (item 5 above), with a prototype that counts pieces ([pieces.py](dokumentation/prototypes/whole_intervals/pieces.py)). Steps 1 to 4 are built.*

**The aim.** To prove F x > D for *all* x from A to B, and to compute the least value of F there as a `creal`. So far a program can only ask about one number. The robot arm had to work out by hand how far it can move in a part of its way; for another function that is a new piece of mathematics each time, and a mistake in it is not noticed.

```edoxa
surely_above_on [A, B] F D Tol          -- it is proved that F x > D for all x from A to B; if it fails, F x < D + Tol for some x there
surely_below_on [A, B] F D Tol
above_on [A, B] F D Tol Answer          -- the same with an answer: everywhere, or except_at T, a rational T with F T < D + Tol
least    [A, B] F                       -- a creal: the least value; greatest is the other one
```

With it the movement of the arm is `above_on [0, 1] (t\ clearance (posture_at t)) 0 safety Answer`; `pieces`, `way` and the bound (upper + lower) |dA| + lower |dB| go away.

**The idea.** A program of LRT may be given a number of which only an interval is known. What it says then is true of every number in the interval, for more knowledge never takes an answer back. So F is run once on the interval itself. If that does not tell enough, the interval is cut in two. On [0, 1] finitely many pieces suffice if F is continuous and F x > D everywhere. This is no change to LRT: F is an ordinary program, and only its argument is new. (Real PCF has been extended with operators for the supremum and for integration by Edalat and Escardó; to be read before the paper speaks of it.)

**What the prototype shows** (runs of F):

| | the operations alone | with derivatives | with slopes |
|---|---|---|---|
| the arm is clear, first way | 15 | 15 | 15 |
| the arm is clear, second way | 27 | 27 | 27 |
| greatest value of x (1 - x), to 10^-3 | 127 | 19 | 19 |
| the same, to 10^-9 | 136,195 | 59 | 59 |
| x cos x on [0, 3], to 10^-9 | 175,489 | 89 | 85 |
| sin x + sin 3x / 2 on [0, 6], to 10^-9 | 295,917 | 151 | 151 |

- To prove a distance the operations alone are enough: the arm takes 8 and 14 pieces, where the bound made by hand took 8 and 9.
- To find a least or greatest value inside of the interval they are not: each digit more takes about three times as many pieces. With slopes each digit takes about the same number again, 7 to 17 here.
- **Slopes, not derivatives.** A slope of F on a piece with the middle m is an interval that holds (F x - F m) / (x - m) for all x of the piece; then F x is in F m + S (x - m). It needs about as many pieces. But it exists for `min`, `max` and `abs` too, and its rules are algebra: x y - m n = (x - m) y + m (y - n). In Lean they hold in every ordered field, as our proofs so far; derivatives would need the mean value theorem, which we do not have.

**What the library cannot do yet**, tried with `graph_between A B` as the argument inside of `approximate`:

- A run that cannot tell begins again with more bits, up to 2^20. Here that is no use, since the interval stays as wide. With 64 pieces to begin with, the arm had no answer after 50 s. Such a run must end at once, and the piece be cut.
- A ball wider than 1 and than half of its number stops the run (`roundTo`). That is right for a number; here such balls are ordinary.
- A ball that stands for an interval must not be kept in a node as what is known of a number.

So it gets a walk of its own over the graph, not the runs of `creal`.

**The design.** F is applied once to a node of a new formula, the *variable*. That gives the graph of F x. A walk in C++ computes three balls for each node that depends on the variable: on the whole piece, in the middle, and the slope. All other nodes are ordinary numbers: one ball, slope 0, computed once for all pieces. The table of the walk is its own; nothing goes into the nodes.

- *Operations:* `+ - * /`, `~`, `abs`, `min`, `max`, `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan`, powers. An operation that says nothing on the piece (a divisor that may be 0, a `log` at 0) gives "nothing known", which is no error: the piece is cut.
- *A test in F:* `rtest` on the variable is decided when the graph is made. So if F tests it, the graph is made anew for each piece, and the variable carries the bounds of the piece. If the test cannot tell, the piece is cut. An answer that is right for all numbers of a piece is right for each, so choices do no harm. (Not so: see step 1.)
- *`limit`, `number`, `rcons`, `rtail`, `cut`* with the variable inside: refused with an error at first. Without it they are numbers like others.
- *Bits:* 64 to begin with; more only if the pieces get so short that rounding is what is in the way. `least` to N places uses as many bits as N takes.
- *`least`* is a number given by a procedure that refines a list of pieces; it drops those that cannot hold the least value, and keeps the rest from one request to the next.
- *An end.* If F x is between D and D + Tol somewhere, either answer may come. F may have a place where it is not known on any interval, as 1 / (x - 1/3). Then pieces shorter than 2^-60 of [A, B] are an error that names the place.
- *F must only compute*, as for `approximate` (`repeats`).

**Steps.**

1. `above_on`, `below_on`, `surely_above_on`, `surely_below_on` with the walk, without slopes. The arm is rewritten with them. Aim: below 1 ms for its two ways; estimated from some 50 nodes and 20 to 50 ns for each ball, not measured.
   *Done* (reference §14.19): `edoxac/runtime/box.h`, `edoxa_node_box_tells` in `edoxac/runtime/nodes.cc`, `edoxac/lib/creals.edoxa`; `edoxac/tests/whole_intervals_test.edoxa`, `edoxac/tests/box_test.cc`. The two ways of the arm take about 0.5 ms together. What differs from the design:
   - An interval is kept by its two ends, with 64 bits each, and not as a ball: with a middle and a radius the square of a number near 0 may come out below 0, and then it has no root.
   - Where both answers of an `rtest` on the argument are right, F is run with each. The design said that choices do no harm. That was wrong: a piece proves only the branch that it took, and F may take the other one.
   - `except_at T` is an end of a piece on which all of F is below D + Tol; the middle is not tried by itself.
2. Slopes, `least` and `greatest`. Measured against the prototype: as many runs of F.
   *Done* (reference §14.19): `box::Slope` and `box::slopeOf` in `edoxac/runtime/box.h`, ends of any length in `edoxac/runtime/box_long.h`, `BoxWalk` and `edoxa_node_box_least` (then `edoxa_node_box_ends`) in `edoxac/runtime/nodes.cc`, `least_on`, `greatest_on`, `least`, `greatest` in `edoxac/lib/creals.edoxa`; `edoxac/tests/least_test.edoxa`, `edoxac/tests/slope_test.cc`.
   - Runs of F to 10^-9, before with the prototype: x (1 - x) 5 (59), x cos x on [0, 3] 42 (85), sin x + sin 3x / 2 on [0, 6] 93 (151). Fewer, because a slope that is never below 0 says that F is nowhere smaller to the right of the middle, so half of the piece goes; and then the end is tried as the place m, which ends the search if the least value is there.
   - `least` is a `limit`, and that asks for 2^-50 even for few places, so 64 bits are not enough. The ends get more bits when rounding is what is in the way: 128, 256 and so on. 1,000 places of the greatest x cos x take 1.5 s, 4,141 runs.
   - Each request begins anew and keeps no pieces from the one before, other than designed. `limit` makes few requests, so it is not worth a store of its own yet.
   - `above_on` tries the values alone first and the slopes only where these do not tell.
   - Where the least value is so flat that intervals do not see it (fourth order with much that cancels, or a constant in disguise), it ends with an error after 100,000 pieces. Second slopes would help; not planned.
3. Lean: each rule holds for all x of the piece. The intervals have ends of their own instead of balls (step 1), so their few rules are new, as are those for slopes, and that the answer `proved` is right for the whole procedure. That it ends for a continuous F comes after that, and is harder.
   *Done*: `proofs/EdoxaProofs/Box.lean`, for `above_on`, `least_on` and `least`, with any number of bits and tests of the argument. The digits of the arithmetic on ends are tested, not proved.
   - **The proof found a mistake in steps 1 and 2.** Where a piece showed only one answer of an `rtest` to be right for all its numbers, only that one was followed, though the other one may be right for some of them. So `above_on [1/20, 1/5] F 0 (1/10)` said `everywhere` for F x = if rtest 0 (1/10) x then -1 else 1, and F (1/20) may be -1. Of 120 random functions with tests 9 had a wrong answer. Now an answer is left out only if it is proved wrong for the whole piece (`box_answers`, `answers_on`, `code_of_all`); if only such an answer gives a value below D + Tol, the two ends are tried by themselves. If the argument itself is tested, its bounds are compared without rounding.
   - **That the search of `above_on` and `above_in` ends** is proved in `proofs/EdoxaProofs/BoxEnds.lean` (2027-01-01): if it did not, pieces without an answer would shrink to a number x, where the boxes become as exact as one likes, and there a small piece has an answer. It needs a value of F everywhere, and no x where a tested number is exactly a bound of its test and only one answer gives a value above D. It also needs pieces that become short in all directions. The program did not see to that, for it followed the slopes alone; now every eighth cut is through the longest interval. The limits on the depth and on the number of pieces are not part of the proof, nor is the end of `least_on`.
   - A root whose argument may be a hair below 0 has no slope there: it counts as 0, and the rule for the slope would be another one.
4. Several variables: `surely_above_on` with a list of intervals and F on a list. Then the arm can be proved clear though each joint is off by up to a tenth of a degree, which is what an engineer asks. The number of pieces grows quickly with the number of variables; two or three are realistic.
   *Done* (reference §14.19) as `above_in`, `below_in`, `surely_above_in`, `surely_below_in`: names of their own, for F has another type. `spans` in `edoxac/lib/creals.edoxa`, `BoxWalk` in `edoxac/runtime/nodes.cc`; `edoxac/tests/several_numbers_test.edoxa`.
   - One number is the case of a list with one interval: `above_on` uses the same code, with the same answers as before.
   - A node has one slope for each argument, all from the middle of the box. The rules are those of step 2, slope by slope. The argument whose slope times its width is the largest is cut; without slopes the longest.
   - Where an answer of a test is right for only some numbers of a piece, all its corners are tried, as the two ends were.
   - The arm with both joints off by up to 1/10 degree at any moment: the two ways that are clear without errors are proved clear with them too, in a few hundredths of a second for all four. The other two are blocked without errors already.
   - 216 random functions of two and three numbers, a third of them with tests, against all allowed values on a grid: none wrong; each deliberate mistake in the slopes was found.
   - Proved in Lean: `proofs/EdoxaProofs/Box.lean` was generalised from one argument to any number, as the code was, so there is one proof for both. In every rule F x - F m is the same sum of multiples of the differences of the operands for all arguments (`steeps_two`).
     Which argument is cut does not matter for the answer. The proof found no mistake this time.
5. All zeros of F from A to B, built 2027-01-01: `zeros`, `zeros_on` (reference §14.19); `found` in `edoxac/lib/creals.edoxa`, `edoxa_node_box_way` in `edoxac/runtime/nodes.cc`; `edoxac/tests/zeros_test.edoxa`; `proofs/EdoxaProofs/Zeros.lean`.
   - A piece has no zero if its box is above 0 or below it. It has at most one if F rises or falls on it. The slopes of step 2 do not show that, for they hold for the middle and one other place only. So the walk is run with a middle that may be any place of the piece; then the same
     rules give a slope for each two places. With the signs at both ends known, there is one zero or none, and `inverse` computes it; what its caller has to answer for is proved then.
   - Whether F touches 0 cannot be decided. So the answer has a second kind, `unclear P Q`, and the search always ends.
   - A zero exactly on a cut is in neither half for certain, and cuts at 1/2 meet many of them (x^3 - x on [-1, 1]). So a cut is made where the sign of F is known, out of five places. At A and B the search may look beyond them, by up to Tol.
   - Proved in Lean: every zero of F from A to B lies in an interval of the list; each `zero_at` has exactly one zero in its interval; they are in order and do not overlap. That there is a zero where the sign changes needs no theory of continuous functions, for the slope bounds how fast F
     changes. Assumed: F gives one number for each x. That `inverse` finds it is not part of this proof.
   - 360 random functions, a third of them with tests, against the changes of sign on a fine grid: 354 right with 297 zeros, 6 errors, each for a function that is 0 on a whole interval; none wrong. With the middle of step 2 in place of any place, wrong answers were found at once.
6. The least and greatest value of a function of several numbers, built 2027-01-01: `least_over`, `greatest_over`, `least_in`, `greatest_in` (reference §14.19); `edoxa_node_box_least` in `edoxac/runtime/nodes.cc`; `edoxac/tests/least_over_test.edoxa`.
   - One number is the case of a list with one interval, in the library, the runtime and the proof.
   - For one number, a slope from the middle that is never below 0 lets half of the piece go. For several that is wrong: the slope for x from the middle says nothing of x where y is not in the middle. So the slopes for any two places are used here, as for `zeros`. If F nowhere falls when x grows, wherever the others are, only the side with the
     least x is kept. These slopes are wider, so they are computed only if the ones from the middle have a sign.
   - 30 places: 0.02 to 0.04 s for functions of two numbers, 0.48 s for one of three. 1,000 places of the greatest x cos x take 2.0 s in place of 1.74 s, as the one version for all costs about 15 percent more.
   - 216 random functions of two and three numbers, a third of them with tests: 206 right, 10 errors, none wrong. The errors: functions whose least values lie all along the bound of a test, which takes too many pieces. Deliberate mistakes in the program gave wrong answers that were found.
   - Proved in Lean: the section on the least value in `proofs/EdoxaProofs/Box.lean`, now for any number of arguments.
   - **That this search ends** is proved in `proofs/EdoxaProofs/LeastEnds.lean` (2027-01-01). Else some part, a half of it, a half of this, and so on, would all be kept. They shrink to a place x, where the bound for the part and the one for its middle come as close as one likes to values of F x. But no middle is better than the best value
     found, so a part is dropped once its bounds are no more than Eps apart. Asked for: F has a value everywhere, and two values that it may have in one place, also by an answer whose bound is met exactly, are less than Eps apart. The limits on the depth and on the number of parts are not covered.
   - The proof needs boxes that become exact. `least` took more bits only where the value in the middle asked for them, and nothing shows that this is enough. Now it takes more on deeper levels in any case, as `above_on` does: the same digits, and 0 to about 7 percent more time in four measurements.

**Not now:** integrals (with slopes alone, each digit costs about three times as much as the one before), and the zeros of several functions of several numbers.

**Checks.** Each answer `proved` against many points, and `except T` by computing F T; functions whose least value is known; deliberate mistakes in each rule for slopes; pieces on both sides of a corner of `min` and `abs`; the numbers of the prototype.

### Numbers given by a cut

*Status: designed 2026-12-30, with a prototype ([cut.edoxa](dokumentation/prototypes/cut/cut.edoxa)); done. Asked for by the user after comparing LRT with Marshall, Clerical and ERC.*

**Why.** Today a number comes from operations, from `limit`, or digit by digit from `rcons`. A root of an equation or the inverse of a function needs an algorithm of its own each time. In Marshall (A. Bauer, P. Taylor) a number is given
by what lies below and above it: √a is the x with x² < a on one side and x² > a on the other. That suits a logic language, which says what is wanted.

**What is different here.** Marshall gives two predicates, each of which may run for ever, so both have to be tried in turns. That is the parallelism which LRT leaves out. We ask for one goal that always ends:

```text
type cut      list rational -> (rational -> rational -> side -> o) -> creal -> o.
cut [A, B] Side X         -- for rationals P < Q, Side P Q S says that X < Q (left) or that X > P (right)
sqrt 2:                   cut [0, 2] (p\ q\ s\ rtest (p * p) (q * q) (creal 2) s) X
```

That is `rtest` for a number which is not there yet: a number is known if it can be tested. Where both answers are right, either may come; `rcons` runs its goal once, so the choice stays and X is one number.

**It is a program of LRT, not a new construct.** With [-1, 1] and the test at -1/4 and 1/4: `left` gives `rcons [-1, 1/4]` of the rest, `right` gives `rcons [-1/4, 1]`. So each step keeps 5/8, and soundness, coherence and completeness hold as they are proved:
if `Side` always ends, X converges. Also a test with real bounds U < V is one: `apart U V X` is `rtest 1/4 3/4 ((X - U) / (V - U))`. So the core stays as it is.

**Inverse functions.** `inverse [A, B] F Y X`: the X in [A, B] with F X = Y, for F strictly increasing. Side P Q is `apart (F P) (F Q) Y`. F need not have a derivative.

**Fast.** Each step above gains 0.7 bits and costs a run. The remedy is *quadratic interval refinement* (J. Abbott): guess, by the straight line through the ends, an interval 2^K times narrower; two tests say if X is in it; if so K is doubled,
else 5/8 are kept and K is halved. The guess proves nothing, the tests do: a bad one costs time, never a wrong digit.

Measured on 2026-12-30 (M3 Max, whole programs, best of 5, digits checked with Python's `decimal`), in ms:

| Places | ∛2, plain | ∛2, fast | ∛2 as exp (log 2 / 3) | x = cos x, plain | x = cos x, fast |
|---:|---:|---:|---:|---:|---:|
| 40 | 34 | 4 | 5 | 55 | 7 |
| 160 | 622 | 5 | 5 | 836 | 12 |
| 1,000 | | 6 | 6 | | 23 |
| 3,000 | | 8 | 8 | | 64 |

(The third column was measured best of 3, while the Linux tests ran.) Right as well: x³ = 0, where the tangent is flat; exp (200 (x - 1)) = 1/3, which is steep; x² = 0 at the end of the interval.

**What can go wrong.** If Y is not between F A and F B, or `Side` lies, X is a number all the same, and mostly an end of the interval: x² = -1 on [0, 1] gives 0. That cannot be tested in general, for F A = Y cannot be. But Y < F A can, if it is so by more than a
given width. Clerical's semantics counts a program with a wrong limit as erroneous, for a similar reason.

**A mistake found on the way, in `rtest`** (repaired 2026-12-30, `until_double` in `edoxac/lib/precise_reals.edoxa`; test in `creals_lrt_test`): if a run on a `creal` stopped for a divisor that 64 bits cannot tell from 0, the next one had more bits, but found the
operands known with 64 and used them again, until it gave up. Now it asks them for more too.

**Decisions proposed**

1. *Two names:* `cut [A, B] Side X` for any number that can be tested, and `inverse [A, B] F Y X` for increasing functions, always fast. A decreasing F needs nothing special: (Y - F A) / (F B - F A) is the same for ~ F and ~ Y.
2. *In `creals`*, with any rational A < B, not only within [-1, 1].
3. *`inverse` checks its ends* once, to a small width: an error if Y lies outside by more than that. The manual says what is not found.
4. *No `cut` with two predicates.* It would need a run in turns. If it is wanted some day, it is a construct on processes, as Clerical's `case`, and not part of LRT.

**Steps**

1. *Done 2026-12-30:* `cut`, `inverse` and `rtest_between` in `edoxac/lib/creals.edoxa`; `edoxac/tests/creals_cut_test.edoxa` (40 cubic polynomials with rational roots; falling, flat, steep, with a corner, at the ends, an inverse of an inverse, five errors; eight deliberate mistakes,
   of which one, a guess that never helps, costs only time); reference §14.19. The ends are checked when X is asked for, by `rtest (-1/1024) 0`, whose `left` proves that Y lies outside, so a Y at an end is never called an error.
2. *Done 2026-12-30:* Lean, `proofs/EdoxaProofs/LrtCut.lean`, from `Lrt.lean` and `LrtComplete.lean` without new rules. `cutP s` is x if the test s always ends and is right about x (`cut_right`); `rtest` with real bounds ends and is right (`between_right`);
   `inverseP F y` is the x with f x = y, for a program F of a rising or falling f (`inverse_right`); the cube root of 1/8 as an example. Eleven deliberate mistakes each broke a proof. Not shown: that such an x exists, the error for a Y outside, and the fast version of the library, which chooses other bounds for the same tests.
3. *Done 2026-12-30:* paper, section 9.4 and related work (Marshall, ERC, Clerical).

### Polynomials and Singular

*Asked for by the user on 2026-12-30. Prototype: `dokumentation/prototypes/singular`. Steps 2 and 3 are done (2026-12-30): `edoxac/lib/polynomials.edoxa`, `edoxac/lib/real_roots.edoxa`, reference §14.20. Steps 1 and 4 too: `run_cmd_input`, `edoxac/lib/singular.edoxa`, reference §14.21, with coefficients modulo a prime and with parameters.*

**Aim.** Polynomials are written in Edoxa as in Singular, computed with exactly, and sent to Singular for what it does best: Gröbner bases, elimination, factors. What comes back is again a value of Edoxa, and its real roots are
numbers of the type `creal`. That last step ties it to the main aim: *algebraic numbers in exact real arithmetic*.

```prolog
func x  polynomial.
x = variable "x".

I = [x^2 + y^2 - 1, y - x^3],          -- where the circle meets the cubic
eliminate ["y"] I [P],                 -- Singular: x^6 + x^2 - 1
root P "x" [0, 1] R,                   -- a creal
print (digits R 30)                    -- 0.826031357654186955968987001998
```

The notation is that of Singular, since `^` binds as there (2026-12-30). Always write the `*`: `2x^2` is an error in Edoxa, and in Singular it is (2x)^2.

**1. The type `polynomial`** (module `polynomials`; `poly` is taken, it is the type of the lists with elements of any type).

- Coefficients are `rational`. A polynomial is a list of terms in a fixed order, without zeros. So equal polynomials are equal terms: `=` decides, `(x + y)*(x - y) = x^2 - y^2` holds, and nothing like `incomparable` is needed.
- `+ - * ^ ~`, `/` by a `rational`, literals (`2`, and later `0.5`), `variable`, `coefficients`, `degree`, `derivative`, `substitute`, `value`, and printing without needless signs and ones (`2*x^2*y^3 - 5*x*y + 1`).
- Variables are names, not positions. The order of the variables is given to Singular with each question and is not a part of the polynomial.

**2. Singular as a program beside Edoxa**, as `clingo` is in `asp.edoxa`.

- A question is one text: a ring, the ideal, the command, and a loop that prints each term as *coefficient, exponents*. So no expression has to be read back, and no option of Singular for printing matters.
- Singular goes on after an error. So the text ends by printing `done`, and what comes back is read strictly: anything else is "no answer". Its message then belongs into the error.
- Functions with types, not commands as strings: `groebner Order Vars I G`, `eliminate Vs I J`, `factors P Fs`, `normal_form P G R`. Singular can start programs, so a text from outside must never become a command; names of variables are checked.
- *Missing in the runtime:* `run_cmd` cannot write to the standard input of a program. The prototype passes the question as an argument, which the system limits (1 MB on macOS). First step: `run_cmd` with an input, also useful for `asp`,
  which now writes to a fixed file in `/tmp`, so that two programs can disturb each other.
- Starting Singular takes about 10 ms. A process that stays open for many questions comes later, if it is needed.
- Not `libSingular`: it is C++ with its own memory and global state, and its licence (GPL) would then hold for programs that contain it. A program that runs beside ours has neither problem. Without Singular, everything but section 2 works.

**3. Roots as `creal`.** For a polynomial with rational coefficients the sign at a rational number is computed exactly. So for an interval [A, B] with one root and different signs at the ends, the test that `cut` wants (is x < q, or x > p?) always ends and is
always right. The root needs no approximation, no derivative and no assumption by the programmer.

- `real_roots P Rs`: all real roots, each once, in order. Take away multiple factors (gcd of P and P'), then separate the roots with Sturm's sequence. Both need only polynomials in one variable, so no Singular.
- *As built:* not by `cut` but by `limit`: the interval of a root is refined by quadratic interval refinement with whole numbers, and the exact sign decides each step. 10,000 places of a root of x^6 + x^2 - 1 take 5 ms, those of the cube root of 2 take 2 ms.
- *Checked:* 800 random polynomials with 2,981 real roots, multiple and close ones among them: the number of roots as Singular counts them (`rootsur.lib`), and a change of sign within 10^-30 of each, computed with fractions in Python. The error bound of
  the refinement for 7 roots and all widths from 2^-2 to 2^-300. Of 13 deliberate mistakes the tests notice 11; one changes no result, and one is seen only by the check of the bound, since a `creal` asks for more digits than it needs. No Lean proof.
- *Found on the way (repaired 2026-12-30, see "As built: systems"):* the compiler did not know that `error` never returns. After `( ... -> P = ... ; error "..." )` it takes P for perhaps unbound, and calls with P are compiled as searches, which are slower and need more stack. The library raises its errors first.
- Systems with finitely many solutions: a lexicographic basis often has the form P(x), y - f(x), z - g(x). Then the other coordinates are polynomials in the root, as in the example. Otherwise an error at first.

**4. Must Singular be believed?** Not for everything. If G comes with a matrix T such that G = I T (`liftstd`), Edoxa multiplies and sees that each element of G is in the ideal; that each element of I reduces to 0 by G it can compute as well. Together: both
generate the same ideal. Factors are multiplied. That is a proof for this one answer, and fits with `proofs.edoxa`. (Not covered by that: that G is a Gröbner *basis*, for which the S-polynomials would have to be reduced too, and that a factor has no factors.)

**Steps.** 1. `run_cmd` with an input. 2. `polynomials`, with tests against Singular on random polynomials. 3. `real_roots` as `creal`. 4. `singular`, tests only where it is installed, as with `clingo`. 5. The checks of section 4.
Steps 2 and 3 are of use without Singular, and 3 is the one that serves the main aim.

**Decided by the user on 2026-12-30.** `real_roots` first; of Singular's computations, Gröbner bases first; coefficients modulo a prime and with parameters are needed too.

**5. Other coefficients.** They belong to the question, not to the type: `over Ring` with `rationals`, `modulo 7` or `with_parameters ["a", "b"]`. So there is one type `polynomial`, and one set of operators.

- *Modulo a prime p:* `reduced 7 P` has the coefficients 0 to 6 and is again a `polynomial`; an error if 7 divides a denominator. Singular gets the ring `7,(x,y),lp`, and its answers are reduced.
- *Parameters:* a parameter is a variable in Edoxa; only the ring says that one may divide by it: `(0,a),(x,y),lp`. The coefficients of an answer are then fractions in a. Each element of a basis may be multiplied by its common denominator,
  which is not 0 in that field, and is a `polynomial` in a, x, y again. Such a basis holds for all but a few values of a; the caller has to know that, and the common factors that were divided away should come with the answer.

*As built (2026-12-30):* `groebner`, `eliminate`, `normal_form`, `same_ideal`, `contains`. In a question the variables are v1, v2, ..., so that no name has a meaning for Singular, and each command has its own line. Singular takes 32003 for a number that is
not a prime and only prints a note, so Edoxa checks it. The check of section 4 is `same_ideal`, with the factors from `lift`; it was right for the bases of 100 random ideals over the fractions and modulo 11 and 32003. Times with the start of Singular:
cyclic 6 over the fractions 51 ms, cyclic 7 modulo 32003 (209 elements) 1.2 s.
*Not done:* `factors`; that the basis is a Gröbner basis is believed; the factors by which Singular divided in the case of parameters are not told; no limit of time.

*As built: systems (2026-12-30).* `real_solutions Xs Ps` (module `real_solutions`), each solution a list of `creal`. Not only for bases of the form P(x), y - f(x): squarefree polynomials in one variable each are added (Seidenberg), and a new variable
t = x1 K^(n-1) + ... + xn separates the solutions for some K = 0, 1, 2, ...; so every system with finitely many solutions has such a form in t. Edoxa checks that each answer is a solution; `proved_real_solutions` also proves that none is missing.
*Checked:* 80 random systems against the numerical solver of Singular (`solve.lib`). No Lean proof.

- *The compiler, for this.* The first version needed more than 64 MB of stack for a small system, since most of the library was compiled as searches. Three causes: (1) `error` and `halt` are now `erroneous`, so the code after a branch that ends in them
  knows what the other branch bound. (2) A closure used the procedure in which nothing is known to be ground; now what it captures counts as ground if it was so where the closure was made (`closures` in `infer.cc`). Closures of the same predicate stay equal: a
  closure carries the number of its predicate. (3) The results of `map` and `foldl` with a lambda do not count as ground. *Open*; the libraries for polynomials use recursions of their own instead. The system now runs in 1 MB.

**What the prototype shows** (`curve.edoxa`): the three polynomials of the example in Singular's notation; (x + y)^2 - x^2 - 2xy - y^2 is 0; the basis and the elimination; the root with 30 places right (compared with Newton's method in Python); x^2 + y^2 = 1 to 30
places; a wrong command gives no answer. The whole program takes 0.17 s with two bases and one error, that is three starts of Singular. Large polynomials have not been tried.

### Buffers: numbers that are changed in place

*Status: designed and approved 2026-12-28; steps 1 to 4 done.*

**Why.** Arrays are persistent: each `set_array` copies a path of a tree. That suits programs that go back, and is too slow for
numerical loops. Measured on 2026-12-28 (M3 Max), the same loops in Edoxa and in C:

| Loop | Edoxa | C | Factor |
|---|---:|---:|---:|
| 20 million steps of `(X * W + N) mod p`, no array | 87 ms | 65 ms | 1.3 |
| 409,600 updates of an `array int` | 61 ms | 0.3 ms | about 200 |
| the same with a buffer (step 3) | 0.35 ms | 0.3 ms | 1.2; 1.5 in a run 200 times as long |

The code for numbers is good; the store is missing. With one, the sieve, matrices, dynamic programming, and the fast multiplication of long integers
could be written in Edoxa.

**The programs.** A buffer lives inside of one goal, as a channel does under `nu`:

```prolog
accumulate buffers.

type cross_out  int -> int -> int -> buffer -> o.
cross_out K Step N B :- ( K > N -> true ; put K 1 B, cross_out (K + Step) Step N B ).

type sieve  int -> int -> buffer -> o.
sieve P N B :-
    ( P * P > N -> true
    ; ( at P B = 0 -> cross_out (P * P) P N B ; true ), sieve (P + 1) N B ).

main :- with_buffer 1001 (b\ (sieve 2 1000 b, buffer_to_array b A)), get_array 997 A X, print X, nl.
```

| Name | Meaning |
|---|---|
| `with_buffer N (b\ G)` | G with a new buffer of N zeros; it is gone when G ends |
| `at I B` | the element I, counted from 0 |
| `put I X B` | the element I becomes X |
| `buffer_size B` | N |
| `buffer_to_array B A`, `array_to_buffer A I B` | copy all of it out; copy an array in, from the place I on |
| `big_to_buffer Z K B`, `buffer_to_big K B` | the digits of a `bigint` >= 0 to the base 2^K, and back with carries |

The elements are `int`, 64 bits each, side by side. A place that does not exist is an error, not a failure, so `at` and `put` are `det`.

**The meaning: no goal may see a change that should not have happened.** If a goal fails, Edoxa goes back, but a change in place would remain. Instead of undoing
changes, which costs time and memory for each, the compiler refuses the programs in which it could be noticed:

> *A goal that fails has changed nothing.*

(The first design asked for more: that a writer can never fail. The rule built in step 3 allows all that is harmless.) In each clause:

1. After a change no goal may fail, unless the buffer is gone where the program goes on: a failure of the goal of `with_buffer` itself is allowed, and so is a test before the first change of a predicate;
2. no change may follow a goal with several solutions in the scope of the buffer, nor stand in a branch of `;` or in a clause that another one overlaps;
3. a change may stand in the condition of `->`, if nothing after it can fail there; not in `not`.

*Cannot fail* is not what the compiler knows as `det` today. It proves `det` only without recursion: `count K N :- ( K > N -> true ; count (K + 1) N )`, declared
`det`, is refused as "not proven to always succeed" (tried 2026-12-28), and every loop over a buffer has this form. A loop that never ends does not succeed, but it does not fail either, and only failure matters here. So a new
analysis is needed: assume that no procedure can fail, take the claim back where a body may fail, and repeat until nothing changes (a greatest fixpoint, as the inference of "at most one solution" is already).

Under these rules a program means the same as one that hands an array from goal to goal, with `set_array` in place of `put`. So `with_buffer` *only computes*, as seen from outside: it may stand
in `check`, in tabled predicates and in the goals of `approximate`, as long as the buffer is made inside.

**The buffer does not leave its goal.** A second process, a clause or a proof that kept one could see the changes. The compiler refuses:

- `buffer` as an argument of another type (`list buffer`, `channel buffer`) or of a constructor, and as the type for a type variable; so `=` on
  two buffers, `print`, and storing one in a map are refused as well;
- a variable of the type `buffer` that is not an argument of the clause or bound by `with_buffer`: `with_buffer 5 (b\ X = b)`;
- a goal for a new process, a clause added by `=>`, an argument of `explain` or of a tabled predicate that holds one;
- in the first version, a closure that writes, other than the one given to `with_buffer`: `foreach (i\ put i 0 B) L`. Loops are written as
  recursive predicates, as above, which are compiled to loops.

One buffer under two names needs no rule: both mean the same store, and the order of the goals says which value is read.

**Operations on words.** Edoxa has no operations on bits yet. New in `builtin`, each one machine instruction or two: `bit_and`, `bit_or`, `bit_xor`, `bit_not`,
`shift_left`, `shift_right` (zeros come in), and for the 64 bits read as a number >= 0: `word_less X Y`, `word_mul_high X Y` (the upper half of the product; the lower one is `wrap_mul`).
Useful by themselves, for hashes and sets of small numbers.

**In the compiler and the runtime**

- *Runtime:* a handle (`HD_BUFFER`, `runtime/buffers.cc`) with N and the address of N words in a block of the heap that is marked but not looked into.
- *Code:* `at` and `put` are a comparison with the size and one load or store. The variable of a buffer is always the handle itself, never a variable bound to it, so no tag is looked at, and LLVM takes
  the size and the address out of the loop. This made the loop almost four times faster (0.84 ns a step instead of 3.2). An empty instruction that uses the handle keeps it for the collector, as LLVM may keep only an address outside of the words.
- *Check:* `src/check/buffers.cc` puts the goal of `with_buffer` in the place of the call and sees that no buffer leaves it; `infer.cc` ("buffers") checks the rules above.

**The first use: products of long integers.** A number theoretic transform modulo p = 2^64 − 2^32 + 1, in Edoxa. The trial in C++ (2026-12-28) takes 0.22 ms for 98,304 bits, against 0.38 ms with Karatsuba's
method, and 4.6 ms against 17.4 at 2^20 bits. Two things to know beforehand:

- A `*` that chooses between the runtime and the Edoxa function must ask for the lengths first. That may not cost short numbers more than 5%.
- Division and square root in `mag.h` multiply inside of the runtime, and would not become faster by themselves. For long numbers they
  would have to be written in Edoxa too, by Newton's method. A transform in C++ would serve them all at once.

**Steps**, each useful without the next:

1. *Done 2026-12-28:* the operations on words (reference §13.2; `edoxac/tests/bits.edoxa`). The distance of a shift must be from 0 to 63.
2. *Done 2026-12-28:* the analysis "cannot fail" (`infer.cc`, 4; `edoxac/tests/dump/cannot_fail.edoxa`; `--dump` shows it). The surprise: that an argument is not
   known to be bound does not mean that it is unbound, so a result must go into a *new* variable. Checked by a copy of the compiler that stopped the program wherever a call failed against
   the claim: none did, in the whole suite. Not followed: calls of predicate values, so a `map` after a write will be refused.
3. *Done 2026-12-28:* `buffers`: `at`, `put`, the copies, and the check with its messages (`edoxac/tests/buffers_test.edoxa`, `tests/errors/buffers_*.edoxa`, `examples/sieve_buffer.edoxa`). `tests/buffers_fuzz.py`, run by hand, looks for holes in the check:
   it makes random programs, keeps those whose output would show a change that was not undone, and asks the compiler. All of 37,651 such programs were refused. With a rule switched off it finds programs that are wrongly accepted, except for two rules: overlapping clauses, which rule 2 refuses at the call
   anyway, and a result given to a variable that may be bound, which has a test of its own. `big_to_buffer` and `buffer_to_big` are left for step 4. Not possible: `explain_not` of a loop that writes.
4. *Done 2026-12-28:* the transform in Edoxa (`edoxac/tests/transform_test.edoxa`; `lib/big_buffers.edoxa` for the digits; timing program in `build_logs/buffers-2026-12-28/`). µs, M3 Max; the roots are made anew each time in Edoxa, and
   were kept in the C++ trial:

   | Bits | Karatsuba (runtime) | transform, Edoxa | transform, C++ | GMP |
   |---:|---:|---:|---:|---:|
   | 33,280 | 72 | 185 | 106 | 24 |
   | 66,560 | 219 | 380 | 226 | 66 |
   | 133,120 | 661 | 809 | 484 | 174 |
   | 262,144 | 1,891 | 1,698 | 1,035 | 350 |
   | 524,288 | 5,795 | 3,562 | 2,115 | 779 |
   | 1,048,576 | 17,722 | 7,523 | 4,486 | 1,668 |

   So 1.6 to 1.8 times the time of C++: within the limit. At first it was 7 times: every small function asked at its start whether the process has run long enough. Now a procedure that reaches no
   recursive one, and no more than 200 goals, does not ask (`cost` in `codegen.cc`); loops do, as before.
   **What speaks against `bigints` in Edoxa all the same:** it gains only from about 200,000 bits (60,000 places) on, C++ from 66,000 to 130,000; and the products inside of the runtime (balls of `precise`, division, square root) cannot
   call it.
5. *Done 2026-12-28:* decided by the user: in C++, in the runtime (`edoxac/runtime/transform.h`, used by `mag.h`), so that balls, division and square root gain as well. Lengths 2^m and 3 * 2^m. Whether the transform or
   Karatsuba (now Toom-Cook 3) is used is decided by an estimate of both times, since the time of the transform grows in steps. Division had a weakness of its own: a first piece of the quotient of a few bits cost as much as a
   full one. µs, M3 Max, before / now / GMP; the quotient is of 2n by n limbs:

   | Limbs | Bits | product | square | quotient | root of 2n limbs |
   |---:|---:|---:|---:|---:|---:|
   | 520 | 33,280 | 71 / 71 / 21 | 49 / 48 / 17 | 136 / 136 / 56 | 98 / 98 / 39 |
   | 1,040 | 66,560 | 215 / 184 / 63 | 149 / 132 / 48 | 419 / 418 / 153 | 290 / 290 / 112 |
   | 1,536 | 98,304 | 373 / 229 / 112 | 269 / 162 / 85 | 1,418 / 692 / 261 | 506 / 497 / 196 |
   | 4,096 | 262,144 | 1,872 / 802 / 337 | 1,312 / 572 / 236 | 3,632 / 3,081 / 904 | 2,516 / 2,306 / 826 |
   | 16,384 | 1,048,576 | 17,031 / 3,507 / 1,637 | 11,946 / 2,478 / 1,196 | 63,179 / 19,288 / 4,482 | 23,129 / 15,322 / 4,517 |
   | 65,536 | 4,194,304 | 154,368 / 15,402 / 9,571 | 108,147 / 10,798 / 6,047 | 305,464 / 105,590 / 23,502 | 210,075 / 90,368 / 23,369 |

   Up to 520 limbs products and roots stay as they were; quotients gain at some lengths (64 limbs: 8.5 µs before, 4.4 now). `precise`: up to 7% at 10,000 places, 1.3 to 1.9 times at 100,000 (paper, section 8.5). Newton's method for division was not built: reckoned as 4.5 products of the length of the
   divisor, it would gain only from about a million bits on. (Built after all on 2026-12-29: with products modulo B^L - 1 and kept transforms it takes 2 to 3 products and gains from 65,000 to 80,000 bits on.)
   `tests/mag_test.cc` now reaches the transform. It found a subtraction in the first version that was wrong for words from p on: hardly ever with random digits, but with long runs of 0 and 1. No simple number was found that shows it, so the ordinary tests cannot. So: run it after each change of `mag.h` or `transform.h`.

**How to check it**

- each rule has a program that breaks it in `tests/errors/`; the most important ones: a write and then a test that fails, a write in a condition, `b` that leaves by a variable, by a list, by a polymorphic predicate;
- random programs of `put` and `at` give the same as the same programs with `set_array` and `get_array`;
- the runs under collector stress, preemption and parallel workers; many large buffers one after the other do not fill the memory;
- step 3 has reached its aim if the 409,600 updates take at most 1 ms (now 61).

**What was considered and not chosen**

- *Undo the changes on failure* (a trail). It would allow every program. But each write would have to note the old value, and a loop of a million writes would keep a million notes.
- *Let the changes stay, and say so in the manual.* Simple, but then the order in which clauses are tried changes the answers, silently.
- *A new name for each state*, as with the unique modes of Mercury: `put I X B0 B1`, and the compiler proves that B0 is not used again. It is the cleanest to read as logic, but needs a new analysis through all calls. The rule above needs only the smaller analysis "cannot fail".
- *Change an `array` in place when nobody else holds it.* No change to the language, but the collector does not count references, and a program would become 200 times slower for a reason that nobody sees.

**Open, to decide**

- *The names*: `buffer`, `at`, `put`, `with_buffer`. `at` and `put` are short, but the nearest declaration wins, so a program with its own `put` still works.
- *Buffers of `real`*, for matrices: left for later here, as a second type `real_buffer`.
- *Closures that write*, for `foreach`: only if the recursive loops prove to be a burden.
- *Should `det` mean "does not fail"*, so that loops can be declared `det`? As in Mercury, where a `det` predicate may run for ever. Today the manual says that a call of it succeeds. Not needed for buffers.

### Private names in modules

*Status: designed 2026-12-27; done, all 8 steps.*

**What happened before** (each tried with a small program):

- Two accumulated modules with a helper `secret` of the same type: a call to `secret` is
  an "ambiguous call". Each module by itself still uses its own.
- A module's own declaration does not win either: a program with its own `length` on lists
  that accumulates `lists` cannot call it. So a new helper in a library can break a
  program that was right.
- The error says "qualify it with its module", but there is no syntax for that:
  `a.secret(X)` is read as something else ("undefined predicate a/3").
- A helper can be extended from outside: `secret(5) => pa(X)` changes what `pa` of another
  module answers.
- Two kinds of one name are an error in the whole program, also if nobody else needs them.
- The body of a macro is looked up where the macro is used: a `hidden` of the user makes
  the macro's own `hidden` ambiguous.

In the library, about half of the declared names (371 of 738, counted by text) occur in no
other module or program; 334 of these are not in the reference either. They are helpers.

**The syntax.** `private` before a declaration, for this one only:

```prolog
module stacks.
private accumulate lists.             -- who accumulates stacks does not get lists

kind stack type -> type.
private type mk  list A -> stack A.   -- a private constructor of a public kind

type push  A -> stack A -> stack A -> o.
push(X, mk Xs, mk [X | Xs]).

private type helper  int -> o.
private func twice  int -> int.
private kind color ::= red | green.   -- the kind and its constructors
private macro both A B = (A, B).
```

Everything else stays public, so all programs mean what they meant. `private` is a word
only before `type`, `func`, `kind`, `typeabbrev`, `macro` and `accumulate`, also inside an
`extern` block (the C function private, the safe predicate around it public). None of the
programs at hand uses the name. Before the declaration, and not a list of names as for `table`,
because a name may have several types, of which one is private; and not a list of what is
public, because each program would need one.

**The rules.**

1. *A private name is known in its module only.* Outside it is as if it were not there: no
   ambiguity and no `=>` on it. If nothing else fits, the error is "secret is
   private in a (a.edoxa:2)" and not "undefined".
2. *The nearest name wins.* If several readings pass the type checker, those with the
   module's own declarations are taken before accumulated ones. Overloading by type stays:
   an own `length` on maps does not hide the one on lists. Two accumulated modules stay
   ambiguous. Only programs that were errors change.
3. *A name with its module:* `a.secret(X)`, without spaces around the point. It works for
   predicates, functions, constructors and kinds that are visible, not for private ones. No
   program at hand has a point between two names, and the end of a clause needs a space
   or a new line after it.
4. *A public declaration may not mention a private kind*: an error, with both lines. A
   kind whose inside is hidden is a public kind with private constructors, as `stack` above.
   Outside, a value of it can be passed on and compared, but not built or taken apart.
5. *A private kind may have the name of another kind.* Inside the compiler it is called
   `module.kind`.
6. *A macro body belongs to the module of the macro.* Its names are looked up there first,
   private ones too, and then where the macro is used. So a public macro can use private
   helpers. The arguments belong to the user.
7. *`private accumulate m`* hides `m` from those who accumulate the module. Plain
   `accumulate` stays transitive: `accumulate atkinson` gives `lists` and `agents`, and
   programs rely on it.

**It hides names, not data.** `print`, `to_json`, `explain` and `theory_of` still show
private constructors and rules, and `from_json`, a received term or `samples` can build a
value that the module would not have built. To forbid that would forbid to store or send such
values. The reference must say so.

**What else it gives.** A private predicate that nothing uses can be warned of. Only its
own module can assume clauses for it. Warnings for forgotten cases name no private constructor outside its module; they
say "a value that stacks keeps private".

**Steps**, each useful by itself:

1. The nearest name wins (rule 2): *done 2026-12-27* (`typecheck.cc`, `nearest` and `prefer`;
   `edoxac/tests/nearest/`). Among all readings of a clause, those stay that take the
   module's own declarations in the most places. It counts only for names that are written in the module
   (`Term::Written`): a name from a macro of another module or from a block would otherwise mean, in
   silence, what the user happens to have declared. (For macros solved in step 5.) Seen
   on the way, and not changed: `secret(X) => G` always takes the first `secret` in
   sight, whatever its type, and says nothing if two accumulated modules have one; and a
   predicate that is declared twice in one module, with two types, gives all its clauses to
   the first, without an error.
2. `a.secret` (rule 3): *done 2026-12-27*. One token of the lexer; `Scope` in `resolve.cc` finds
   the declaration, and the type checker puts the plain name back. It makes the advice in the
   errors true, and a macro can already say `a.hidden` to mean its own module's.
3. `private type` and `private func` (rule 1): *done 2026-12-27*, for predicates and functions, also in
   `extern` blocks; `Scope::Hidden` keeps them for the errors.
4. `private kind`, private constructors, `private typeabbrev` (rules 4 and 5): *done 2026-12-27*. In the
   one table of kinds a private one has the name `module.kind`; `Resolver::kinds` finds the kind that
   a type means, `open` checks rule 4. Types that a block writes (`agent`, `list`) never
   mean a private kind of the user. Not in the design: an agent block over a private kind is an
   error of rule 4, since the predicate that the block makes is public.
5. Macros (rule 6), and `private macro`: *done 2026-12-27*. A token of a body remembers the macro's
   module (`Token::Of`, `Term::Of`), and `rank` in `typecheck.cc` says how near a declaration is to a
   name. A private macro `p` of `m` is there for other modules as `m:p`, a name that nobody can write.
6. `private accumulate` (rule 7), also for macros: *done 2026-12-27*. `Module::Hides`; the macros of such a
   module are there for others as `m:p`, as private ones are. Kinds are not hidden.
7. The helpers of the library become private, one module after the other. The blocks
   (`agent`, `system`, `model`) write names of the library into the user's module: what they use
   stays public, or is written with its module. *Done 2026-12-27*, all modules at once: 315 declarations.
   Public stayed what is in the reference, what another module or a program at hand uses, what the compiler
   writes, kinds that a public type mentions, and what a program may well ask though the
   reference does not list it (`choose_aats`, `forbidden_state`, `ep_cell`). All programs compile to the same as before.
   Twelve modules are not described in the reference: `artifacts`, `bdi_cycle`, `check__runner` (for the
   compiler only), `crypto`, `fipa`, `http_server`, `mas_helpers`, `moise`, `regex`, `sqlite`, `toml`, `zlib`.
8. The editor: completion and "go to definition" leave out what is private; the grammar; the
   warning for unused private predicates; reference §3, manual chapter 4. *Done 2026-12-27*: `warnUnused`
   in `checks.cc`, always on, also for functions; what only an unused one calls is reported too. The language
   server now follows `accumulate` transitively, and stops at `private accumulate`. Not a part: a
   warning for unused private kinds, constructors and macros.

Tests: each program above, before and after; for each rule one that is an error; and all
programs at hand must give the same output after steps 1 to 6.

**Decided:** the helpers of the library became private at once (step 7). A program that uses one of them
stops compiling. For the notes of the next release: "The helpers of the library are private; a
program that used one needs a copy of it."

### Ideas from the D language

*Status: noted 2026-12-25; the C and C++ bindings (4) and code run by the compiler (5) are done.*

D is strong in what makes a compiled language comfortable every day. In the
order in which they seem worth it:

1. **Tests beside the code** (`unittest` in D): a block in the module, run by
   `edoxa test` and shown by `edoxa doc` as an example that is known to work. A
   logic language can state more: that a goal fails, or how many solutions it has.

   ```prolog
   test "append joins two lists" :- append [1] [2] [1, 2].
   test "no such member" fails  :- memb 3 [1, 2].
   ```
2. **Cleanup that is certain** (`scope(exit)` in D): `sqlite_exec_params` in
   `sqlite` calls `sqlite_finalize` by hand on success and on failure. To decide:
   when it runs if the goal can still backtrack, or its process is cancelled;
   `setup_call_cleanup` of Prolog is a model for the first. (The pointers of
   `extern` blocks are freed by the collector, but nobody says when.)
3. **Contracts** (`in`, `out` and `invariant` in D): conditions before and after a
   predicate, checked at run time and left out of a release. `mode` and the `pre`
   and `post` of actions are already a part of this. Other keywords are needed:
   `in` and `out` are modes.
4. **C and C++ without wrappers** (ImportC in D): *done (2026-12-25)*, `extern`
   blocks, with pointers that are freed, structures by value, callbacks and `...`.
   Next:
   - `edoxa bind header.h`: write the block from the header;
   - callbacks that C keeps after the call, or makes from a thread of its own.
5. **Code run by the compiler** (CTFE in D): *done (2026-12-26)*, `check` and `never`: fixed norms
   and facts are checked while compiling, so that an antinomy is an error of compilation. Not a
   part: values computed by the compiler for the program.
6. **A report of allocations** (`-profile=gc` in D): where a program allocates.
   Simpler than a checked `@nogc`.

To avoid: many annotations (`@safe`, `pure`, `nothrow`, `@nogc`), since Edoxa
infers and lets one state only what is to be checked; a second standard library
and a hard break between versions, as D1 and D2 had, so a policy of compatibility
is due while the version is 0.1; code made from strings, where Edoxa has λ-terms.

### Explanations: the proof of a goal as a term

*Status: all five steps are done (2026-12-26): `edoxac/src/check/explain.cc`,
`edoxac/lib/proofs.edoxa`, `edoxac/lib/why.edoxa`, reference §14.7.*

A program can say *that* a goal holds, but not *why*. Where a reason is given today,
it is written by hand for one theory (`explain` in `atkinson`, `stands_against` and
`validity_chain` in `kelsen`), and `--trace` shows every attempt, needs `-g` and
goes to standard error. The aim: any program can ask for the proof of a goal, as
a term that it can print, search, send or compare.

```prolog
type liable  string -> o.
liable X :- damaged X Thing, not (excused X Thing).

main :- explain (liable "ann") P, print_proof P.
```

```
liable "ann"                         tort.edoxa:12
  damaged "ann" "fence"              tort.edoxa:3   (fact)
  not (excused "ann" "fence")        no proof was found
```

**What the user sees** (a library module `proofs`, and one form of goal):

```prolog
kind proof ::=
      step call place (list proof)   -- a clause, and the proofs of its body
    | fact call place                -- a clause without a body
    | given call                     -- C, library or opaque: not looked into
    | assumed call place (list proof) -- by a clause added by =>
    | absent call.                   -- not G: G has no proof
```

- `explain G P` succeeds once for each solution of `G`, in the same order, and
  makes the same bindings. `G` must name a predicate: a goal that is only known
  at run time is an error of compilation at first.
- `call` holds the name of the predicate and its arguments. `place` is the file and
  line of the clause.
- `print_proof P` prints a tree; `proof_leaves P Ls` gives the facts that it rests
  on; `proof_uses P "liable"` tells if a predicate was used.

**How: a second version of each predicate, made by the compiler.** For a predicate
`p` that an `explain` reaches there is also `p$why`, with one more argument:

```prolog
liable$why X P :- damaged$why X Thing P1, not (excused X Thing),
                  P = step (liable X) "tort.edoxa:12" [P1, absent (excused X Thing)].
```

This happens after flattening and before the analysis of modes, so `p$why` is analysed and compiled
like any predicate, and `p` stays as it is: a program that does not explain
pays nothing. The alternatives:

- *An interpreter over clauses as terms*: smaller, and needed for programs that
  reason about their own rules, but slower, and a clause of any type needs a
  type for "a term of any type", which Edoxa does not have. Later, for that use.
- *From the tracer*: needs `-g`, and gives the search, not the proof.

**What a body becomes:**

| Goal | In the proof |
|---|---|
| a call of a predicate of the program | its own proof |
| `,` and `&` | the proofs of the parts, in the order of the text |
| `;`, if-then-else | the proof of the branch taken; for `then`, the condition too |
| `not G` | `absent G`: a statement about the search, not a proof |
| `once G` | the proof of `G` |
| `D => G` | the proof of `G`, in which uses of `D` are `assumed` |
| `=`, `is`, comparisons | left out; an option shows them |
| predicates of the library and of C | `given`, unless the module asks for more |
| a call of a closure (`map P L`) | the proofs of what `P` proves; `given` for a closure out of a term |
| `!`, `?`, `\|`, `+`, `spawn` | `given`: a proof ends at the border of a process |

**Tried by hand (2026-12-26):**

- The step must be made after the body. In the head, the variables that the body
  binds are not known yet: this is an error if the step contains text.
- Text is expensive. A chain of 100,000 steps, 100 times, took 0.17 s as it is and 5.5 s
  with a proof whose steps were formatted as they were made. This is the worst case:
  the predicate does nothing but add and compare integers. So `call` must keep
  the arguments as they are, and make text only when it is shown.
- A predicate that calls itself last no longer does in `p$why`. If the list of
  proofs is made first, with a hole that the last call fills, it would again.

**Measured with step 1:** a goal that only counts, explained, takes 2 to 4 times as
long as the goal alone (100 times 100,000 steps: 0.09 to 0.35 s, 0.40 to 0.82 s with
choice points), and about 250 bytes a step. A proof 5 million steps deep needs no
larger stack, so the hole for the last call was not needed.

**Steps**, each useful by itself:

1. *Done.* `tests/explain.sh` runs the programs of `tests/` and `examples/` with the
   proof of `main` being made (`edoxac --explain-main`), and again looking into the
   library (`--explain-main=all`): their output does not change. It covers calls,
   `,`, `;`, if-then-else, `not` and `once`; everything else is `given`.
2. **Reasons in words.** *Done.* A clause may end in a text, which `print_proof` shows
   in place of the call. For the law this is the point: the article, not the
   predicate. In the proof it is `reason Pieces Proof`: the compiler cuts the text at
   each `%s`, so that no text is made before the proof is printed.

   ```prolog
   liable X :- damaged X T, not (excused X T)
       because "Art. 1910: %s damaged %s without an excuse" [X, T].
   ```

   Not yet: a reason on the rules that blocks generate (norms, actions, beliefs).
3. *Done.* `=>`, closures, and library modules that opt in (`explain p, q.` in the
   module; `kelsen`, `agents`, and the loops of `lists`). A closure is passed twice, as
   it is and as one that also gives proofs; for `D => G` each clause of `D` is assumed
   twice in the same way. In the library only what opts in is shown, with a reason, since
   a call holds the whole legal order. The chain of validity and the norms that stand
   against an action are those that `validity_chain` and `stands_against` give
   (`edoxac/tests/explain_norms_test.edoxa`). Not yet: `findall` and `solutions` (so a
   prohibition names its norms, but not their proofs), `forall`, `pi`, and `atkinson`.
4. **Why not.** *Done.* `explain_not G R`: for each clause of `G`, the first goal of its
   body that cannot be proved, and why, down to a given depth (`explain_not_to N G R`).
   A goal that fails has no single reason: each way to prove the goals before it
   (up to 5) is one. That `not G` fails is explained by a proof of `G`. The compiler
   makes `p$try`, with a clause for each of `p`, and finds how far a body gets by
   running it again. Not yet: what fails inside a closure, and `forall`.
5. **An agent that answers *why?*** *Done* (module `why`): a proof in a message, cut at
   what the receiver knows already, which is what it was told before and what it says
   that it knows. A proof is sent with a constant for each variable without a
   value, since a message must be ground; to another program goes an `account`, in words.
   Not yet: explanations of failure are not cut; an item `why` in the agent block; and
   what was told is not forgotten when the state of the agent changes.

**To decide** (step 1 follows the proposals, but has no `opaque` yet; the name
stayed `explain`, since predicates are told apart by their number of arguments):

- How `call` keeps arguments of any type. (a) A cell of the runtime that prints and
  compares, but cannot be taken apart: simple, and enough for 1 and 2.
  (b) Constructors made for each predicate, so that a program can look inside: more
  useful, but the type of `proof` then depends on the program. Proposal: (a).
- An argument that is still unbound: shown as it is when the proof is printed, or
  as it was at that step? Proposal: when it is printed.
- Size: a proof is as large as the computation. A limit of depth, or `opaque p.`
  for predicates of no interest? Proposal: `opaque`, and depth only in printing.
- The name: `atkinson` already has an `explain` (with four arguments), so `explain`
  must be a form of goal only with two arguments, or be called otherwise, such as
  `proof_of G P`. Proposal: `proof_of`, if the first proves confusing in step 1.
- `absent` in an open world: an agent that does not know that X is excused has not
  shown that X is not. The words of `print_proof` must not claim more.

### Metaprogramming: programs that read, check and write programs

*Status: all five uses are done (2026-12-26): reference §14.3, §14.7 to §14.11.*

A clause can be an ordinary term in λProlog: its variables are bound by `x\` and
`pi`, so that a program can take it apart and build it without mixing up names. D
makes code from strings; Edoxa would use typed terms. What it would be for, the most
useful first:

1. **Agents that reason about rules.** With a rule as data, an agent can say why it
   applies, compare two versions of it, or propose a change. `kelsen` does this for
   norms, which are terms already; the clauses of a program are not.
2. **Explanations**: done without it, by a second version of each predicate. An
   interpreter in Edoxa over clauses as terms would be needed to explain rules that
   are only known at run time.
3. **Notations of one's own.** The blocks `agent`, `system` and `model` are written in
   the C++ of the compiler (`edoxac/src/front`). With macros a library could define
   a block `contract` or `protocol` itself.
4. **Code from a declaration**: printing, JSON or test data for a `kind`.
5. **Checks while compiling**: two norms that contradict each other as an error of
   compilation (see "Ideas from the D language", item 5).

What each needs:

- 1: *done.* `rules_of (liable _) Rs` gives the clauses as terms, and `prove` interprets them,
  changed or not. The question of their type is answered by one kind, `tm`, for the terms of
  all types: the types of rules are then not checked, but values go there and back
  (`to_tm`, `from_tm`). The clauses are those after flattening, where functions and
  abstractions are predicates, so that the interpreter is small. Not yet: rules read from
  text, `pi` and processes in `prove`, and a call of the compiled program for what has
  no rule.
- 3: *done*, by rewriting: a macro has patterns and a body, and recursion over lists is enough for
  blocks like `contract` in `edoxac/examples/contracts.edoxa`. The compiler runs no Edoxa code for it.
  A macro can declare an infix operator (`macro A unless B = ...`). Not yet: macros that compute, which could run as the checks do.
- 4: *printing and JSON are done* without macros: the compiler describes the type of a value to
  the runtime (`typerep`), as it does for `send_term`. Test data too (module `samples`), from the
  same description. Not yet: names for the arguments of a constructor, which JSON objects would use; `map`.

- 5: *done* without the JIT: `edoxac` compiles the checks as a program of their own, runs it with a
  limit of time and memory, and turns its output into errors. They may only compute, since the
  editor compiles a file when it is opened. Not yet: the line of the norm or fact at fault, not
  only that of the check; checks that a library makes on the modules that use it.

### Optional determinism declarations, checked by the compiler

*Status: only an idea; nothing is decided or implemented.*

The compiler infers modes and determinism (`edoxac/src/check/infer.cc`), and
declarations were dropped for Edoxa code. Inference reports what the clauses
happen to do; it cannot report what the programmer meant. If two clauses of
`lookup` overlap by mistake, `lookup` is inferred `nondet` without a warning,
and the cost shows up elsewhere: choice points left behind in an agent's loop,
or a caller that now needs `once`.

The idea: keep inference as the default, and allow an optional `mode`
declaration, which the compiler checks against what it infers. The `type`
declaration stays as it is:

```prolog
type lookup  key -> val -> o.
mode lookup (in, out) semidet.
mode lookup (out, out) nondet.     -- optional: a second mode, on purpose
```

- Without a `mode` line, nothing changes.
- With one, a mismatch is an error at the predicate itself (as in Mercury),
  and the declaration becomes part of the module's interface: a change in the
  body cannot silently change the contract for the modules that accumulate it.

Why a separate `mode` line, and not a suffix on `type`
(`type lookup key -> val -> o semidet.`):

- `o semidet` reads as a type application (like `list int`);
- determinism depends on the mode (`code` can be `semidet` in `(in, out)` and
  `nondet` in `(out, in)`), and a suffix cannot say which mode it means;
- `extern` already writes modes and determinism this way
  (`type string_to_int (in, out) semidet string -> int -> o = ...`), so the
  parser can reuse it; `mode` is the only new keyword (no Edoxa code uses it as
  a name);
- Mercury also separates `:- pred` (the type) from `:- mode`.

Steps, each useful by itself:

1. **Say why.** `--dump` gives the reason for each `nondet`: the two clauses
   that overlap (with their lines), the body goal that is `nondet`, or "`=>`
   may extend it". `procAMO` in `infer.cc` decides this already and drops the
   reason.
2. **Suggest a mode.** Under each `nondet` procedure, `--dump` says on which
   input arguments the clauses are exclusive ("semidet when argument 1 is
   input") and which call brought the `nondet` mode in (`Proc::Callers`).
3. **Look at the library** (`agents`, `kelsen`, `ihl`, `doxalogos`) with 1
   and 2: are its `nondet` procedures mostly accidents or intended searches?
   Step 4 only if mostly accidents.
   *Done (2026-12-22).* Dumps of all tests and examples, with the library
   read as ordinary modules (`-I edoxac/lib/.`): in `agents`, `kelsen`, `ihl`
   and `doxalogos`, 485 procedures are `nondet`. 299 of them only pass on the
   cause of a callee; the root causes are 45 predicates, and none of those
   read was an accident:
   - **Limits of the analysis** (deterministic in fact):
     - the result of a call matched against a constructor: `val`,
       `worlds_at`, `ontic_sim`, `ep_links` test `kst(M, S, kstate(...))`
       against `mkstate(...)`. Through `val`, `isat(in, in, in, in)`, the
       satisfaction relation of IHL, is `nondet`;
     - constructors below the top of a head argument: `act_form`
       (`to_do`/`to_act` inside `norm`), `sat` (`[lit(..) | _]`/`[all_of(..) | _]`);
     - a negated guard: `certainty`, and `objection_text` in `atkinson`;
     - closures: 39 procedures are the generic mode (no argument input) of a
       predicate passed to `map`, `filter`, `findall`, ..., and their recursive
       calls make further weak modes (`isat` has 8). In `kelsen.entails`, `map`
       with a lambda and `literals_in(out, out)` are the causes.
   - **Intended searches:** transitive closures (`above`, `chain_from`,
     `le_path`, `same_path`, `plaus_path`), the reasons or problems of a
     model (`against`, `stands_against`, `stands_against_after`,
     `conflicting`, `problem`, `dox_problem`), and "or" written as two clauses
     (`covers`, `excepts`). Some are also called as tests, with every argument
     input, where a second success is wasted work.
   - The 22 predicates whose hint names an input argument were not each read;
     most of their weak modes come from closures (above).

   So declarations would mostly confirm `nondet`; improving the analysis
   comes first: (a) a call whose result is matched against different
   constructors in each clause, (b) constructors below the top of a head
   argument, (c) the determinism of higher-order calls (see "Later").

4. **`mode` declarations**, with the errors of 1 and 2 as their explanation.
   *Done (2026-12-22), with `semidet` and `nondet` only* (reference §13.2;
   `examples/determinism.edoxa`; tests `modes`, `errors/mode_check`,
   `errors/mode_syntax`):
   ```
   lk.edoxa:2: error: lookup/2 is declared semidet, but in mode (in, out) it is nondet:
     the clauses at lines 3 and 5 both match lookup("a", _)
   ```

To look at in step 4:

- what counts as a mismatch: an inferred determinism *stricter* than the
  declared one should pass, as in Mercury;
- `det` and `multi` claim at least one solution, which is not inferred today
  (only "at most one"); either add that analysis, or accept only `semidet` and
  `nondet` at first;
- a mode the program declares but never calls: check it anyway, as an
  interface promise;
- how it fits with the determinism of higher-order calls (see "Later"): a
  declared `semidet` on a predicate argument could let `map` loops do without
  `once`.

### Independence: Edoxa without other people's libraries

*Status: a proposal, noted 2026-12-29 at the user's wish from a text of theirs, which calls the language Doxa and speaks of one begun
from scratch; Edoxa is meant. How far Edoxa is already stands at the end. Nothing of the rest is built. The figures and the times are those of
that text and are not checked here.*

The question: how difficult is it to do for Edoxa what CompCert does for C, or is there another way? The point is a language
that is as independent as possible, without having to rely on other people's libraries.

The answer: a proved compiler is years of work; a small, independent compiler without proofs is realistic for one person. These are two
goals: **proofs give correctness, not independence.** So build the independent compiler first, designed so that parts of it can be proved
later.

**What the way of CompCert costs.** Its first version had about 35,000 lines of Coq, of which 13% were the compiler itself and the rest
specifications and proofs; one source puts it at six person-years, for some 100,000 lines of proof, by a team of experts. What it gives:
random tests with Csmith found 79 bugs in GCC and 202 in LLVM, but none in the proved parts of CompCert. If proof is essential, CakeML is
the closer model: its proofs reach the machine code of five architectures, and its garbage collector and its long integers are proved too.

| Way | Independence | Effort, for one experienced person and a small language |
|---|---|---|
| Generate C | needs a C compiler | weeks |
| LLVM | a large dependency | 1–3 months |
| QBE | one small C program, which can be included | 1–2 months |
| A simple backend of one's own | full | 6–12 months |
| The same, fully proved | full, but needs a proof assistant | more than 5 years |

QBE is a good first step: it aims at 70% of the speed of industrial compilers with 10% of their code.

**Steps**

1. A very small core language with a precise written meaning; everything else is translated into it.
2. A reference interpreter of the core, as short and plain as possible: it is the definition of "correct".
3. Generate code for QBE, so that the language is soon of use.
4. Write the compiler in the language itself.
5. Replace QBE by a backend of one's own: first x86-64 or ARM64, with a simple allocation of registers, and writing the executable file
   itself, so that neither assembler nor linker is needed.
6. Test by comparison: random programs, for which interpreter and compiled code must agree. This finds most bugs for a small part of the
   cost of a proof.
7. Prove chosen parts later, first the meaning of the core and its types. For the allocation of registers, a small checker of each result
   is much easier than a proof of the allocator.

**Without other libraries**

- Linux: system calls directly, without libc; that interface is stable.
- macOS and Windows: the library of the system must be linked, for the system calls themselves may change between versions. Full
  independence is not practical there.
- To write oneself: allocation of memory, strings, input and output, printing of numbers, long integers (schoolbook and Karatsuba are
  enough at first).
- Not to write oneself: cryptography. Include audited code.
- To begin from nothing: keep a small interpreter in C, or an old binary of the compiler, so that the language can always be rebuilt.

**Memory: reference counting with immutable values**, as in Koka and Lean 4. It is to be decided first, for it affects the core, the
runtime and every later proof more than anything else.

| | Garbage collection | Ownership | Reference counting, immutable values |
|---|---|---|---|
| Runtime to write | large | almost none | small |
| Difficulty of the compiler | medium: must know the pointers in registers | high: needs a borrow checker | low to medium |
| Ease for the programmer | high | lower | high |
| Memory is freed | at times that cannot be foreseen | at once | at once |
| Ease of proof | hard | hard | probably the easiest |

- Cycles, the usual weakness of reference counting, mostly disappear: with immutable values and strict evaluation a new value can only
  point to older ones. Recursive functions need care: compile them as named code, not as closures that point to themselves.
- Updates can still be fast: a value whose count is 1 is seen by nobody else, so it can be changed in place.
- It suits exact mathematics: long integers, fractions, continued fractions and Levi-Civita numbers are immutable by nature.
- The costs: changing the counts takes time, values shared between threads need slower atomic counts, and a very long list must be freed
  by a loop, not by recursion.

**A first core**

```text
program  ::= def*
def      ::= def name(x1, ..., xn) = e
e        ::= x | integer | string
           | let x = e in e
           | f(e, ..., e)
           | Con(e, ..., e)            -- build data
           | match e { Con(x, ...) => e ; ... }
           | fun(x, ...) => e
```

Booleans, lists, fractions and `if` can be defined from this. Each `def` could be a doxeme and a complete program a doxa. Three rules
from the start:

1. Integers are exact and grow as needed; small ones take a single word.
2. Division of integers gives a fraction, never a float. Floats are a type of their own, so `0.1 + 0.2 == 0.3` is true by default.
3. Input and output are explicit in the type of a function; everything else is a pure function.

**First milestone:** a parser and a reference interpreter for this core that run factorial, exact fractions and an example with continued
fractions. Every later compiler is tested against it.

**What of this Edoxa has, and what it would mean for it** (added from the sources):

| Point | Edoxa now |
|---|---|
| Backend | LLVM, in `edoxac` only: `src/codegen/codegen.cc` (3,600 of the compiler's 17,000 lines) is the part to replace |
| Runtime | its own, 13,000 lines of C++: collector, scheduler, long integers, SHA-256, sockets |
| What compiled programs need | the C and C++ libraries of the system; OpenSSL, loaded only for TLS; SQLite and zlib only for the modules `sqlite` and `zlib` |
| Compiler in the language itself | done 2027-01-02: `edc` (`edoxac/selfhost/`, 7,200 lines of Edoxa) compiles the language and itself, to LLVM text or straight to an ARM64 program for Apodikt, and runs there; `edoxac`, in C++, still makes the faster programs |
| Assembler and linker | LLVM writes the object file; the C++ compiler of the system links |
| Core with a written meaning | in part: the models in `proofs/` (CPS scheme, trail, scheduler, unification, scope) |
| Reference interpreter | no |
| Exact integers and fractions | the types `bigint`, `rational` and `exact`, with literals; `int` has 64 bits, and an overflow is an error |

**What leaving LLVM would cost** (measured 2026-12-29 on the M3, best of three runs). With `-O0` LLVM translates nearly directly, about as a
simple backend of our own would:

| Program | `-O0` | `-O2` | Factor |
|---|---|---|---|
| `n_queens`, 10 queens | 38 ms | 40 ms | 1.0 |
| `ackermann`, n = 9 | 125 ms | 71 ms | 1.7 |
| `binary_trees`, depth 17 | 391 ms | 183 ms | 2.1 |
| naive reversal of 1,000 numbers, 300 times | 2,527 ms | 1,210 ms | 2.1 |
| `sieve_buffer` | 183 ms | 77 ms | 2.4 |

So up to about 2.5 times slower, on these five small programs; the runtime (long integers, `precise`, collector, scheduler) keeps its speed. To
be built again: guaranteed tail calls, each processor and system, the debug information for `edoxa-lldb`, and the trust that LLVM has from
its many users. To gain: a small compiler that can be read, and one day proved, and no work with new versions of LLVM. Building Edoxa would
still need a C++ compiler for the runtime. Recommended: LLVM stays the default, and a second backend is built beside it.

Three points of the text do not fit Edoxa as it is:

- **Reference counting.** Logic variables are bound after they are made, and the trail undoes bindings: values do change, and cycles are
  possible. The collector is built and works; keep it.
- **The core.** The one above is that of a functional language. The core of Edoxa must also have clauses, unification, choice and
  processes; the form after type checking (`src/hlds`) is where to begin.
- **The rules on numbers** would change what programs mean today: `int` that grows, and `/` of integers as a fraction. The exact types
  give both to those who ask for them.

Order proposed for Edoxa:

1. A reference interpreter for the checked form of a program, written in Edoxa, and random programs that must give the same with it and
   with `edoxac`. It is of use at once, whatever becomes of the rest, and is the meaning that a proof needs.
2. A border in the compiler between the checked program and LLVM, so that a second backend can stand beside the first.
3. A second backend: QBE, or one of our own for ARM64. To find out first: whether QBE has the guaranteed tail calls that the generated
   code relies on. LLVM stays for speed until the other one is good enough.
4. The compiler in Edoxa itself. **Done 2027-01-02:** `edc` in `edoxac/selfhost/` compiles the language and itself. For Apodikt it writes
   the ARM64 program without LLVM, runs there, and compiles itself there to the same file. Next steps:
   - numbers kept in registers: they explain why its programs are slower (counting loops most of all);
   - all mistakes of a clause at once, warnings of unused private predicates, `-g`;
   - what the small runtime of Apodikt lacks: exact reals, processes, functions computed from equations, and a collector. 76 of 188 test
     programs compile for it; most of the others wait for processes, which the exact reals need too. Integers of any size and fractions
     are there since 2027-01-02 (`user/edoxart_numbers.rs` in Apodikt): as fast as the full runtime up to some ten thousand bits, slower
     with millions, for they have Karatsuba's products but no transform.
5. The C++ library out of the runtime, then on Linux the C library too.

### Becoming a practical general-purpose agent logic language

*Status: items 1–4 done (2026-12-25; tagged `v0.1.0`).*

Edoxa is already a **general-purpose agent logic language** at the core (LLVM
compilation, static Hindley–Milner kinds/types, `func`, GC, tail calls,
π-calculus concurrency, TCP/TLS, JSON, maps/arrays, file I/O, plus agent,
normative, epistemic, and doxastic libraries). To be practical for everyday
general-purpose use, these gaps must be addressed:

1. **Ecosystem and package manager:** the Cargo-model CLI is **self-hosted
   in Edoxa itself** ([edoxac/tools/edoxa_cli.edoxa](edoxac/tools/edoxa_cli.edoxa),
   compiled to native binary `edoxac/build/edoxa` and installed by `make install`,
   using [edoxac/lib/toml.edoxa](edoxac/lib/toml.edoxa)). It includes SemVer 2.0.0
   prerelease precedence, non-destructive `add`/`remove`, lazy git tag checkouts,
   actionable conflict errors, `[assumes]` / `paradox` checking on composition,
   and automated tests (`edoxac/tests/cli.sh`).
   Ecosystem libraries now include `http` (client), `http_server` (concurrent
   HTTP/1.1 server), `regex` (ECMAScript regex via `std::regex`), `crypto`
   (SHA-256, HMAC-SHA256, hex, CSPRNG, constant-time compare), `zlib` (C FFI
   over `libz`), and `sqlite` (C FFI over `libsqlite3`, with bound parameters
   and multi-row queries), verified by `edoxac/tests/ecosystem.sh`.
   Sparse HTTP package registry/index support is implemented via
   `$EDOXA_REGISTRY` (`<base>/<name>.toml`).

   *To look at for the `edoxa` manager:*
   - **Vocabulary & naming (checked 2026-12-24):** `doxeme` (unit/package, like
     Rust's crate), `syndoxa` (full composed program, or plain *program*), and
     `paradox` (conflict/error when doxemes contradict). `doxeme` and `syndoxa`
     are free on GitHub/npm/PyPI/domains; `endoxa` is taken on PyPI (an AI
     belief-revision library), and `Edoxa` itself is crowded (`mirror-shades/doxa`
     Zig tetralemma language, `Doxahq/doxa`, `doxa-cli`/`doxa-ai`/`doxapy` on
     PyPI, `doxa.dev`/`doxa.so`). `Edoxa` and `Edoxalang` are both clean.
   - **Explicit assumptions & `paradox` checking on composition:** let each
     doxeme (in `edoxa.toml` under `[assumes]` and/or in source syntax) declare
     its assumptions, e.g. `assumes currency = MXN`, `assumes tax = 0.16`.
     Before composing doxemes into a `syndoxa`, `edoxa_cli.edoxa` checks that all
     assumptions agree and rejects contradictions (e.g. `currency = MXN` vs.
     `currency = USD`) with a `paradox` error. Same principle across layers:
     package composition (`edoxa_cli.edoxa`), norm antinomies (`kelsen.edoxa`),
     and belief consistency (`doxalogos.edoxa`).
2. **Packaging and portability:** `make dist` already makes a package with LLVM
   inside `edoxac`, which needs only the system's C++ compiler, and
   `Formula/edoxa.rb` installs `v0.1.0` with Homebrew. GitHub Actions Linux CI
   is added at `.github/workflows/ci.yml`. Remaining: packages in the
   release.
3. **FFI and interoperability:** `edoxac` now supports `-L`, `-l`, and `--link`
   (compiling `.c` files cleanly as C with automatic `-I` for `edoxart.h`;
   verified by `edoxac/tests/ffi.sh`).
4. **IDE and developer tooling:** VS Code has syntax highlighting (`0.3.0`),
   a DAP server (`vscode-edoxa/dap.js` on top of `--debug-json`, with file:line
   and function breakpoints), and a baseline LSP server (`vscode-edoxa/lsp.js`:
   diagnostics, document symbols, go-to-definition, hover, completion).
   `edoxa fmt`, `edoxa lint`, and `edoxa doc` are now implemented in `edoxa_cli.edoxa`.
5. **Ergonomics for everyday code:** backtracking and relational style excel
   for search, compilers, parsers, rules, and symbolic AI, and π-calculus
   excels for concurrent services — while heavy mutable state, tight numerical
   kernels, and CRUD workflows remain more verbose than in Go, Rust, Python, or
   Haskell.
6. **Small language rough edges:** determinism of higher-order calls is done for
   closures written at the call; a closure held in a variable, or captured by a
   lambda, is still nondet, so such loops over `map` need `once` (see "Later").
   *Done (2026-12-24):* `det`/`multi` mode checks (`ALO` least fixpoint) and
   stronger head/body/guard exclusion (`det_excl_test.edoxa`).

Highest-leverage order: **(1) clean C FFI** *(done)*, **(2) Linux CI + tagged release `v0.1.0`** *(done)*, **(3) HTTP server/CLI/SQL/regex/zlib/crypto/registry** *(done)*, and **(4) LSP server + `fmt`/`lint`/`doc`** *(done)*.
