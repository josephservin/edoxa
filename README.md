# Edoxa

Edoxa is a statically typed, compiled higher-order logic and multi-agent programming language. It unifies three formal traditions in a single language compiled to native code via LLVM:

- **Higher-order logic programming (λProlog):** static Hindley–Milner kinds and types, hereditary Harrop clauses, λ-abstractions, `pi`, `sigma`, hypothetical implication (`=>`), and inferred modes/determinism.
- **π-calculus concurrency:** typed synchronous channels (`!`, `?`), restriction, guarded choice (`+`), and `spawn` executed by a concurrent runtime.
- **Agent, normative, and modal reasoning:** declarative `agent`, `template`, `system`, and `model` blocks backed by pure-Edoxa standard libraries for Atkinson value-based BDI reasoning, KARO, Bratman plans, Cohen–Levesque intentions, Kelsenian normative systems, intuitionistic hybrid logic (IHL), and multi-agent communication.

**Exact real numbers, built in.** Edoxa has exact real arithmetic as part of the language, based on LRT (Marcial-Romero and Escardó, 2007). You say how exact the answer must be, and the system finds the precision. The arithmetic is Edoxa's own, without GMP or MPFR. The rules of the language and the algorithms for real numbers are proved sound in Lean, for models that are tested against the code. On twelve classic algorithms it takes 0.12 to 1.2 times as long as iRRAM (Apple M3 Max).

**Big integers of its own.** Edoxa's integers have no size limit other than memory and use no external library. On eight classic algorithms they take 1.1 times as long as GMP on average, from 0.21 to 3.8 times (Apple M3 Max).

## Building

Requirements: a C++ compiler (`clang++` or `g++`), LLVM (21 or newer), `make`, and `zstd` (when linking LLVM statically).

```sh
make -C edoxac all
```

This produces:

- `edoxac/build/edoxac` — the Edoxa compiler
- `edoxac/build/libedoxart.a` — the Edoxa runtime library
- `edoxac/build/edoxa` — the self-hosted package manager and project builder (uses `edoxa.toml` / `edoxa.lock`)

Install via Homebrew on macOS:

```sh
brew tap josephservin/edoxa https://github.com/josephservin/edoxa.git
brew trust --formula josephservin/edoxa/edoxa
brew install edoxa
```

See [edoxac/README.md](edoxac/README.md) for compiler options, environment variables, and installation details.

## Quick start

Run an example directly with `edoxac`:

```sh
edoxac/build/edoxac edoxac/examples/bdi.edoxa --run
```

Or create and run a project with `edoxa` (with `edoxac/build` on your `PATH`, or `EDOXAC` pointing to `edoxac/build/edoxac`):

```sh
edoxa new hello
cd hello
edoxa run
```

## Running tests

```sh
sh edoxac/tests/run.sh          # compiler and standard library suite
```

## Repository layout

| Path | Contents |
|---|---|
| `edoxac/` | Compiler (`src/`), runtime (`runtime/`), standard library (`lib/`), CLI manager (`tools/`), tests, examples, and [language reference](edoxac/docs/reference.md) |
| `dokumentation/` | Language manual ([edoxalang.md](dokumentation/edoxalang.md)) and modal/argumentation notes |
| `docs/` | [Technical report](docs/Edoxa-Technical-Report.md) on the formalism, compiler, runtime, and verification |
| `proofs/` | Lean 4 proofs for core properties of the compilation scheme and runtime |
| `benchmarks/` | Cross-system benchmarks |
| `vscode-edoxa/` | VS Code extension (syntax highlighting, snippets, check/build/run, LLDB debugging) |
| `Formula/` | Homebrew formula (`edoxa.rb`) |
| `edoxagrammar.md` | Language grammar |
| `PLAN.md` | Project status and roadmap |

## Documentation

- **Grammar:** [edoxagrammar.md](edoxagrammar.md)
- **Language Reference:** [edoxac/docs/reference.md](edoxac/docs/reference.md)
- **Manual:** [dokumentation/edoxalang.md](dokumentation/edoxalang.md)
- **Technical Report:** [docs/Edoxa-Technical-Report.md](docs/Edoxa-Technical-Report.md)
- **Compiler & CLI:** [edoxac/README.md](edoxac/README.md)
- **VS Code Extension:** [vscode-edoxa/README.md](vscode-edoxa/README.md)

## License

This project is licensed under the [MIT License](LICENSE).
