# edc: the compiler of Edoxa in Edoxa

`edc` is the compiler of Edoxa, written in Edoxa (7,200 lines). It compiles itself: compiled by `edoxac` and compiled by itself, it
writes the same text for its own source. It writes either LLVM text, or a finished program for Apodikt on ARM64, for which it needs
neither LLVM nor an assembler nor a linker.

```sh
build/edoxac selfhost/edc.edoxa -o edc                 # the first time, with edoxac
./edc -I lib selfhost/edc.edoxa edc2.ll                # then with itself
clang++ -O2 -Wno-override-module edc2.ll build/libedoxart.a -o edc2
./edc -I lib -I ../../apodikt/user File.edoxa File.elf # a program for Apodikt
sh tests/selfhost.sh                                   # the tests, one minute
```

`edc [-I Directory]... File.edoxa Out.ll` or `Out.elf`. Mistakes are reported with their places, and then the status is 1. For `.elf` a
directory of `-I` holds `edoxart.elf` and `edoxart.sym`, the small runtime (`make -C user edoxart.elf` in Apodikt). `selfhost/edcc.sh`
compiles and links in one step, also programs with C, C++ and Rust in them.

| File | Contents |
|---|---|
| `edc.edoxa` | the driver |
| `edc_read` | lexer and reader: text to terms |
| `edc_macro`, `edc_blocks` | macros; agent, system and model blocks |
| `edc_load` | modules, kinds, declarations, clauses, grammar rules |
| `edc_check`, `edc_declared` | types and overloaded names; calls of functions come out of the terms; declarations |
| `edc_modes`, `edc_once`, `edc_cases`, `edc_pure`, `edc_bounds`, `edc_buffers` | promises (`mode`), determinism, forgotten cases, pure functions, bounds, buffers |
| `edc_explain`, `edc_meta`, `edc_table`, `edc_checks`, `edc_extern` | `because`, rules as data, tabling, `check` and `never`, C, C++ and Rust |
| `edc_emit`, `edc_print` | code for clauses and goals (the head of the file explains the scheme); the LLVM text |
| `edc_arm` | from that text to ARM64 code and an ELF file |
| `edc_lists`, `edc_vars` | lists, with one solution in every mode; variables of terms |

## Inside Apodikt

`edc` runs in Apodikt, compiles programs there, and compiles itself there. The file that it makes of itself there, the one that this one
makes, and the one made on macOS are the same, byte by byte (2027-01-02).

Of the 185 programs of `tests/` and `examples/` with an expected output, 68 need only what the small runtime has; 64 of them print there
what they print here. The other 4 need functions that are computed from equations. The remaining 117 cannot be made for Apodikt yet:
its runtime has no processes, channels and network, no big integers, fractions and exact reals, and no JSON. `edc` names what is missing.
Blocks `extern c`, `extern cpp`, `extern rust` and `export rust` need LLVM.

The small runtime has no collector. A goal that fails gives its memory back, and `alone` (in `edc_lists`) uses this: a step of the
compiler runs as the only solution of a goal, and only its result stays. What a program makes on a way without failure stays until it ends.

## Differences to edoxac

- Of several mistakes in one clause or block it reports the first. Some messages have other words.
- It does not warn of private predicates that are not used, and writes nothing for a debugger (`-g`).
- A procedure looks at its arguments when it is called and sets one bit for each clause that may fit; with one bit left it jumps there.
  So the stack grows only with open alternatives, and a last call never uses any.
- Numbers are always cells in the heap, so loops that count are much slower than with `edoxac`: 20,000,000 steps took 1.19 s, and less
  than 0.01 s with `edoxac` (measured once, Apple silicon, 2027-01-01).
- The arguments of a call go through one array of the program, so its programs must run with one worker (the default).
