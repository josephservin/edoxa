#!/usr/bin/env python3
"""A race: creal against iRRAM, integer against GMP, and both against FLINT (with Arb), on classic algorithms.

  examples/race/race.py [ROUNDS] [--tex FILE]     the median of ROUNDS runs (5), the three programs in turn

--tex writes the table and the plot of the paper (dokumentation/lrt-in-edoxa.md) to FILE.

It builds the runners in build/race. Needed: edoxac (make), a C and a C++ compiler, GMP (gmp.h), FLINT 3
(flint/arb.h) and iRRAM (https://github.com/norbert-mueller/iRRAM). Where they are installed can be said with GMP=...,
FLINT=... and IRRAM=...; a runner that cannot be built does not take part. Each runner measures its own time, without its start. The answers have to agree."""
import decimal, os, re, statistics, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(TOP, "build", "race")
CASES = [  # case, N, what it is, its short name in the paper and what N is
    ("ackermann2_real", [20, 40, 80], "Ackermann 2 N, N a real number", "Ackermann 2", "argument"),
    ("ackermann3_real", [2, 3, 4], "Ackermann 3 N, N a real number", "Ackermann 3", "argument"),
    ("harmonic_real", [1000, 10000, 100000], "1 + 1/2 + ... + 1/N, 20 places", "Harmonic sum", "terms"),
    ("roots_real", [100, 1000, 10000], "N square roots inside of each other, 20 places", "Nested roots", "roots"),
    ("sort_real", [100, 1000, 10000], "sorting N square roots", "Sorting", "numbers"),
    ("simpson_real", [10, 100, 1000], "exp(-x^2) from 0 to 1 by Simpson's rule, 2 N pieces, 20 places", "Simpson", "double pieces"),
    ("logistic_real", [100, 1000, 10000], "logistic map, N steps, 20 places", "Logistic map", "steps"),
    ("muller_real", [100, 1000, 10000], "Muller's recurrence, N steps, 20 places", "Muller", "steps"),
    ("hilbert_real", [10, 20, 40], "Hilbert's matrix N x N by elimination, 20 places", "Hilbert matrix", "rows"),
    ("newton_real", [50, 1000, 10000], "root of 2 by Newton's method, N places", "Newton", "places"),
    ("mean_real", [50, 1000, 10000], "pi by the arithmetic-geometric mean, N places", "Gauss and Legendre", "places"),
    ("functions_real", [50, 1000, 10000], "exp, sin, log, arctan and roots, N places", "Functions", "places"),
    ("ackermann3_whole", [5, 7, 9], "Ackermann 3 N, naive recursion", "Ackermann 3", "argument"),
    ("ackermann4_whole", [1, 2], "Ackermann 4 N, up to 65536 bits", "Ackermann 4", "argument"),
    ("logistic_whole", [10, 16, 20], "logistic map, N steps, exact fraction", "Logistic map", "steps"),
    ("factorial_whole", [100, 1000, 10000], "N!, one factor after the other", "Factorial", "factors"),
    ("fibonacci_whole", [1000, 10000, 100000], "the N-th Fibonacci number by N sums", "Fibonacci", "sums"),
    ("machin_whole", [100, 1000, 10000], "N places of pi by Machin's formula", "Machin", "places"),
    ("lucas_whole", [500, 2000, 8000], "Lucas-Lehmer test of 2^N - 1", "Lucas and Lehmer", "bits"),
    ("euclid_whole", [100, 1000, 10000], "steps of Euclid's algorithm for 3^N and 2^(3N/2)", "Euclid", "power"),
]


PLACES = ("newton_real", "mean_real", "functions_real")  # N is the number of places


def first_dir(*names):
    return next((os.path.expanduser(n) for n in names if n and os.path.isdir(os.path.expanduser(n))), "/usr/local")


def build():
    gmp = first_dir(os.environ.get("GMP"), "/opt/homebrew/opt/gmp", "/usr/local/opt/gmp")
    irram = first_dir(os.environ.get("IRRAM"), "~/.local/irram", "/usr/local/irram")
    flint = first_dir(os.environ.get("FLINT"), "/opt/homebrew/opt/flint", "/usr/local/opt/flint")
    brew = first_dir("/opt/homebrew", "/usr/local")
    dirs = [f"-I{gmp}/include", f"-L{gmp}/lib", f"-I{brew}/include", f"-L{brew}/lib"]
    commands = {
        "edoxa": [f"{TOP}/build/edoxac", f"{HERE}/race.edoxa", "-o", f"{OUT}/edoxa"],
        "gmp": ["cc", "-O2", f"{HERE}/race_gmp.c", *dirs, "-lgmp", "-o", f"{OUT}/gmp"],
        "irram": ["c++", "-std=c++11", "-O2", "-w", f"{HERE}/race_irram.cc", f"-I{irram}/include", f"-L{irram}/lib", *dirs,
                  "-liRRAM", "-lmpfr", "-lgmp", f"-Wl,-rpath,{irram}/lib", "-o", f"{OUT}/irram"],
        "flint": ["c++", "-std=c++20", "-O2", f"{HERE}/race_flint.cc", f"-I{flint}/include", f"-L{flint}/lib", *dirs,
                  "-lflint", "-lmpfr", "-lgmp", "-o", f"{OUT}/flint"],
    }
    os.makedirs(OUT, exist_ok=True)
    ready = set()
    for name, command in commands.items():
        try:
            r = subprocess.run(command, capture_output=True, text=True)
            if r.returncode == 0:
                ready.add(name)
            else:
                print(f"{name} does not take part: {(r.stderr or r.stdout).strip().splitlines()[0]}")
        except FileNotFoundError as e:
            print(f"{name} does not take part: {e}")
    return ready


def run(runner, case, n):
    """The time in ms, and the answer; or why there is none"""
    try:
        r = subprocess.run([f"{OUT}/{runner}", case, str(n)], capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return None, "more than 60 s"
    if r.returncode:
        return None, (r.stderr.strip().splitlines() or ["stopped"])[-1]
    t, a = r.stdout.strip().split(" ", 1)
    return float(t), a.strip()


def race(runners, ready, case, n, rounds):
    """For each runner: the median time, and the answer; or None, and why there is none"""
    times, answers = [[] for _ in runners], [None for _ in runners]
    for _ in range(rounds):
        for i, runner in enumerate(runners):
            if times[i] is None:
                continue
            t, answers[i] = run(runner, case, n) if runner in ready else (None, "not built")
            times[i] = None if t is None else times[i] + [t]
    return [(t and statistics.median(t), a) for t, a in zip(times, answers)]


def same(a, b, places):
    """The same number; of reals, up to the last places, which are rounded. iRRAM counts them from the first digit"""
    if "bits" in a:
        return a == b
    decimal.getcontext().prec = places + 40
    x, y = (decimal.Decimal(re.sub(r"\s", "", s)) for s in (a, b))
    return abs(x - y) <= decimal.Decimal(10) ** (2 - places) * max(1, abs(x))


def number(t):
    """Three digits, as the tables of the paper have them"""
    return f"{t:,.0f}" if t >= 100 else f"{t:.1f}" if t >= 10 else f"{t:.2f}" if t >= 1 else f"{t:.3f}"


def factor(x):
    return f"{x:.1f}" if x >= 0.95 else f"{x:.2f}"


def table(rows, ours, theirs):
    lines = [f"| Task | Size | {ours} | {theirs} | FLINT | / {theirs} | / FLINT |", "|:---|---:|---:|---:|---:|---:|---:|"]
    for name, unit, results in rows:
        for k, (n, t, *others) in enumerate(results):
            title = f"{name}, {unit}" if k == 0 else ""
            cells = [number(t)] + [u and number(u) or "" for u in others] + [u and factor(t / u) or "" for u in others]
            lines.append(f"| {title} | {n:,} | " + " | ".join(cells) + " |")
    return "\n".join(lines)


def summary(results, ours, theirs):
    for i, other in enumerate(theirs):
        f = [r[1] / r[2 + i] for r in results if r[2 + i]]
        if f:
            print(f"{ours} / {other}: {min(f):.2f} to {max(f):.2f}, {statistics.geometric_mean(f):.2f} in the mean, "
                  f"{ours} faster in {sum(x < 1 for x in f)} of {len(f)}")


def plot(rows, label, low, high, last):
    """One panel: a row for each task, and a mark for each size at the factor between the two times"""
    names = ",".join("{" + name + "}" for name, *_ in rows)
    out = [f"\\nextgroupplot[xmin={low}, xmax={high}, ymin=0.4, ymax={len(rows)}.6, y dir=reverse, height={0.52 * len(rows) + 1.2:.2f}cm,",
           f"  ytick={{1,...,{len(rows)}}}, yticklabels={{{names}}}, xlabel={{{label}}}]",
           f"\\draw[thick, black!60] (axis cs:1,0.4) -- (axis cs:1,{len(rows)}.6);"]
    for y, (_, _, results) in enumerate(rows, 1):
        f = [t / u for _, t, u, _ in results]
        out.append(f"\\draw[black!30, line width=1.2pt] (axis cs:{min(f):.3f},{y}) -- (axis cs:{max(f):.3f},{y});")
    for k, style in enumerate(("small", "middle", "large")):
        points = " ".join(f"({r[k][1] / r[k][2]:.3f},{y})" for y, (_, _, r) in enumerate(rows, 1) if len(r) == 3 or k < len(r))
        out.append(f"\\addplot[{style} size] coordinates {{{points}}};")
        if last:
            out.append(f"\\addlegendentry{{{style} size}}")
    return "\n".join(out)


def main():
    args = sys.argv[1:]
    tex = args.pop(args.index("--tex") + 1) if "--tex" in args else None
    args = [a for a in args if a != "--tex"]
    rounds = int(args[0]) if args else 5
    ready = build()
    wrong = 0
    done = {"real": [], "whole": []}
    for case, sizes, title, name, unit in CASES:
        kind = case.rsplit("_", 1)[1]
        ours, other, theirs = ("creal", "irram", "iRRAM") if kind == "real" else ("integer", "gmp", "GMP")
        print(f"\n{title}\n{'N':>8} {ours + ' ms':>12} {theirs + ' ms':>12} {'FLINT ms':>12}  winner")
        results = []
        for n in sizes:
            found = race(("edoxa", other, "flint"), ready, case, n, rounds)
            names = (ours, theirs, "FLINT")
            t, a = found[0]
            finished = [(u, name, b) for (u, b), name in zip(found, names) if u is not None]
            missing = [f"{name}: {b}" for (u, b), name in zip(found, names) if u is None and b != "not built"]
            bad = [f"{a} / {name}: {b}" for u, name, b in finished
                   if t is not None and not same(a, b, n if case in PLACES else 5 if case.startswith("ackermann") else 20)]
            if bad:
                wrong += 1
                verdict = "DIFFERENT ANSWERS: " + "; ".join(bad)
            else:
                verdict = "; ".join(([min(finished)[1]] if finished else []) + missing)
                if t is not None:
                    results.append((n, *(u if u is None else max(u, 1e-3) for u, _ in found)))
            print(f"{n:>8} " + " ".join(f"{'-' if u is None else f'{u:.3f}':>12}" for u, _ in found) + f"  {verdict}", flush=True)
        done[kind].append((name, unit, results))
    print()
    summary([r for _, _, results in done["real"] for r in results], "creal", ("iRRAM", "FLINT"))
    summary([r for _, _, results in done["whole"] for r in results], "integer", ("GMP", "FLINT"))
    if tex:
        with open(tex, "w") as f:
            f.write(table(done["real"], "`creal`", "iRRAM") + "\n\n" + table(done["whole"], "`integer`", "GMP") + "\n\n")
            f.write(plot(done["real"], "time of \\texttt{creal} / time of iRRAM", 0.1, 10, False) + "\n")
            f.write(plot(done["whole"], "time of \\texttt{integer} / time of GMP", 0.1, 10, True) + "\n")
    sys.exit(wrong > 0)


main()
