#!/usr/bin/env python3
"""A race: creal against iRRAM, and integer against GMP, on Ackermann's function and the logistic map.

  examples/race/race.py [ROUNDS]        best time of ROUNDS runs (5)

It builds the runners in build/race. Needed: edoxac (make), a C and a C++ compiler, GMP (gmp.h) and iRRAM
(https://github.com/norbert-mueller/iRRAM). Where they are installed can be said with GMP=... and IRRAM=...; a runner that
cannot be built does not take part. Each runner measures its own time, without its start. The answers have to agree."""
import os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(TOP, "build", "race")
CASES = [  # case, N, what it is
    ("ackermann2_real", [20, 40, 80], "Ackermann 2 N, N a real number"),
    ("ackermann3_real", [2, 3, 4], "Ackermann 3 N, N a real number"),
    ("logistic_real", [100, 1000, 10000], "logistic map, N steps, 20 places"),
    ("ackermann3_whole", [5, 7, 9], "Ackermann 3 N, naive recursion"),
    ("ackermann4_whole", [1, 2], "Ackermann 4 N, up to 65536 bits"),
    ("logistic_whole", [10, 16, 20], "logistic map, N steps, exact fraction"),
]


def first_dir(*names):
    return next((os.path.expanduser(n) for n in names if n and os.path.isdir(os.path.expanduser(n))), "/usr/local")


def build():
    gmp = first_dir(os.environ.get("GMP"), "/opt/homebrew/opt/gmp", "/usr/local/opt/gmp")
    irram = first_dir(os.environ.get("IRRAM"), "~/.local/irram", "/usr/local/irram")
    brew = first_dir("/opt/homebrew", "/usr/local")
    dirs = [f"-I{gmp}/include", f"-L{gmp}/lib", f"-I{brew}/include", f"-L{brew}/lib"]
    commands = {
        "edoxa": [f"{TOP}/build/edoxac", f"{HERE}/race.edoxa", "-o", f"{OUT}/edoxa"],
        "gmp": ["cc", "-O2", f"{HERE}/race_gmp.c", *dirs, "-lgmp", "-o", f"{OUT}/gmp"],
        "irram": ["c++", "-std=c++11", "-O2", "-w", f"{HERE}/race_irram.cc", f"-I{irram}/include", f"-L{irram}/lib", *dirs,
                  "-liRRAM", "-lmpfr", "-lgmp", f"-Wl,-rpath,{irram}/lib", "-o", f"{OUT}/irram"],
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


def run(runner, case, n, rounds):
    """The best time in ms, and the answer; or why there is none"""
    best = answer = None
    for _ in range(rounds):
        try:
            r = subprocess.run([f"{OUT}/{runner}", case, str(n)], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired:
            return None, "more than 60 s"
        if r.returncode:
            return None, (r.stderr.strip().splitlines() or ["stopped"])[-1]
        t, a = r.stdout.strip().split(" ", 1)
        best = float(t) if best is None else min(best, float(t))
        answer = a.strip()
    return best, answer


def same(a, b):
    if "bits" in a:
        return a == b
    digits = lambda s: float(re.sub(r"\s", "", s))
    return abs(digits(a) - digits(b)) <= 1e-6 * max(1, abs(digits(a)))


def main():
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    ready = build()
    wrong = 0
    for case, sizes, title in CASES:
        ours, other, theirs = ("creal", "irram", "iRRAM") if case.endswith("real") else ("integer", "gmp", "GMP")
        print(f"\n{title}\n{'N':>8} {ours + ' ms':>12} {theirs + ' ms':>12}  winner")
        for n in sizes:
            t, a = run("edoxa", case, n, rounds) if "edoxa" in ready else (None, "not built")
            u, b = run(other, case, n, rounds) if other in ready else (None, "not built")
            show = lambda x: "-" if x is None else f"{x:.3f}"
            if t is None or u is None:
                verdict = f"{ours}: {a}" if t is None else f"{theirs}: {b}"
            elif not same(a, b):
                wrong += 1
                verdict = f"DIFFERENT ANSWERS: {a} / {b}"
            else:
                verdict = f"{ours if t < u else theirs}, {max(t, u) / max(min(t, u), 1e-3):.1f} times faster"
            print(f"{n:>8} {show(t):>12} {show(u):>12}  {verdict}")
    sys.exit(wrong > 0)


main()
