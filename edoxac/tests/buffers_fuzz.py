#!/usr/bin/env python3
"""Look for holes in the check of buffers (src/check/infer.cc, "buffers"). Run by hand:

    tests/buffers_fuzz.py [seconds [seed]]

It makes random programs with buffers and runs each in an interpreter of its own, twice:
once so that failure undoes the changes of a buffer, once so that they remain. Where the
output differs, the compiler must refuse the program; one that it accepts is a hole."""
import multiprocessing as mp
import os
import random
import subprocess
import sys
import tempfile
import time

EDOXAC = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'build', 'edoxac')
SIZE = 3


class Gen:
    """Programs. An expression is ('v', name), ('n', number) or ('+', a, b)."""

    def __init__(self, r):
        self.r, self.n, self.preds = r, 0, []

    def new(self, p):
        self.n += 1
        return p + str(self.n)

    def e(self, vs):
        return ('v', self.r.choice(vs)) if vs and self.r.random() < .5 else ('n', self.r.randint(0, 2))

    def ix(self):
        return ('n', self.r.choice([0, 0, 1]))

    def dump(self, b):  # goals that print the buffer b
        g = []
        for i in range(SIZE):
            x = self.new('X')
            g += [('get', ('n', i), b, x), ('print', ('v', x))]
        return g

    def seen(self, g, bs):  # g, mostly after a buffer has been printed
        return ('and', self.dump(self.r.choice(bs)) + [g]) if self.r.random() < .7 else g

    def goal(self, vs, bs, d, level):
        """A goal, and the new variables that it binds. vs, bs: the numbers and buffers there are"""
        r, b = self.r.random(), self.r.choice(bs)
        sub = lambda more=(): self.conj(vs + list(more), bs, d - 1, level)
        if d <= 0:
            r *= .7
        if r < .25:
            return ('put', self.ix(), self.e(vs), b), []
        if r < .3:
            x = self.new('X')
            return ('and', [('get', ('n', 0), b, x), ('put', ('n', 0), ('+', ('v', x), ('n', 1)), b)]), [x]
        if r < .38:
            x = self.new('X')
            return ('get', self.ix(), b, x), [x]
        if r < .45:
            return ('test', self.ix(), b, self.r.choice('<=>'), self.e(vs)), []
        lower = [p for p, _, l in self.preds if l < level]
        if r < .55 and lower:
            p = self.r.choice(lower)
            if vs and self.r.random() < .4:
                return ('call', p, self.e(vs), b, self.r.choice(vs)), []
            x = self.new('X')
            return ('call', p, self.e(vs), b, x), [x]
        if r < .6:
            return ('cmp', self.e(vs), self.r.choice('<=>'), self.e(vs)), []
        if r < .68:
            x = self.new('X')
            return ('member', x, [self.r.randint(0, 2) for _ in range(2)]), [x]
        if r < .7:
            return ('fail',), []
        if r < .82:
            c, cv = sub()
            return ('ite', c, sub(cv)[0], self.seen(sub()[0], bs)), []
        if r < .89:
            return ('or', sub()[0], self.seen(sub()[0], bs)), []
        if r < .95:
            return ('not', sub()[0]), []
        nb = self.new('b')
        return ('with', nb, ('and', [self.conj(vs, bs + [nb], d - 1, level)[0]] + self.dump(nb))), []

    def conj(self, vs, bs, d, level):
        gs, new = [], []
        for _ in range(self.r.randint(1, 3)):
            g, v = self.goal(vs + new, bs, d, level)
            gs.append(g)
            new += v
        return ('and', gs), new

    def program(self):
        """The main goal; the predicates are in preds: name, clauses, level"""
        for i in range(self.r.choice([0, 1, 1, 2])):
            clauses = []
            for h in self.r.choice([[None], [0, 1], [0, None], [None, None]]):
                a, b, o = self.new('A'), self.new('B'), self.new('R')
                vs = [a] if h is None else []
                g, v = self.conj(vs, [b], 1, i)
                gs = [self.seen(g, [b]) if clauses else g, ('is', o, self.e(vs + v))]
                if self.r.random() < .3:  # the result first: then the goal can fail after it
                    gs = [('is', o, self.e(vs)), gs[0]]
                clauses.append((h, a, b, o, ('and', gs)))
            self.preds.append(('p%d' % i, clauses, i))
        b = self.new('b')
        g, v = self.conj([], [b], 2, 9)
        if self.r.random() < .6:
            t = ('with', b, ('ite', g, ('and', self.dump(b)), ('and', self.dump(b))))
        else:
            t = ('with', b, ('and', [g] + self.dump(b) + [('cmp', self.e(v), '>', self.e([]))]))
        return ('ite', t, ('true',), ('print', ('n', 77)))


def exp(e):
    return str(e[1]) if e[0] in 'vn' else '(%s + %s)' % (exp(e[1]), exp(e[2]))


def goal(g):
    k = g[0]
    if k == 'put': return 'put %s %s %s' % (exp(g[1]), exp(g[2]), g[3])
    if k == 'get': return '%s = at %s %s' % (g[3], exp(g[1]), g[2])
    if k == 'test': return 'at %s %s %s %s' % (exp(g[1]), g[2], g[3], exp(g[4]))
    if k == 'call': return '%s %s %s %s' % (g[1], exp(g[2]), g[3], g[4])
    if k == 'cmp': return '%s %s %s' % (exp(g[1]), g[2], exp(g[3]))
    if k == 'print': return 'print %s, print " "' % exp(g[1])
    if k == 'member': return 'member %s %s' % (g[1], g[2])
    if k == 'and': return '(' + ', '.join(map(goal, g[1])) + ')'
    if k == 'ite': return '( %s -> %s ; %s )' % tuple(map(goal, g[1:]))
    if k == 'or': return '( %s ; %s )' % (goal(g[1]), goal(g[2]))
    if k == 'not': return 'not %s' % goal(g[1])
    if k == 'with': return 'with_buffer %d (%s\\ %s)' % (SIZE, g[1], goal(g[2]))
    if k == 'is': return '%s = %s' % (g[1], exp(g[2]))
    return k


def text(name, preds, main):
    t = 'module %s.\naccumulate buffers, lists.\n' % name
    for p, clauses, _ in preds:
        t += 'type %s int -> buffer -> int -> o.\n' % p
        for h, a, b, r, g in clauses:
            t += '%s %s %s %s :- %s.\n' % (p, a if h is None else h, b, r, goal(g))
    return t + 'type main o.\nmain :- %s.\n' % goal(main)


class Long(Exception):
    pass


def output(preds, main, undo):
    """What the program prints, if failure undoes the changes of a buffer, or if not"""
    clauses, out, steps = {p: cs for p, cs, _ in preds}, [], 0

    def value(e, E):
        return E[e[1]] if e[0] == 'v' else e[1] if e[0] == 'n' else value(e[1], E) + value(e[2], E)

    def test(a, op, b):
        return a < b if op == '<' else a > b if op == '>' else a == b

    def bind(E, x, v):
        if x in E:
            return [E] if E[x] == v else []
        return [{**E, x: v}]

    def solve(g, E):
        nonlocal steps
        steps += 1
        if steps > 20000:
            raise Long
        k = g[0]
        if k == 'put':
            b, i, v = E[g[3]], value(g[1], E), value(g[2], E)
            old, b[i] = b[i], v
            yield E
            if undo:
                b[i] = old
        elif k == 'get':
            yield from bind(E, g[3], E[g[2]][value(g[1], E)])
        elif k == 'test':
            if test(E[g[2]][value(g[1], E)], g[3], value(g[4], E)):
                yield E
        elif k == 'call':
            x, b = value(g[2], E), E[g[3]]
            for h, a, bv, r, body in clauses[g[1]]:
                if h is None or h == x:
                    F = {a: x, bv: b}
                    if g[4] in E:
                        F[r] = E[g[4]]
                    for G in solve(body, F):
                        yield from bind(E, g[4], G[r])
        elif k == 'cmp':
            if test(value(g[1], E), g[2], value(g[3], E)):
                yield E
        elif k == 'print':
            out.append(value(g[1], E))
            yield E
        elif k == 'member':
            for v in g[2]:
                yield from bind(E, g[1], v)
        elif k == 'true':
            yield E
        elif k == 'and':
            def rest(i, E):
                if i == len(g[1]):
                    yield E
                else:
                    for F in solve(g[1][i], E):
                        yield from rest(i + 1, F)
            yield from rest(0, E)
        elif k == 'ite':
            F = next(solve(g[1], E), None)
            yield from solve(g[3], E) if F is None else solve(g[2], F)
        elif k == 'or':
            yield from solve(g[1], E)
            yield from solve(g[2], E)
        elif k == 'not':
            before = [(b, list(b)) for b in E.values() if isinstance(b, list)]
            F = next(solve(g[1], E), None)
            if undo:
                for b, old in before:
                    b[:] = old
            if F is None:
                yield E
        elif k == 'with':
            yield from solve(g[2], {**E, g[1]: [0] * SIZE})
        elif k == 'is':
            yield from bind(E, g[1], value(g[2], E))

    next(solve(main, {}), None)
    return out


def work(a):
    seed, seconds, folder = a
    end, made, refused, holes = time.time() + seconds, 0, 0, []
    while time.time() < end:
        made += 1
        name = 'f%d_%d' % (seed, made)
        g = Gen(random.Random(name))
        main = g.program()
        try:
            if output(g.preds, main, True) == output(g.preds, main, False):
                continue
        except Long:
            continue
        file = os.path.join(folder, name + '.edoxa')
        with open(file, 'w') as f:
            f.write(text(name, g.preds, main))
        c = subprocess.run([EDOXAC, '--check', file], capture_output=True, text=True)
        errors = [l for l in c.stderr.splitlines() if ' error: ' in l]
        if c.returncode and errors and all('buffer' in l for l in errors):
            refused += 1
            os.remove(file)
        else:
            holes.append(file)
    return made, refused, holes


if __name__ == '__main__':
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 20
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    folder = tempfile.mkdtemp(prefix='buffers_fuzz')
    n = min(8, os.cpu_count() or 1)
    with mp.Pool(n) as pool:
        results = pool.map(work, [(seed + i, seconds, folder) for i in range(n)])
    holes = [h for r in results for h in r[2]]
    print('%d programs, %d of them show a change that was not undone: %d refused, %d accepted' %
          (sum(r[0] for r in results), sum(r[1] for r in results) + len(holes), sum(r[1] for r in results), len(holes)))
    for h in holes[:10]:
        print('HOLE', h)
    sys.exit(bool(holes))
