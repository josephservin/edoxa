---
title: "LRT in Edoxa: exact real numbers in a logic programming language"
author: "Joseph Servin"
date: "1 January 2027"
geometry: margin=2.5cm
fontsize: 11pt
colorlinks: true
numbersections: true
bibliography: lrt-in-edoxa.bib
link-citations: true
abstract: |
  LRT is a sequential language for exact real numbers: PCF with intervals and a test that may answer either way where both
  answers are right. Its semantics has been settled since 2007, but its implementations have been slow or hungry for memory. We
  describe how LRT is used in Edoxa, a compiled, statically typed logic programming language with processes. Its three
  constructs were a library there first, because clauses with several solutions express the test directly. We then
  describe what was changed on the way to a usable type of real numbers: the depth of the computation is found by restarting,
  too little information is kept apart from falsehood, the compiler refuses equality on real numbers and refuses side effects in
  goals that are run again, and a second type, `precise`, keeps the test of LRT but computes with balls of a fixed precision.
  Sixty steps of the logistic map take 0.3 ms with `precise`, while ten steps take 50 s in LRT itself. Compared with
  iRRAM, `precise` takes 0.04 to 3.5 times as long for the logistic map and for constants with up to 10,000 decimal places. The four operations, the square root, the exponential function, the logarithm, sine, cosine, arc tangent and $\pi$, the comparisons, limits, Gosper's arithmetic on continued fractions and the loop that finds the number of bits of `precise` are proved sound in Lean, for a model that is compared with the code; this uncovered a wrong answer for numbers near $2^{2^{63}}$, now repaired. We amend LRT by operations as constants, sharing and limits; soundness, coherence and completeness of the amended language are proved in Lean, for a model, as is that programs of LRT keep their values in it. Its constructs are now a part of
  Edoxa itself, and a program can be run on a whole interval, which proves what holds of all numbers in it. Its exact type `creal`, whose numbers can be kept, takes 0.12 to 1.2 times the time of iRRAM on twelve classic algorithms, and 0.60 times in the mean; compared with Arb it takes 0.17 to 3.0 times, and 0.83 times in the mean.
---

# Introduction

A program that computes with floating-point numbers gives an answer whether or not it has any correct digits. The
logistic map $x \mapsto 4x(1-x)$, started at $43/64$, is the example used throughout the literature on LRT: after 60 steps the
true value is $0.315445\ldots$, and double precision gives $0.757153$ [@MarcialRomero2012]. In exact real arithmetic the
user says how exact the answer has to be, and the system finds out how exactly it has to compute.

LRT, the *language for redundant test*, is a theoretical answer to the question of what such a language
should look like [@MarcialRomeroEscardo2004; @MarcialRomero2004; @MarcialRomeroEscardo2007]. This paper is about its practical use in Edoxa. It makes three points:

1. **LRT fits a logic programming language.** Its characteristic construct, a test with two right answers, is a relation. In a
   functional language it has to be encoded or its freedom lost; in Edoxa it is a predicate with two solutions (section 4).
2. **What an implementation adds is mostly protection.** The constructs take a few lines each. The work lies in finding the
   precision, in never confusing "not yet known" with "false", and in refusing programs whose answer would mean nothing (section 5).
3. **The reference and the fast type should be two types with one test.** `lrt` follows the papers and is slow. `precise` is
   fast enough to be used, and its programs are still written with the test of LRT (section 6).

Two sources should be kept apart from the start. **LRT is the language**: it says what a program with real numbers means. **The way to compute it fast is the method of iRRAM** [@Mueller2001]: compute with
intervals of a fixed precision, and repeat the whole computation with more bits if they do not suffice. We use this method, but no code of iRRAM; the program iRRAM itself appears in this paper only as what we measure against (section 6.1).

Section 7 says what is proved, and what is not. Section 8 compares with iRRAM and Arb, and the integers with GMP and FLINT. Section 9 shows how the real numbers
and the grammar of LRT became a part of the language, and how a program can be asked about a whole interval.

What is described in sections 4 to 6 is implemented and tested, unless the text says otherwise. The proofs of section 7 are checked by machine, except for those of section 7.3, which are
sketches. 

# LRT

## The language

Real PCF [@Escardo1996] extends PCF [@Plotkin1977] with a type for real numbers, understood as intervals that become smaller.
Its conditional is parallel. This is not an accident of the design: in the interval-domain model, addition itself is
inherently parallel [@EscardoHofmannStreicher2004]. LRT gives up the single-valued model instead. It replaces the parallel
conditional by a test that may return more than one value, and stays sequential. Its syntax is
$$\begin{array}{rcl}
t &::=& \mathtt{nat} \mid \mathtt{bool} \mid \mathtt I \mid t \to t\\
P &::=& x \mid n \mid \mathtt{true} \mid \mathtt{false} \mid (+1)(P) \mid (-1)(P) \mid (=0)(P) \mid \mathtt{if}\ P\ \mathtt{then}\ P\ \mathtt{else}\ P\\
  &\mid& \mathrm{cons}_{[a,b]}(P) \mid \mathrm{tail}_{[a,b]}(P) \mid \mathrm{rtest}_{l,r}(P) \mid \lambda x{:}t.P \mid P\,P \mid \mathrm Y P
\end{array}$$
We use the version on $[-1,1]$ of the later papers; the article of 2007 has $[0,1]$ in its examples. $\mathtt I$ is the type of the intervals in $[-1,1]$, and

- $\mathrm{cons}_{[a,b]}$ is the increasing affine map of $[-1,1]$ onto $[a,b]$: it says that the number lies in $[a,b]$, and its argument says where;
- $\mathrm{tail}_{[a,b]}$ is its left inverse, cut off at $-1$ and $1$;
- $\mathrm{rtest}_{l,r}(x)$, for $l<r$, may be true if $x<r$ and false if $x>l$. Between $l$ and $r$ both are allowed. A sharp test $x<r$ need never
  end if $x=r$; this one always ends for a number that converges.

An infinite nesting of `cons` is a real number. For the ground types the model uses the Hoare powerdomain. The main theorem is
computational adequacy: for closed terms of ground type the operational and the denotational meaning agree
[@MarcialRomeroEscardo2007, theorem 5.10]. Since this model yields partial correctness only, the same paper introduces *strong
convergence* (definition 6.5) to prove that programs also deliver. A variant, $\mathrm{LRT}_p$, has been related to the recursive
relations of Brattka [@Brattka1996; @MarcialRomeroMoshier2008].

## Its implementations so far

| Work | Form | What it contributed |
|-----|---|-----|
| Marcial-Romero, Hernández-Servín, Montes-Venegas [-@MarcialRomero2009; -@MarcialRomero2012] | Haskell, lazy lists | a calculator on infinite lists of intervals, with an exponent for the whole line |
| Lucatero, Marcial-Romero, Hernández-Servín [-@Lucatero2012] | FC++ and GMP | faster, with trigonometric functions; more memory |
| Marcial-Romero et al. [-@MarcialRomero2014] | FC++, tail recursion | the number of `cons` is computed from the precision asked for; memory no longer grows out of bounds |
| González-Ruiz, Hernández-Servín, Marcial-Romero [-@GonzalezRuiz2015] | an interpreter | its own lazy evaluation and memory management |

The third of these is the starting point for what follows. For 60 steps of the logistic map it reports 15.7 minutes without tail
recursion, 120 ms with it, and 1.64 ms for iRRAM, on the computer of that time.

# Edoxa in a few words

Edoxa is a compiled, statically typed language in the tradition of λProlog [@MillerNadathur2012], with processes and channels in
the manner of the π-calculus [@Milner1999]. For this paper the following is enough.

- A *predicate* has clauses and may have several solutions. `( C -> P ; Q )` commits to the first solution of `C`. `not G` holds if `G`
  has none.
- A *function*, declared with `func`, is written with equations. `x\ P` is $\lambda x.P$, and goals can be passed as arguments.
- *Failure* means "false" and leads to backtracking. An *error* ends the whole process in which it happens, and another process
  can observe that. This difference turns out to be essential.
- `integer` and `rational` are exact numbers of any size.

# LRT in Edoxa

## The constructs

Most of the grammar of LRT exists in Edoxa already: numbers and truth values, abstraction, application and recursion. The module `lrt` adds
one type and three operations, close to the papers. Later the constructs became a part of the language itself, for the type `creal` and with other names (section 9.3); the idea is the same:

| LRT | Edoxa | |
|---|----|------|
| $\mathtt I$ | `unit` | an interval with rational ends |
| $\mathrm{cons}_{[a,b]}(P)$ | `cons [A, B] P X` | X is the image of what the goal P gives |
| $\mathrm{tail}_{[a,b]}(P)$ | `tail [A, B] X` | a function |
| $\mathrm{rtest}_{l,r}(P)$ | `rtest L R X S` | S is `left` if X < R, `right` if X > L; both may be solutions |

The test is, apart from its checks, a single line. The papers need a powerdomain to model it; here it is an ordinary
predicate with two overlapping cases:

```edoxa
rtest L R (in Lo Hi) S :- ..., ( Hi < R, S = left ; Lo > L, S = right ).
```

The argument of `cons` is a *goal*, not a value. LRT is call by name, and its programs have no base case. The number 1, "in the upper
half of the upper half of ...", is the term $\mathrm Y\,\mathrm{cons}_{[0,1]}$:

```edoxa
type one  unit -> o.
one X :- cons [ratio 0 1, ratio 1 1] one X.

evaluate one (ratio 1 1000)                       -- between (65535/65536) 1
```

## A program

The average $x \oplus y = (x+y)/2$ is the running example of the papers, where it is written as a nest of eight tests around nine recursive
calls. In the library, a helper asks in which of $[-1,0]$, $[-\frac12,\frac12]$ and $[0,1]$ a number lies, and the nine cases become one:

```edoxa
average X Y Z :-
    third_of X I, third_of Y J, S = I + J,
    cons [ratio (S - 4) 4, ratio S 4]
         (average (tail (third I) X) (tail (third J) Y)) Z.
```

The interval has length 1, so each `cons` gives one more bit. For $x=y=\frac14$ the search for *all* solutions follows the different
paths of the tests and finds one and the same interval. This is, in an instance, what the papers prove: many paths, one number.

## More operations, and the whole line

Product, quotient and limit follow the algorithms of Plume's calculator [@Plume1998], which work on signed digits, with intervals in their
place. As in the calculators, a second type covers the whole line: `line` holds $M\cdot2^E$ with $M$ in $[-1,1]$, and has the usual operators. Not implemented on this level are the transcendental
functions, which the calculators in Haskell and FC++ do have.

# What has been improved

Each of the following was a problem met while making the constructs usable. For each we say what is done now. "Improved" refers to the use of LRT as
part of a programming language; the theory of LRT is unchanged.

## The depth is found, not calculated

Marcial-Romero et al. [-@MarcialRomero2014] compute from the precision asked for how many `cons` are to be unfolded. For the average this is easy, since each
`cons` gives one bit. For a longer expression it needs an analysis of each operation, and the authors name the trigonometric functions as open. In Edoxa
nobody has to know the number: `evaluate` allows 16 nested `cons`, and if the interval is too wide, it starts again with 32, 64, and so on up
to 4,096. Then it answers `unknown`. If the cost grows at least linearly with the depth, all runs together cost at most about twice the last one.

## Too little information is not falsehood

In a logic programming language it is tempting to let `rtest` *fail* when the interval is still too wide, and to let backtracking try a greater
depth. This is wrong. `not` and the else-branch of a condition take a failure for "false", so a program could conclude $x \ge r$ from the mere fact that little is known
about $x$. In Edoxa, a test that cannot decide raises an *error*, which no `not` and no condition can catch.

The error must also not end everything. In $(x \oplus y) \oplus z$ the inner number is known to $N$ bits, the outer average uses one with each
step, and no $N$ is enough. LRT says that $\mathrm{cons}_a$ of an undefined term is still in $a$. So `cons` runs its goal as a process of its
own; if that process stops for lack of information, `cons` answers with the interval $a$.

## Equality is refused by the compiler

Equality of real numbers cannot be decided. In a language with unification this is a real danger, since `=` is everywhere and would compare the
representations: two intervals for the same number would count as different. Edoxa now has a declaration for this, usable for any type:

```edoxa
kind precise  type.
incomparable precise.
```

If both sides of an equation certainly have values, the program is refused:

```
p.edoxa:4: error: = cannot tell whether two terms of type precise are equal:
the type is incomparable, and both sides have a value here
```

Where the compiler cannot see it, as in a list membership test, the comparison is an error at run time, and again not a failure. Sorting such numbers
and using them as keys of a map is refused in the same way. The declaration is not tied to real numbers: it also suits fractions that are not reduced, for example.

## Goals that are run again must only compute

A goal that is restarted with more precision runs several times. If it printed, sent a message or read input, it would do so several times. The library
marks such predicates (`repeats approximate.`), and the compiler follows the calls of the goal and refuses it if it can reach an effect:

```
p.edoxa:4: error: approximate runs its goal several times,
so the goal must only compute; it reaches print, which does more than compute
```

Goals that are taken out of data structures or channels, and foreign C code, are not seen by this check.

## Errors in the input of a limit

`limit` takes a sequence of intervals, each of which must lie in the one before. An interval that certainly does not is reported. That the
intervals do not become small cannot be seen; the answer is then `unknown`.

# `precise`: the same test, a faster number

## LRT is the language, the method of iRRAM the engine

All this makes LRT usable, but not fast. Its numbers grow by about one bit per `cons`, and each `cons` starts a process. Three facts led to a second type:
the information in a number is an interval; a whole computation can be repeated; and the test of LRT does not care how the interval was made.

In LRT, $\mathrm{cons}_{[a,b]}(M)$ says that a number lies in $[a,b]$, and that $M$ can say more. A `precise` keeps the interval and drops the program $M$. So the two differ in what happens when too little is known: **LRT continues, `precise` starts again.**

| | LRT | `precise` |
|:-----|:-------|:-------|
| What is known of a number | an interval | an interval |
| $\mathrm{rtest}_{l,r}$ | answers when the interval lies below $r$ or above $l$ | the same |
| If the interval is too wide | the program of the number runs on | the run stops, and all is computed again with more bits |
| A sum | a program of `cons`, `tail` and `rtest` | one operation on two intervals, rounded outwards |

Take $\mathrm{rtest}_{0.6,\,0.66}(\frac13+\frac13)$, in decimal numbers for simplicity. With one digit, $\frac13$ is $0.3\pm0.1$, and the sum lies in $[0.4,0.8]$. That is neither below $0.66$ nor above $0.6$, so the run stops. With two digits, $\frac13$ is $0.33\pm0.01$, and the sum lies in $[0.64,0.68]$. That is above $0.6$, and the
answer is *right*. It is true of the number itself, for every interval on the way holds the exact value.

Starting again is not our idea. It is the method of iRRAM, a C++ library by N. Müller [@Mueller2001]. What comes from where:

| Part | Source |
|:-------|:---------|
| The constructs, the test with two right answers, the meaning of a program | LRT |
| Intervals of a fixed precision, and a new run with more bits | the method of iRRAM |
| The form of the intervals, a middle and an error | balls, as in Arb [@Johansson2017] |
| The program: balls, functions, long integers, choice of the next number of bits | our own (section 8.3) |
| The proofs in Lean | our own (section 7) |

So Edoxa contains no code of iRRAM and does not call it. The same engine computes the constructs of LRT that are now a part of the language (section 9). There one thing has to be added: a new run could answer a test differently, and so a number that is kept remembers its choices (section 9.1).

## The type

A `precise` is a *ball*, $(M \pm R)\cdot 2^E$, with an integer $M$ of a bounded number of bits and a small error $R$. Every operation computes at once and
rounds outwards. `approximate G Eps` runs the goal `G` with 64 bits. If they do not suffice, it stops the run and repeats it with more, up to $2^{20}$ (section 8.3). This is the method of
iRRAM, and balls are the representation of Arb. We claim neither as new.

```edoxa
type orbit  int -> precise -> precise -> o.
orbit N X R :-
    ( N = 0 -> R = X
    ; orbit (N - 1) (4 * X * (1 - X)) R ).

approximate (x\ orbit 60 (43 / 64) x) (ratio 1 1000000)
-- 0.315445...
```

From LRT it takes `rtest`, with the same meaning and the same two solutions, and the rule that lack of information is not falsehood. A
sharp comparison, `below`, exists as well; on equal numbers it ends with `unknown`. Around this there are

- `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$. `exp` and `sin` sum a series after halving the argument, by binary splitting (section 8.3); `log`, `arctan` and $\pi$ correct an unproven first value by one
  proven step;
- `limit F`, for a function with $|F(n)-x| \le 2^{-n}$. The programmer answers for this bound;
- `from_exact`, a bridge from the third type of the library, `exact`. Its numbers are continued fractions, computed on demand by Gosper's arithmetic
  [@Gosper1972; see also @Vuillemin1990], for which a program of Hsin-Hao Yu [@Yu] was the model, with the outward rounding of bounds taken from Edalat and Potts [-@EdalatPotts1997] and the
  expansions of the functions from Jones and Thron [-@JonesThron1980]. Ko [-@Ko1986] proved that the numbers with
  polynomial-time principal convergents are not closed under addition, and conjectured that addition on the continued fractions themselves is not computable in polynomial time either.

The three types compare as follows on the same map, to 7 decimal places (a single run each for `lrt` and `exact`, made with the first version of the integers):

| Steps | `lrt` | `exact` | `precise` |
|---:|---:|---:|---:|
| 4 | 6.6 s | – | – |
| 8 | 48 s | 0.08 s | – |
| 10 | 50 s | – | – |
| 13 | – | 3.1 s | – |
| 15 | – | 13 s | – |
| 60 | – | – | 0.0002 s |
| 1,000 | – | – | 0.0032 s |
| 10,000 | – | – | 0.10 s |

A dash means "not measured here". In `exact` a number that is used twice is computed twice, so its time doubles with each step. The time of `lrt` rises in jumps, as the depth does.

# What is proved

The adequacy theorem of LRT says that the operational and the denotational meaning of a program agree [@MarcialRomeroEscardo2007, theorem 5.10]. No implementation described here performs the reductions of that paper, so the theorem does not simply carry over. Three things can be
asked instead: whether the answers of the language are right and complete, whether the arithmetic below it is right, and what can be said of the older module `lrt`. The first two have proofs checked by Lean (sections 7.1 and 7.2), for models. The third is a draft (section 7.3).

## The language, checked by machine

The language is LRT as section 9.3 amends it: PCF with rational numbers, $\mathrm{cons}$, $\mathrm{tail}$ and $\mathrm{rtest}$, and in addition operations as constants, $\mathtt{let}$, and $\mathrm{limit}$. A program is evaluated in an environment and at an *address*, its path through the evaluation. A function $\sigma$ gives the answer of each test at its address: these are the remembered choices.
A variable of a $\lambda$ is computed at a new address wherever it is used, a variable of a $\mathtt{let}$ always at that of its $\mathtt{let}$. So the two ways of passing a number differ in nothing but the address.

Write $M\Downarrow_\varepsilon J$ if $M$, asked for within $\varepsilon$, may answer with the interval $J$, for given $\sigma$. With $h=(b-a)/2$ and $m=(a+b)/2$, and with $\mathrm{cut}$ for cutting off at $-1$ and $1$, the rules for numbers are these:
$$\begin{array}{ll}
q\Downarrow_\varepsilon[q,q] & \\
\mathrm{cons}_{[a,b]}(M)\Downarrow_\varepsilon[a,b] & \text{if } b-a\le\varepsilon;\ M \text{ is not run}\\
\mathrm{cons}_{[a,b]}(M)\Downarrow_\varepsilon h\,\mathrm{cut}(J)+m & \text{if } M\Downarrow_\delta J \text{ and the result is no wider than } \varepsilon\\
\mathrm{tail}_{[a,b]}(M)\Downarrow_\varepsilon \mathrm{cut}\bigl((J-m)/h\bigr) & \text{if } M\Downarrow_\delta J \text{ and the result is no wider than } \varepsilon\\
f(M,N)\Downarrow_\varepsilon H & \text{if } M\Downarrow_\delta I,\ N\Downarrow_{\delta'}J,\ f(I,J)\subseteq H,\ H \text{ no wider than } \varepsilon\\
\mathrm{limit}(M)\Downarrow_\varepsilon J\pm2^{-n} & \text{if } M\,n\Downarrow_\delta J \text{ and } \delta+2\cdot2^{-n}\le\varepsilon
\end{array}$$
An answer that was more exact than asked for may be used again. The test $\mathrm{rtest}_{l,r}(M)$ is true if $M\Downarrow_\delta J$ for some $\delta$ with $J$ below $r$, and $\sigma$ says true; it is false if $J$ is above $l$, and $\sigma$ says false. The rest is PCF, call by name. All of this holds over any ordered field.

**Soundness** (`Lrt.lean`). Suppose numbers can be given to a program and its parts so that all constructs mean what they should.

- If $M\Downarrow_\varepsilon J$, the number of $M$ is in $J$, and $J$ is no wider than $\varepsilon$.
- If a test $\mathrm{rtest}_{l,r}(M)$ is true, the number of $M$ is below $r$; if it is false, above $l$.

For $\mathrm{limit}$, the supposition contains the bound for which the programmer answers. Not every program has such numbers: $\mathrm Y(\lambda x.\,x+1)$ has none.

**Coherence** (`Lrt.lean`). For programs without $\mathrm{limit}$ nothing has to be supposed.

- Any finitely many answers of one program, however exactly each was asked for, have a number in common. If the field is complete, as $\mathbb R$ is, one number lies in all answers; and if there is an answer for each $\varepsilon>0$, only one.
- Truth values and natural numbers depend on $\sigma$ alone, not on how exactly any number was asked for. (This holds with $\mathrm{limit}$ too.)
- $\mathtt{let}\ x=M\ \mathtt{in}\ x-x$ never excludes 0, whatever $M$ is; with $\lambda$ in place of $\mathtt{let}$ there are an $M$ and a $\sigma$ for which the answer is $[1,1]$.

**Completeness** (`LrtComplete.lean`). Here strong convergence has to be defined for this model. In LRT, $M$ converges strongly if every strategy brings it to intervals as narrow as one likes [@MarcialRomeroEscardo2007, definition 6.5]. We let $M$ run as LRT does: nothing is asked for, there is no $\varepsilon$, and every part is run that can be run. Call $\sigma$ *honest* if it never insists on an answer that is not seen to be right while the other one is. These are the choices that a strategy can make, and $M$ *converges strongly* if for every honest $\sigma$ and every $\varepsilon>0$ an interval no wider than $\varepsilon$ becomes known. Then:

- $M$ converges strongly if and only if for every honest $\sigma$ and every $\varepsilon>0$ there is an answer. For given $\sigma$, the answers within $\varepsilon$ are exactly the intervals that become known and are no wider than $\varepsilon$: asking loses nothing and invents nothing.
- There are honest $\sigma$, one for each preference among right answers. So a program that converges strongly has *one* set of choices with an answer for every $\varepsilon$: a remembered choice never has to be taken back because more is asked for.
- A test $\mathrm{rtest}_{l,r}$ ends once its number is known more narrowly than $r-l$, whichever interval was found. $\mathrm{cons}$ and $\mathrm{tail}$ of a convergent number converge, and so do, without $\mathrm{limit}$, continuous operations, among them sum and product.
- One good strategy is not enough: there is a program with answers for one honest $\sigma$ that does not converge strongly.

**The proof corrected a rule.** We first let $\mathrm{tail}_{[a,b]}(M)$ ask $M$ for a fixed precision, $\delta=h\,\varepsilon$, which is always enough. But let $\Omega$ be a term that never ends. Then $\mathrm{tail}_{[0,1]}(\mathrm{cons}_{[-1,-1/2]}(\Omega))$ is $-1$ in LRT, since all of $[-1,-\frac12]$ is cut off, and $\Omega$ never gives another bit. With that rule there is no answer for $\varepsilon<1$. Now it counts how narrow the result is, not how narrow $M$ is. The library had the old rule, and its `rtail` ran for ever on this program. Now it asks bit by bit where an `rcons` may have no more to give, and answers $-1$.

**A rule that saves time** (`LrtTails.lean`). If $[c,d]\subseteq[-1,1]$ and $c<d$, then $\mathrm{tail}_{[c,d]}(\mathrm{tail}_{[a,b]}(M))$ is $\mathrm{tail}_K(M)$, where $K$ is that part of $[a,b]$ that $[c,d]$ is of $[-1,1]$, and the one asks $M$ for no more than the two. So the library keeps a chain of them as one node.

**Conservativity** (`LrtOld.lean`). A *plain* program is one of LRT: it has no rational numbers, operations, $\mathtt{let}$ or $\mathrm{limit}$. For these LRT has its own rules, small steps on terms with substitution, and each test may answer anew. Write $M\to^*N$ for them. For every closed plain program $M$:

- $M\to^*\mathtt{true}$ if and only if $M$ gives $\mathtt{true}$ in the amended language for some $\sigma$; and so for $\mathtt{false}$ and the natural numbers.
- If $M\to^*\mathrm{cons}_{[a,b]}(N)$, there is a $\sigma$ for which $M$, asked for within $b-a$, has an answer inside $[a,b]$.
- If $M\Downarrow_\varepsilon J$ for some $\sigma$, then for every $\delta>0$ there is a $\mathrm{cons}_{[a,b]}(N)$ with $M\to^*\mathrm{cons}_{[a,b]}(N)$ and $[a,b]\subseteq J\pm\delta$.

So the new constructs add something and change nothing. That choices are remembered makes no difference here: without $\mathtt{let}$, no address is met twice in a run. The $\delta$ cannot be left out. $\mathrm{tail}_{[0,1]}(\mathrm{cons}_{[-1,0]}(N))$ is $\mathrm Y\,\mathrm{cons}_{[-1,0]}$ in LRT, which comes as near to $-1$ as one likes and never says $[-1,-1]$; our rule says it at once. For the way back from the amended language to LRT we assume that $2^{-n}$ becomes as small as one likes in the field.

One of LRT's rules has to be supplied. If $[a,b]$ and $[c,d]$ overlap and neither contains the other, $\mathrm{tail}_{[a,b]}(\mathrm{cons}_{[c,d]}(N))$ becomes a $\mathrm{cons}$ of a $\mathrm{tail}$, both made from the common part. The lists of rules in [@MarcialRomero2009; @MarcialRomero2012; @MarcialRomero2014] do not contain this case, but the program printed in the first of them does, as does Real PCF [@Escardo1996]. Without it, $\mathrm{tail}_{[0,1]}(M)$ says nothing if $M$ is 0 and its intervals always lie on both sides of 0. The theorems are for LRT with this rule.

**What is not proved.**

- *An answer exists; that is not to say that every order of asking finds it.* If a part does not converge, whoever asks it for more than it can give waits for ever.
- Anything about LRT's powerdomain. For plain programs of ground type, conservativity together with the adequacy theorem of LRT [@MarcialRomeroEscardo2007, theorem 5.10] says that the values are the same, provided that its rules are those above; this last step is not in Lean. For the new constructs the powerdomain semantics has yet to be written down.
- That LRT's strong convergence, defined by strategies for small steps, is the same as ours, defined by honest $\sigma$.
- That the library follows these rules. It knows a test by its place in the run of a goal and not by an address. Random programs are compared with exact fractions instead (section 9.3).

How much do the proofs depend on the exact form of the rules? Thirty-seven deliberate mistakes in the rules and definitions each broke a proof.

## The operations of `precise`, checked by machine

For `precise`, soundness is proved in Lean 4 [@Lean4] (`proofs/EdoxaProofs/Ball.lean`, `Loop.lean`, `Graph.lean`, `Exp.lean`, `Quick.lean`, `Log.lean`, `QuickLog.lean`, `Trig.lean`, `QuickTrig.lean`, `Arctan.lean`, `QuickArctan.lean`, `PrecisePi.lean` and `Gosper.lean`). Let $\lBrack (m,r,e) \rBrack$ be the numbers between $(m-r)2^e$ and $(m+r)2^e$. For any number of bits $p$:

- *Operations.* If $x\in\lBrack a \rBrack$, $y\in\lBrack b \rBrack$, and the operation $\circ\in\{+,-,\cdot,/\}$ on $a$ and $b$ gives a ball $c$, then $x\circ y\in\lBrack c \rBrack$; for the quotient also $y\neq0$. The same holds for rounding, for $-x$, $|x|$, $\min(x,y)$ and $\max(x,y)$.
- *Square root.* If $x\in\lBrack a \rBrack$, $y\ge0$, $y^2=x$, and `sqrt` of $a$ gives a ball, then $y$ is in it. If $x<0$ and the ball reaches above 0, the result holds 0, which is what the library promises for numbers that are not known to be negative.
- *Comparisons.* If `below` says true, then $x<y$, and if it says false, $y\le x$. If `rtest` with the bounds $a$ and $b$ gives the answer left, then $x<b$, and if right, $a<x$; and one of the two is given unless the run stops.
- *Expressions.* If an expression built from these operations is evaluated to a ball, no divisor in it was 0, and its value is in the ball. The proof is an induction over the expression.
- *Limit.* If $|F(n)-x|\le2^{-n}$ for all $n\ge0$, and each ball computed for $F(n)$ holds $F(n)$, then the ball of `limit F` holds $x$, whichever $n$ was used in the end.
- *The loop.* Suppose that each run of a goal $G$ that ends finds a ball which holds some number for which $G$ is true. If `approximate` answers `between Lo Hi`, then such a number lies between $Lo$ and $Hi$, and $Hi-Lo\le Eps$. **In this theorem the result of the trial run (section 8.3) is an arbitrary number**, so it cannot make an answer wrong.
- *The end of the loop.* If each run ends, so does `approximate`, with an interval, with `unknown`, or with an error: every run has more bits than the one before, until $2^{20}$ are exceeded. The proof shows that whenever the interval is too wide, the estimate asks for at least one bit more.

- *The exponential function.* Let $e$ be a function with $e(x+y)=e(x)e(y)$ whose values for $|x|\le1$ are the limits of $1+x+\dots+x^n/n!$. If $x\in\lBrack a \rBrack$ and `exp` of $a$ gives a ball, then $e(x)$ is in it. The proof covers the whole algorithm: the halving of the argument, its pieces of growing length, the number of terms, their sum by binary splitting (section 8.3), and the squarings. For up to 112 bits the runtime computes with whole numbers and tables, and that is proved as well (the sine and the cosine likewise): the error of $\mathrm e^t$ is below 13 units of $2^{-126}$, where the ball has 20, and no number on the way needs more than 128 bits. The exponential goes on to 244 bits in the same way, with 256 binary digits (the error of $\mathrm e^t$ is below 49 units of $2^{-254}$, where the ball has 56), and so do the sine and the cosine, for whose series of ten terms with changing signs one theorem serves for any length. The tables need no trust, since the kernel of Lean computes every number of them again with the slower algorithm, which is proved.
- *The logarithm.* If $x\in\lBrack a \rBrack$ and `log` of $a$ gives a ball, then $x>0$ and $\log x$ is in it. With $z=x/\mathrm e^y$ and $u=(z-1)/(z+1)$, $\log x$ is $y+2u$, wrong by at most $|u|^3$ if $|u|\le\frac12$. Nothing is assumed of the first value $y$. For up to 112 bits the first value comes from whole numbers of 64 bits and a table, and one correction with the proved exponential follows. Here too nothing is assumed of it: if it is too far off, the test of its error fails and the longer way is taken. The proof derives $1+x\le\mathrm e^x$ from the series and needs that every number is below some power of 2.
- *Sine and cosine.* Let $s$ and $c$ be functions with the formulas for sums, $s$ odd, $c$ even, $c(0)=1$, where $s(x)$ for $0<x\le1$ is the limit of $x-x^3/3!+\dots$. If $x\in\lBrack a \rBrack$ and `sin` or `cos` of $a$ gives a ball, then $s(x)$ or $c(x)$ is in it. Here too the proof covers the whole algorithm for many bits: the halving of the angle, its pieces, the series, the cosine as the root of $1-s^2$, and the doublings. It derives that an angle which is off by $d\le1$ changes both values by at most $d$; $\pi$ is not needed. For up to 112 bits quarter turns are taken away, but even there nothing is assumed of $\pi$. The kernel only shows that the number in the table for $\frac\pi2$ has a sine within $2^{-150}$ of 1 and a cosine within $2^{-150}$ of 0; the formulas for sums do the rest, for up to $2^{20}$ quarter turns.
- *Arc tangent.* Let $a(x)$ be a number with $s(a(x))=x\,c(a(x))$, $c(a(x))>0$ and $|a(x)|\le\frac85$, as $\arctan x$ is, for $\pi/2<\frac85$. If $x$ is in a ball for which `arctan` gives a ball, then $a(x)$ is in that. From any $y$, the library computes $u=(x\,c(y)-s(y))/(c(y)+x\,s(y))$, and $a(x)$ is $y+u$, wrong by at most $|u|^3$. Nothing is assumed of $y$, because the library tests that $|y|<3$ and that the divisor is above 0. The proof needs neither a derivative nor $\pi$: the formulas for sums and a few halvings of the angle suffice.
- *The number $\pi$.* Let $p$ be a number with $s(p)=0$, $c(p)<0$ and $3\le p\le4$; there is at most one. If `precise_pi` gives a ball, $p$ is in it. From any $y$ the library computes $u=-s(y)/c(y)$, and $p$ is $y+u$, wrong by at most $|u|^3$, by the same lemma as for the arc tangent. It tests that $0<y<7$ and $c(y)<0$.
- *Continued fractions.* A number of the type `exact` is a machine that gives one step after the other. Call it right for $x$ if each step says something true about $x$ and the rest is right for what remains, for ever. If two machines are right for $x$ and $y$, those that Gosper's arithmetic makes of them are right for $x+y$, $x-y$, $x\,y$ and, if $y\neq0$, $x/y$. The machines of rationals and of square roots of rationals are right. If a machine is right for $x$ and `from_exact` gives a ball, $x$ is in it, whatever the limit on the number of steps. The proof writes a value as a pair $(n,d)$ up to a common factor, with $d=0$ for infinity, and so has no special case for it.
- *Numbers that are kept* (section 9.1). Each node of a graph keeps balls from earlier runs. Whatever any number of processes have looked up, computed, stored and emptied so far, in any order and stopped at any point, every ball that a run with $p>0$ bits has for a node holds the number of this node, and nothing below the node was divided by 0. **What a trial run stores is an arbitrary ball in this theorem.** So the interval that a request answers holds the number.
- *Tests inside of such numbers* (section 8.3, `Tests.lean`). All runs of a goal that come to an end give the same number, though the tests that a first ball decides are not written down, and it is a number which the goal gives with right answers.

The numbers $x,y$ are those of any ordered field, so the real numbers are included without being constructed (an expression may ask only for roots that exist in the field, which is no condition there), and the proofs need nothing beyond the core library of Lean and its standard axioms.

The theorems speak of a model, a program of about 500 lines that follows the C++ code step by step, and for `min`, `max`, `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$ the library, where they are written in Edoxa; for up to 4,500 bits the runtime has the functions a second time, in C++ (section 8.3), and `exp`, `sin` and `cos` with up to 4,500 bits and `log` and `arctan` with up to 244 have models of that program. Two gaps lie between the two. First, the model could differ from the code. So it is run against the runtime: 229,500 results for random balls, long and short, exact and wide, are equal to the last bit, and so are the 31,960 cases among
them in which the operation stops. `limit` and `approximate` are compared on 2,050 computations made up for the purpose, which stop below some number of bits, get narrower at different speeds, and have trial runs that say anything. Nine deliberate mistakes in a copy of the model of the operations, such as a missing product of the two errors, each broke a proof and were each found by the
comparison. For the loop, mistakes that only change how many bits are tried break no proof, as it should be, and are found by the comparison alone. It missed two of them at first, until the made-up computations were chosen better. For continued fractions, 6,250 answers for random expressions of rationals, square roots and $\pi$ are compared; fifteen deliberate mistakes in the model each broke the proof, and were each found by the comparison, three of them because it did not come to an end. The rules for the slots of a node are compared on 5,000 random sequences of 40 steps; four deliberate mistakes in the C++ code were each found. This is a test and not a proof, and it takes the arithmetic on long integers for granted, which is tested against GMP. Second, the model has integers without a limit, while the
runtime keeps exponents in 64 bits.

**The second gap hid an error.** The runtime added exponents without looking for an overflow. For $1/(2^{2^{63}}+\frac13)$ it answered `3.000 +- 0.008`, without a message. No test had come near such numbers. Now a ball whose exponent lies beyond $2^{62}-2^{40}$ in absolute value stops the program with a message, and it is proved that with this
limit no sum of exponents in these operations overflows.

The functions `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$ add exponents, places and numbers of terms themselves. In Edoxa an overflow is an error with a message, not a wrong number, unless a program is compiled so that whole numbers wrap around. It did happen: $\sin x$ stopped with "integer overflow" for $x$ near $2^{-3\cdot2^{60}}$. Now `sin` and `arctan` of a number near 0 are $x\pm|x|^3$, and `cos` is $1\pm x^2$, as soon as this is exact enough, and so the general algorithm never sees a tiny number. With this it is proved (`proofs/EdoxaProofs/Fits.lean`) that none of these sums overflows, for up to $2^{20}$ bits and every exponent that a ball may have. The proof follows the recursions step by step: the number of terms, the splitting of the sums, the growing pieces, and the shrinking numbers of bits. The version in C++ has the same sums and relies on this proof, for there an overflow would not be noticed. The proof speaks of the sums as we have read them from the program; that none was forgotten is not proved.

Of `exp`, mistakes in the inner steps are often too small to show in the result; so its product over the pieces is compared by itself, too. Six deliberate mistakes in the model of `exp` each broke the proof, and were each found by the comparison. For the way with few bits $\mathrm e^t$, $\sin t$ and $\cos t$ are compared before they are rounded, and the tables digit by digit; it was also tested against Arb, with 65 million exponentials and 36 million pairs of sine and cosine and 13 million logarithms and 15 million arc tangents, none of them outside of its ball. For `sin` and `cos`, whose pieces are compared by themselves as well, ten deliberate mistakes each broke the proof. The comparison found eight of them; the other two leave out the tiny error from cutting off the angle, which the rounding hides. So only the proof shows that this error must be counted. For `arctan` ten deliberate mistakes broke the proof, and the comparison found all but two: to leave out the test of $y$ or that of the divisor changes no result, since the first guess is good in practice. The same holds for $\pi$: six unsafe mistakes broke the proof, four of them, in the tests of $y$, without a change of any result.

So all functions of `precise` are proved, on the assumption that the functions exist with the properties named. For `from_exact` it is not proved that the continued fractions which the library uses for $\mathrm e$, $\pi$, `arctan`, `log` and `exp` in the type `exact` have these values; this is taken from the literature. Nor is it proved that a machine ever gives a step that says something; if it does not, `from_exact` stops at its limit, and no ball is given. For numbers that are kept, the correctness of the functions is an assumption of the theorem, as is that loading and storing a slot are atomic. That a goal only computes, and so means the same in each run, is an assumption of the theorem on the loop; the compiler checks it (section 5). For the series, section 8.3 has a proof of the bound on paper. The rest is tested against independent computations with more digits, which is evidence and not a proof.

## The budget of `lrt`: a draft

The older module `lrt` runs a program with a budget and starts again. Here we have only a draft of a statement, for programs in which numbers are passed as goals, that is, by name. Write $M \Downarrow_N v$ if the evaluation of $M$ with $N$ nested `cons` can give $v$. Call $M$
*budgeted* if for each $N$ all evaluations with budget $N$ end.

- **Soundness.** If $M \Downarrow_N v$, then $v \in \lBrack M \rBrack$. No condition is needed. So an answer `between Lo Hi` is always one that LRT allows.
- **Completeness.** If $M$ is budgeted, every approximation of a value of $M$ is reached with some $N$. The proof should go through theorem 5.10 of Marcial-Romero and Escardó [-@MarcialRomeroEscardo2007].
- **`evaluate`** follows one path only. For it to succeed at every precision, $M$ must also be strongly convergent, and there must be no largest budget.

**These three are proof sketches, not proofs, and none of them is checked by machine.** The weakest is the third.

The condition in the second is not an artefact. Let
$$M = \mathtt{if}\ \mathrm{rtest}_{0,1/2}(\mathrm{cons}_{[-1,-1/2]}\,\Omega)\ \mathtt{then}\ \mathsf{one}\ \mathtt{else}\ \mathsf{one}.$$
In LRT the test is true at once, since $-\frac12<\frac12$, and $M$ converges to 1. `lrt` runs $\Omega$ inside of the `cons` first, and gave no answer within 25 s. In the language of section 7.1 there is no budget, and no such condition: $\mathrm{cons}_{[-1,-1/2]}\,\Omega$ answers with $[-1,-\frac12]$ if it is asked for within $\frac12$, and $\Omega$ is not run.

The programs of `lrt` pass numbers *by value*, which is faster. Soundness should still hold. For completeness we only have a conjecture. The
LRT paper itself leaves call by value open, since there are no canonical forms for partial real numbers. Sharing by $\mathtt{let}$ is another way out: a number is computed once, and still only when it is asked for.

# Measurements

`precise` and `creal` use the method of iRRAM, but none of its code (section 6.1). So the comparison with iRRAM does not set one method against another. It asks what it costs to offer this method through the constructs of LRT, in a logic programming language, compared with an established implementation in C++. Where Edoxa is faster, that is due to
the program described in section 8.3, and not to LRT; a number given bit by bit, by `cons`, remains slow.

**Set-up.** Apple M3 Max, macOS 27.4. iRRAM from the branch `iRRAM-2014_01-maintenance` (commit b87335b), built with GMP 6.3.0 [@GMP] and MPFR 4.2.2 [@Fousse2007]; its own seven tests pass. It uses its default settings, with a precision that grows by a factor of 1.25. Arb as part of FLINT 3.6.0, in a loop that doubles the precision from 64 bits. The time is taken inside of each program, without its start, and the programs run in turn.

## `precise`, iRRAM and Arb

The logistic map is computed to an error of $10^{-6}$ and the constants to the given number of decimal places.

| Task | Size | `precise` | iRRAM | Arb | `precise` / iRRAM |
|:---|---:|---:|---:|---:|---:|
| Logistic map, steps | 60 | 0.210 | 0.069 | 0.034 | 3.0 |
|  | 1,000 | 3.16 | 1.23 | 1.59 | 2.6 |
|  | 3,000 | 13.6 | 10.4 | 17.4 | 1.3 |
|  | 10,000 | 101 | 153 | 381 | 0.7 |
| $\sqrt2$, places | 50 | 0.051 | 0.066 | 0.028 | 0.8 |
|  | 1,000 | 0.073 | 0.117 | 0.036 | 0.6 |
|  | 10,000 | 0.273 | 0.249 | 0.185 | 1.1 |
| $\mathrm e$ | 50 | 0.083 | 0.359 | 0.030 | 0.2 |
|  | 1,000 | 0.229 | 1.39 | 0.109 | 0.2 |
|  | 10,000 | 1.58 | 38.4 | 2.15 | 0.04 |
| $\log 2$ | 50 | 0.224 | 0.364 | 0.020 | 0.6 |
|  | 1,000 | 0.674 | 1.27 | 0.024 | 0.5 |
|  | 10,000 | 5.32 | 29.0 | 3.44 | 0.2 |
| $\sin 1$ | 50 | 0.115 | 0.114 | 0.029 | 1.0 |
|  | 1,000 | 0.270 | 0.488 | 0.204 | 0.6 |
|  | 10,000 | 1.70 | 15.5 | 15.6 | 0.1 |
| $\arctan\frac13$ | 50 | 0.310 | 0.088 | 0.033 | 3.5 |
|  | 1,000 | 0.876 | 0.449 | 0.203 | 2.0 |
|  | 10,000 | 7.08 | 20.9 | 14.5 | 0.3 |
| $\pi$ | 50 | 0.173 | 0.096 | 0.016 | 1.8 |
|  | 1,000 | 0.802 | 0.289 | 0.017 | 2.8 |
|  | 10,000 | 7.05 | 4.26 | 1.98 | 1.7 |

: Times in milliseconds on 2026-12-29 (median of 5 processes).

`precise` is faster than iRRAM on $\mathrm e$ and $\log2$ at every length, and with 10,000 places or steps everywhere but on $\pi$ and, slightly, on $\sqrt2$. It is slower with few steps of the logistic map, on $\pi$, and on $\arctan\frac13$ up to 1,000 places. With 100,000 places the factor is 1.6 for $\sqrt2$, 1.1 for $\pi$, and at most 0.1 for the others. Arb is the fastest of the three up to 1,000 places, but leaves the choice of the precision to its caller.

## The type `creal` on classic algorithms

A program in Edoxa would use `creal` (section 9.1), whose numbers can be kept, passed on and asked again. Here it runs against iRRAM on twelve classic algorithms, and the integers below it, the type `integer`, run against GMP on eight. FLINT [@FLINT] takes part in both, with Arb for the real numbers [@Johansson2017] and its type `fmpz` for the integers. The programs do the same steps, but for the comparisons named below, and all their answers agree to the places asked for.

**The algorithms with real numbers.** *Ackermann 2* and *3* are $A(2,x)$ and $A(3,x)$ for a real number $x$, where $x=0$ is found by a test between $\frac14$ and $\frac34$. The *harmonic sum* is $1+\frac12+\dots+\frac1n$. *Nested roots* are $\sqrt{n+\sqrt{(n-1)+\cdots}}$. *Sorting* merges $n$ square roots, with `rtest` as its comparison; the programs for iRRAM and Arb use `<`, which is allowed, since no two are equal. *Simpson* integrates $\mathrm e^{-x^2}$ from 0 to 1 with $2n$ pieces. The *logistic map* is that of the introduction. *Muller* is $x_{k+1}=108-(815-1500/x_{k-1})/x_k$ from $4$ and $\frac{17}4$, a recurrence of the kind that J.-M. Muller devised and Kahan discusses [@Kahan2005]: the limit is 5, but with floating-point numbers of any fixed length it is 100, for an error grows by a factor of about 20, or 4.3 bits, with each step. *Hilbert matrix* solves $Hx=(1,\dots,1)$ by elimination. *Newton* computes $\sqrt2$, *Gauss and Legendre* $\pi$ by the arithmetic-geometric mean [@Brent1976; @Salamin1976], and *Functions* is $\exp(\sin\sqrt2)+\log(1+\arctan\sqrt3)$. Where the size is not a number of places, 20 places are asked for, 5 for Ackermann's function.

Arb does not find the precision itself. Our program starts with 64 bits and doubles them until the error is small enough, or a comparison is decided. Whoever knows the number of bits before calls it once and needs less time. The memory that FLINT sets up when it is first used takes 0.07 ms and is not counted, and neither is the start of iRRAM.

```{=latex}
\begin{figure}[htbp]
\centering
\begin{tikzpicture}
\begin{groupplot}[group style={group size=1 by 2, vertical sep=1.8cm}, race plot]
\nextgroupplot[xmin=0.1, xmax=10, ymin=0.4, ymax=12.6, y dir=reverse, height=7.44cm,
  ytick={1,...,12}, yticklabels={{Ackermann 2},{Ackermann 3},{Harmonic sum},{Nested roots},{Sorting},{Simpson},{Logistic map},{Muller},{Hilbert matrix},{Newton},{Gauss and Legendre},{Functions}}, xlabel={time of \texttt{creal} / time of iRRAM}]
\draw[thick, black!60] (axis cs:1,0.4) -- (axis cs:1,12.6);
\draw[black!30, line width=1.2pt] (axis cs:0.798,1) -- (axis cs:1.069,1);
\draw[black!30, line width=1.2pt] (axis cs:0.790,2) -- (axis cs:1.167,2);
\draw[black!30, line width=1.2pt] (axis cs:0.814,3) -- (axis cs:0.883,3);
\draw[black!30, line width=1.2pt] (axis cs:0.717,4) -- (axis cs:0.806,4);
\draw[black!30, line width=1.2pt] (axis cs:0.258,5) -- (axis cs:0.818,5);
\draw[black!30, line width=1.2pt] (axis cs:0.117,6) -- (axis cs:0.169,6);
\draw[black!30, line width=1.2pt] (axis cs:0.423,7) -- (axis cs:0.890,7);
\draw[black!30, line width=1.2pt] (axis cs:0.851,8) -- (axis cs:1.129,8);
\draw[black!30, line width=1.2pt] (axis cs:0.412,9) -- (axis cs:0.790,9);
\draw[black!30, line width=1.2pt] (axis cs:0.672,10) -- (axis cs:1.002,10);
\draw[black!30, line width=1.2pt] (axis cs:0.626,11) -- (axis cs:1.120,11);
\draw[black!30, line width=1.2pt] (axis cs:0.163,12) -- (axis cs:0.216,12);
\addplot[small size] coordinates {(1.069,1) (1.167,2) (0.814,3) (0.717,4) (0.818,5) (0.169,6) (0.890,7) (1.129,8) (0.412,9) (0.727,10) (0.626,11) (0.191,12)};
\addplot[middle size] coordinates {(1.000,1) (1.061,2) (0.880,3) (0.774,4) (0.739,5) (0.125,6) (0.583,7) (1.028,8) (0.718,9) (0.672,10) (0.828,11) (0.163,12)};
\addplot[large size] coordinates {(0.798,1) (0.790,2) (0.883,3) (0.806,4) (0.258,5) (0.117,6) (0.423,7) (0.851,8) (0.790,9) (1.002,10) (1.120,11) (0.216,12)};
\nextgroupplot[xmin=0.1, xmax=10, ymin=0.4, ymax=8.6, y dir=reverse, height=5.36cm,
  ytick={1,...,8}, yticklabels={{Ackermann 3},{Ackermann 4},{Logistic map},{Factorial},{Fibonacci},{Machin},{Lucas and Lehmer},{Euclid}}, xlabel={time of \texttt{integer} / time of GMP}]
\draw[thick, black!60] (axis cs:1,0.4) -- (axis cs:1,8.6);
\draw[black!30, line width=1.2pt] (axis cs:0.213,1) -- (axis cs:0.347,1);
\draw[black!30, line width=1.2pt] (axis cs:0.333,2) -- (axis cs:1.382,2);
\draw[black!30, line width=1.2pt] (axis cs:0.606,3) -- (axis cs:1.400,3);
\draw[black!30, line width=1.2pt] (axis cs:1.926,4) -- (axis cs:2.941,4);
\draw[black!30, line width=1.2pt] (axis cs:1.450,5) -- (axis cs:3.795,5);
\draw[black!30, line width=1.2pt] (axis cs:1.312,6) -- (axis cs:2.125,6);
\draw[black!30, line width=1.2pt] (axis cs:1.085,7) -- (axis cs:1.917,7);
\draw[black!30, line width=1.2pt] (axis cs:0.769,8) -- (axis cs:1.335,8);
\addplot[small size] coordinates {(0.213,1) (0.333,2) (1.400,3) (2.000,4) (2.467,5) (1.312,6) (1.917,7) (0.769,8)};
\addlegendentry{small size}
\addplot[middle size] coordinates {(0.226,1) (1.382,2) (0.722,3) (2.941,4) (3.795,5) (2.125,6) (1.426,7) (1.286,8)};
\addlegendentry{middle size}
\addplot[large size] coordinates {(0.347,1) (0.606,3) (1.926,4) (1.450,5) (1.722,6) (1.085,7) (1.335,8)};
\addlegendentry{large size}
\end{groupplot}
\end{tikzpicture}
\caption{The time of Edoxa divided by that of iRRAM (above) and of GMP (below), on a logarithmic scale. FLINT is only in the tables. Left of the line Edoxa is faster. The three sizes of each problem are those of the two tables, from the smallest to the largest; Ackermann 4 has only two.}
\label{fig:race}
\end{figure}
```

| Task | Size | `creal` | iRRAM | FLINT | / iRRAM | / FLINT |
|:---|---:|---:|---:|---:|---:|---:|
| Ackermann 2, argument | 20 | 0.031 | 0.029 | 0.058 | 1.1 | 0.53 |
|  | 40 | 0.039 | 0.039 | 0.103 | 1.0 | 0.38 |
|  | 80 | 0.079 | 0.099 | 0.291 | 0.80 | 0.27 |
| Ackermann 3, argument | 2 | 0.028 | 0.024 | 0.049 | 1.2 | 0.57 |
|  | 3 | 0.035 | 0.033 | 0.081 | 1.1 | 0.43 |
|  | 4 | 0.064 | 0.081 | 0.220 | 0.79 | 0.29 |
| Harmonic sum, terms | 1,000 | 0.158 | 0.194 | 0.115 | 0.81 | 1.4 |
|  | 10,000 | 1.06 | 1.20 | 0.785 | 0.88 | 1.3 |
|  | 100,000 | 10.0 | 11.4 | 7.28 | 0.88 | 1.4 |
| Nested roots, roots | 100 | 0.091 | 0.127 | 0.060 | 0.72 | 1.5 |
|  | 1,000 | 0.335 | 0.433 | 0.187 | 0.77 | 1.8 |
|  | 10,000 | 2.82 | 3.50 | 1.44 | 0.81 | 2.0 |
| Sorting, numbers | 100 | 0.162 | 0.198 | 0.227 | 0.82 | 0.71 |
|  | 1,000 | 1.26 | 1.71 | 2.20 | 0.74 | 0.57 |
|  | 10,000 | 15.1 | 58.6 | 27.7 | 0.26 | 0.54 |
| Simpson, double pieces | 10 | 0.086 | 0.508 | 0.064 | 0.17 | 1.3 |
|  | 100 | 0.174 | 1.39 | 0.139 | 0.12 | 1.3 |
|  | 1,000 | 1.17 | 10.0 | 0.915 | 0.12 | 1.3 |
| Logistic map, steps | 100 | 0.130 | 0.146 | 0.078 | 0.89 | 1.7 |
|  | 1,000 | 0.768 | 1.32 | 2.32 | 0.58 | 0.33 |
|  | 10,000 | 66.2 | 157 | 383 | 0.42 | 0.17 |
| Muller, steps | 100 | 0.298 | 0.264 | 0.100 | 1.1 | 3.0 |
|  | 1,000 | 5.75 | 5.59 | 8.05 | 1.0 | 0.71 |
|  | 10,000 | 1,133 | 1,331 | 1,675 | 0.85 | 0.68 |
| Hilbert matrix, rows | 10 | 0.063 | 0.153 | 0.127 | 0.41 | 0.50 |
|  | 20 | 0.640 | 0.891 | 0.723 | 0.72 | 0.89 |
|  | 40 | 10.9 | 13.8 | 7.50 | 0.79 | 1.5 |
| Newton, places | 50 | 0.064 | 0.088 | 0.046 | 0.73 | 1.4 |
|  | 1,000 | 0.133 | 0.198 | 0.086 | 0.67 | 1.5 |
|  | 10,000 | 1.78 | 1.78 | 2.72 | 1.0 | 0.65 |
| Gauss and Legendre, places | 50 | 0.082 | 0.131 | 0.056 | 0.63 | 1.5 |
|  | 1,000 | 0.212 | 0.256 | 0.152 | 0.83 | 1.4 |
|  | 10,000 | 3.19 | 2.85 | 5.41 | 1.1 | 0.59 |
| Functions, places | 50 | 0.081 | 0.424 | 0.071 | 0.19 | 1.1 |
|  | 1,000 | 0.328 | 2.01 | 0.303 | 0.16 | 1.1 |
|  | 10,000 | 16.2 | 75.3 | 60.9 | 0.22 | 0.27 |

: Real numbers. Times in milliseconds, without the start of the programs, on an Apple M3 Max on 2026-12-31: the median of 7 processes, the three programs in turn. The last two columns are the time of `creal` divided by that of iRRAM and of FLINT.

**Against iRRAM** (Figure \ref{fig:race}) `creal` is faster in 28 of the 36 cases. The factor lies between 0.12 and 1.2, with a geometric mean of 0.60.

- *Very short runs* are where iRRAM leads: by up to 1.2 for the first two sizes of Ackermann's function, by 1.1 for 100 steps of Muller's recurrence. They take 20 to 40 microseconds, most of which goes into memory that a process touches for the first time. With 10,000 calls Ackermann's function goes to `creal` (0.80 and 0.79). Its numbers are small whole ones, which are made only once, and the compiler decides a test between constant bounds by their address (section 8.3); this does not carry over to other numbers. The harmonic sum goes to `creal` (0.81 to 0.88): most steps of a long sum add a small number to one that has all its digits, and for this one shift and one addition of machine words are enough. So do the nested roots and sorting (0.72 to 0.82, and 0.26 for 10,000 numbers).
- *Simpson's rule*, which computes up to 2,001 exponentials with few places, goes to `creal` by a factor of 6 to 8 (section 8.3).
- *Loops with long numbers* are even or better: 0.89, 0.58 and 0.42 for 100, 1,000 and 10,000 steps of the logistic map, 0.85 for 10,000 of Muller's recurrence, 0.79 for a Hilbert matrix with 40 rows. Here a run computes on the words of the balls themselves, in the memory of the balls that are no longer needed, and a trial run, which only finds the number of bits, takes 64 bits for each number and a floating-point number for its error.
- *Functions go to `creal`*: 0.19, 0.16 and 0.22 for 50, 1,000 and 10,000 places. The last is binary splitting, the others have tables (section 8.3). Newton's method and the arithmetic-geometric mean, which are products, quotients and roots of long numbers, are about even.

**Against Arb** `creal` is faster in 18 of the 36 cases, and the geometric mean is 0.83, but the factors lie further apart, between 0.17 and 3.0.

- *Arb leads with few places.* It changes a number in place, and 64 or 128 bits are enough for the harmonic sum (1.3 to 1.4), the nested roots (1.5 to 2.0) and the short runs of most others.
- *With the functions it leads by little*: 1.1 for 50 and for 1,000 places, and 1.3 for Simpson's rule. Up to about 1,300 places they have a way of their own (section 8.3); before that was built, 1,000 places took 3.8 times as long as in Arb.
- *`creal` leads where many bits are needed*: 0.33 and 0.17 for 1,000 and 10,000 steps of the logistic map, 0.71 and 0.68 for Muller's recurrence, 0.27 for the functions with 10,000 places. A part of this is the search for the precision: Arb computes all again with twice the bits, up to twice as many as are needed, while the trial run of `creal` finds about the right number.
- *`creal` leads where tests decide*: 0.27 to 0.57 for Ackermann's function, 0.54 to 0.71 for sorting. The first ball of a number answers most of them, and what has been computed for a number is kept.

The graph costs memory. At its peak the process of `creal` held 34 MB for 100,000 terms of the harmonic sum, 42 for sorting 10,000 numbers, 14 for 10,000 steps of Muller's recurrence and 10 for as many of the logistic map; that of iRRAM held 2, 9, 3 and 2. Part of it is garbage, for the collector starts after 32 MB. A million terms take 207 MB, of which about 80 are nodes.

**The algorithms with whole numbers.** *Ackermann 3* is the naive recursion for $A(3,n)$. *Ackermann 4* starts from $A(2,k)=2k+3$ and reaches $A(4,2)$, a number of 19,729 digits. The *logistic map* is an exact fraction, whose length doubles with each step. *Factorial* multiplies by one factor after the other, *Fibonacci* adds $n$ times. *Machin* is his formula for $\pi$ in fixed point. *Lucas and Lehmer* is their test of $2^n-1$, and *Euclid* his algorithm for $3^n$ and $2^{3n/2}$.

| Task | Size | `integer` | GMP | FLINT | / GMP | / FLINT |
|:---|---:|---:|---:|---:|---:|---:|
| Ackermann 3, argument | 5 | 0.185 | 0.868 | 0.187 | 0.21 | 1.0 |
|  | 7 | 3.19 | 14.1 | 3.25 | 0.23 | 1.0 |
|  | 9 | 80.3 | 232 | 54.0 | 0.35 | 1.5 |
| Ackermann 4, argument | 1 | 0.002 | 0.006 | 0.001 | 0.33 | 2.0 |
|  | 2 | 13.8 | 9.96 | 10.0 | 1.4 | 1.4 |
| Logistic map, steps | 10 | 0.021 | 0.015 | 0.010 | 1.4 | 2.1 |
|  | 16 | 0.392 | 0.543 | 0.527 | 0.72 | 0.74 |
|  | 20 | 7.80 | 12.9 | 8.39 | 0.61 | 0.93 |
| Factorial, factors | 100 | 0.010 | 0.005 | 0.003 | 2.0 | 3.3 |
|  | 1,000 | 0.100 | 0.034 | 0.034 | 2.9 | 2.9 |
|  | 10,000 | 5.59 | 2.90 | 2.92 | 1.9 | 1.9 |
| Fibonacci, sums | 1,000 | 0.037 | 0.015 | 0.011 | 2.5 | 3.4 |
|  | 10,000 | 0.702 | 0.185 | 0.179 | 3.8 | 3.9 |
|  | 100,000 | 22.9 | 15.8 | 15.9 | 1.5 | 1.4 |
| Machin, places | 100 | 0.021 | 0.016 | 0.012 | 1.3 | 1.8 |
|  | 1,000 | 0.340 | 0.160 | 0.160 | 2.1 | 2.1 |
|  | 10,000 | 24.9 | 14.4 | 14.5 | 1.7 | 1.7 |
| Lucas and Lehmer, bits | 500 | 0.161 | 0.084 | 0.076 | 1.9 | 2.1 |
|  | 2,000 | 2.73 | 1.91 | 1.92 | 1.4 | 1.4 |
|  | 8,000 | 74.6 | 68.8 | 66.9 | 1.1 | 1.1 |
| Euclid, power | 100 | 0.010 | 0.013 | 0.006 | 0.77 | 1.7 |
|  | 1,000 | 0.054 | 0.042 | 0.037 | 1.3 | 1.5 |
|  | 10,000 | 1.17 | 0.875 | 0.889 | 1.3 | 1.3 |

: Whole numbers, measured as in the table before.

GMP is faster in 16 of the 23 cases, and the geometric mean is 1.1. `integer` wins where numbers stay short, since one of up to 64 bits needs no memory of its own (Ackermann 3, 0.21 to 0.35), and where long numbers are multiplied (logistic map, 0.61 for 20 steps). It loses most, by a factor of up to 3.8, with numbers of a few hundred to a few thousand bits, as in the factorial and Fibonacci's numbers. The programs for GMP change such a number in place, while in Edoxa each result is a new number. There is one exception: the compiler sees that $2R$ in $2R+3$ is used only once, and the sum takes its place. With longer numbers the arithmetic counts more than the new numbers, and the factor falls to between 1.3 and 1.9 (Ackermann 4, the factorial, Fibonacci's numbers and Euclid's algorithm in their longest runs).

FLINT is faster in 19 of the 23 cases, and the geometric mean is 1.7. Its numbers of up to 62 bits need no memory of their own either, so the lead of `integer` in Ackermann 3 is gone (1.0 to 1.5). What is left is the logistic map, where long numbers are multiplied (0.74 and 0.93). With numbers of more than 62 bits FLINT takes as long as GMP, on which it is built.

What is left to gain in `creal` lies in the nodes of long loops, in time and in memory; not in the arithmetic of long numbers.

## What makes it fast

The first version of `precise` was 2 to 725 times slower than iRRAM. What follows closed the gap. Each step was measured by itself; those tables are in the history of the repository.

**Integers.** The runtime has its own arithmetic for `integer`, without a dependency: limbs of 64 bits; products by the schoolbook method, those of Karatsuba and of Toom and Cook in the sequence of Bodrato [-@Bodrato2007], and by a transform for long numbers; division by halves after Burnikel and Ziegler [-@BurnikelZiegler1998] and, for long quotients, by Newton's method [@BrentZimmermann2010]; Zimmermann's square root [-@Zimmermann1999]; Lehmer's method for the greatest common divisor [@Lehmer1938], with Stein's binary one [@Stein1967] at the end. The innermost loops are in assembly for ARM64 and x86-64. The code agrees with GMP on several hundred thousand rounds of random and of deliberately awkward numbers. Products and quotients of long numbers take about as long as in GMP.

**The transform** is a number theoretic one [@Pollard1971], modulo three primes just below $2^{50}$, and computes with doubles, an idea of the library FLINT [@FLINT]. Nothing is rounded in the result: fused multiply-add gives the error of a product exactly, and a remainder is exact as long as no number reaches $2^{53}$. That none does is proved in Lean (`proofs/EdoxaProofs/Doubles.lean`), from what the processor promises. One step is still a hypothesis there, the algebra of the transform. For the division by Newton's method it is proved that quotient and remainder are exact (`proofs/EdoxaProofs/Newton.lean`), for a model with all that the program cuts off.

**Balls.** Each operation on balls is one function of the runtime. A computation with up to 120 bits, which is enough for 20 places after 100,000 steps, uses machine numbers and gives the same balls to the last bit, so the proofs of section 7.2 hold for it as well. A quotient has only as many bits as its less exact operand is good for, and 34 more; the proof holds for any number of them.

**Series.** `exp`, `sin` and `cos` sum their series by *binary splitting* [@BrentZimmermann2010, section 4.9]; `log`, `arctan` and $\pi$ correct a first value with them. The reduced argument is cut into pieces $r = h/2^b$, each about three times as long as all before it. The first pieces are short numbers, the later ones are small and need few terms, and $\mathrm e^{x}$ is the product of the $\mathrm e^{r}$. For each piece the sum is computed exactly, as one fraction $T/(2^{bN}Q)$, by joining the two halves of the sum; so nearly all products are of integers of equal length, where fast multiplication pays. This is why the functions with many places are much faster than in iRRAM.

**Functions with few places.** With up to 4,500 bits the steps of these functions take longer in Edoxa than the arithmetic, so the runtime has a second version of them in C++, which gives the same balls to the last bit. With 20 places a logarithm takes 13 µs instead of 82, and an arc tangent 22 instead of 128.

With up to 112 bits even this is too much: dozens of numbers of one or two limbs, each a ball with its own rounding. They have a third way, with 128 binary digits behind the point. With $x = k\log 2 + i/32 + j/1024 + u$ and $0\le u<2^{-10}$, $\mathrm e^{i/32}$ and $\mathrm e^{j/1024}$ stand in tables, and 11 terms of the series give $\mathrm e^u$. Nothing is rounded to a ball on the way, and all errors are counted once, at the end. For sine and cosine, the nearest multiple of $\frac{\pi}{2}$ is taken away, there are tables for both, and $\cos u$ is $1-2\sin^2\frac u2$, so that one series is enough. For the logarithm, a first value $y$ with about 50 correct bits is found with 64-bit numbers; with $d=x\mathrm e^{-y}-1$, $\log x$ is $y+d-\frac{d^2}2$ up to the error that is counted. The arc tangent is found in the same way: the point $(a,b)$ with $\frac ba=x$ is turned back by a first value $y$, and the quotient of its new coordinates is added to $y$. Nothing is assumed of $y$ here either. By itself an exponential takes 40 ns, a logarithm 57, sine and cosine together 35, and an arc tangent 87; Arb takes 121 for the last. In a sum of numbers of the type `creal` with 20 places an exponential takes 0.5 µs instead of 4.8, a logarithm 0.7 instead of 12, a sine 0.6 instead of 10, and an arc tangent 0.7 instead of 21. The same is done once more with 256 binary digits (for the logarithm and the arc tangent, one step with 128 digits makes the first value good enough), which serves up to 244 bits, or about 60 places: with 50 places an exponential takes 0.9 µs in such a sum instead of 5.3, a logarithm 1.1 instead of 8, a sine 1.2 instead of 10, and an arc tangent 1.1 instead of 15. These balls are not those of the library, so there is a second proof (section 7.2).

The exponential function, sine and cosine go on in this way up to 4,500 bits, some 1,300 places, with as many limbs as the precision asks for and a third table, for $l/32768$. The series, now with up to 160 terms, is summed in groups: only the powers up to $u^m$ and one product for each group are long products, and a term that is still to be multiplied by a high power of $u$ is computed with fewer limbs. Sine and cosine need two series, but they share the powers: with $v=u^2$, $\frac{\sin u}u$ is a series in $v$, $d=\frac2u\sin\frac u2$ is the same series in $\frac v4$, and $\cos u=1-\frac12vd^2$. So the proof needs the series of the sine alone. It holds for any number of limbs and of terms. With 1,000 places an exponential takes 21 µs, before 73, and a sine 38, before 140; Arb takes 14 and 21. The logarithm and the arc tangent, which correct their first values with these functions, take 38 and 62 instead of 103 and 190.

**The bound.** Let $W$ be the number of bits, $|r| < 2^{-q}$ with $q \ge 0$, and let $N$ be such that $qN + \sum_{k\le N}\lfloor\log_2 k\rfloor \ge W$. Then $|r|^N/N! < 2^{-W}$, and since $|r|<1$ and $N \ge 1$ the terms left out are together at most
$$\frac{|r|^N}{N!}\sum_{j\ge1}\Big(\frac{|r|}{N+1}\Big)^{j} = \frac{|r|^N}{N!}\cdot\frac{|r|}{N+1-|r|} < 2^{-W}.$$
For the sine of $r$, divided by $r$, the terms alternate and decrease, so the rest is below the first one left out. The digits of the argument after the last piece are worth $\theta < 2^{-W}$; they change $\mathrm e^x$ by a factor $1 \pm 2^{1-W}$ at most, and
sine and cosine by at most $\theta$. All these bounds are added to the ball. The other steps are operations on balls, which keep account of themselves.

**The number of bits.** A run that ends with too wide an interval says how much is missing. If the ball was less than $2^w$ wide with $P$ bits, and must be less than $2^{w-k}$, the next run has $P+k$ bits and a few to spare. For most computations this suffices: 64 bits, and then one run that is just long enough. If a third run is needed, it goes by what the second has gained, since a bit more does not always halve the width: $\sqrt{x-x}$ gains one bit for two.

A run that stops on the way has no width. Then the same computation runs once more with 64 bits, in a *trial* where the error may grow larger than the number. A ball $m \pm r$ is then no longer a statement about a number, but the errors still grow about as they do in a run with enough bits, if they are added to first order only: for a product $|x|r_y+|y|r_x$, without $r_xr_y$. The width at the end says how many bits to try. A trial gives up at everything that depends on the numbers themselves, such as `rtest` and `exp`. It can also be misled: Muller's recurrence goes to 100 with meaningless numbers, and there errors shrink. So each run of a graph notes how far it came, and two that stopped tell how many bits a step costs, and how many the rest takes.

All these are only proposals. The theorem on the loop (section 7.2) holds for arbitrary ones.

**Tests and constants.** As long as numerator and denominator are short, the operations on two fractions give a fraction, and no graph. A short fraction that meets another number stands in the node of the operation, so a sum of fractions has one node of 80 bytes for each step. Each number made by the four operations, `min`, `max`, `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$ has a *first ball* of 64 bits (unless an argument is very large or little is known of it), computed when the number is made. `rtest` asks it first, and only if it does not decide does a run begin. As the condition of an `if` with constant bounds, a test on a small whole number is one comparison in compiled code: these numbers are made once, side by side, so the address says which one it is, and whether it is below the upper bound. Section 9.1 says that the first run which decides a test settles what it offers. For a test that the first ball decides, this is not needed.

**Why such answers need not be written down.** The first ball depends only on how the number is made, not on the bits of a run or on what other processes have found, so each run gets the same answer from it. In Lean it is proved for a model (`proofs/EdoxaProofs/Tests.lean`) that all runs of a goal that come to an end give the same number, in whatever order several processes run it, and that it is a number which the goal gives with right answers. It is also proved that the first balls hold their numbers. A counterexample, proved too, shows the limit: a ball left by an earlier request may *not* be used in this way, or one goal gives two numbers. That a goal depends on nothing but the answers of its tests is assumed; the compiler checks that it only computes.

**The price of the proof of $\pi$.** The error bound of the arithmetic-geometric mean needs elliptic integrals, which are out of reach for our proofs. So $\pi$ is computed as the arc tangent is, by one sine and cosine, from a constant or from the same function with a third of the bits. This takes about twice as long. The mean remains as a test, and agrees to 500 places.

## Against earlier LRT

On 60 steps, `precise` takes 0.2 ms here, where the tail-recursive LRT of 2014 reports 120 ms. The computers are more than twelve years apart and the method is another one, so this is no measure of progress in LRT. The ratio to iRRAM on the same computer is more telling: 73 there and 3 here.

# LRT as a part of the language

The real numbers began as four library modules. Today the exact type `creal` and the grammar of LRT are a part of Edoxa: a program uses them without naming a module.

**The grammar of LRT.** Its constructs are called `rcons`, `rtail`, `rtest` and `rlimit`, with r for *real*, since `tail` and `limit` are common names in programs. So nothing had to be reserved, and programs written before keep their meaning. The compiler reads the argument of `rcons` by name, as LRT does, takes `rtest` as a condition, and refuses wrong intervals. Section 9.3 gives the grammar and its meaning.

**Two declarations.** `incomparable` is part of the language and `repeats` part of the compiler. They could not have been written as a library, and they are what makes a real number behave like one: it
cannot be compared by accident, and cannot be computed with effects.

**What else was built for it**, in this order:

1. *The integers*, as described in section 8.3. The alternative was to use GMP. It would bring a dependency under the LGPL into a runtime that builds without it.
2. *The operations of a ball in the runtime.* The precision is still a clause that is looked up in each operation. To make it a field of the process would save about 5% on short numbers, so we left it.
3. *Literals.* `precise 4 * X * (precise 1 - X)` can now be written `4 * X * (1 - X)`. Where the type `precise` is expected, the compiler reads `4` as an exact integer, and `0.1` as $1/10$ and not as the nearest floating-point number. The module says so with `literals precise, decimal.`, which names the two functions that make such numbers, and any module can do the same for a type of its own. The rule for overloading is simple: a literal is an `int` or a `real` wherever that reading is possible, so programs that were right before keep their meaning.
4. *Printing.* `print` shows the answer of `approximate` as `1.41421356 +- 5e-9`: a number and an error of one digit at its last place, rounded up, so that the interval lies inside of what is shown. Digits that are certain one by one would not do, since the numbers just below and just above 1 have none in common. An exact answer is shown without an error, as `5` or `3/8`.

**What the module `lrt` is still for.** It is the *reference implementation*: slow, close to the grammar of the papers [@Lucatero2012], and usable to test the fast one.

## Numbers that can be kept

A `precise` is a ball with a fixed number of bits and has no meaning outside of `approximate`. So $\sqrt2$ could not be made in one place, put into a list, and asked for 50 digits in another. The type `creal` can: `X = sqrt (creal 2) + exp (creal 1)` computes nothing, and `digits X 50` does.

Such a number is a graph of operations. A node that is used twice must be computed once, or the logistic map would take time $2^n$. So each node has a slot for the ball that was found last, with its number of bits, and a second one for trial runs, whose balls prove nothing. A request puts the nodes into an order in which operands come first and runs through them with more and more bits, as `approximate` does. Afterwards
only the numbers that were asked for keep their ball.

This is an old idea, as in the numbers of Boehm and others (section 10). What it adds here is the trial run with its own slots, processes that share a number safely, and the proof (section 7.2). The price is memory for each operation, as long as the number is kept; a long loop can be made one node with `number G`. The constructs of LRT in the language work on these numbers, so they too are computed on demand and remembered.

A goal inside of such a number may use `rtest`, and then several numbers are right answers. The first version made these choices anew in each run, so that one and the same number was $1.73205$ when asked for 5 digits, and $1.41421\ldots$ when asked for 40. The proof did not
show this, for it assumes that a node has one value. Now the first run that decides a test settles which answers it offers, and every later run offers the same ones.

## When to stop

We would call the type native in earnest when the logistic map is within a small factor of iRRAM, and when the soundness statement has a complete proof. With a factor of 0.7 to 3 the first condition is met. The second is met for the four operations, `min`, `max`, `sqrt`, the comparisons, `limit` and the loop of `approximate` (section 7), for the graphs of `creal`, for `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$, and for `from_exact` of numbers made from rationals and square roots. What is left are the gaps named in section 7.2, above all that a model is compared with the code, and not proved equal to it.

## A language in which the two meet

LRT and the fast numbers have become one language. A prototype of the evaluation came first; since then the constructs, and the memory for choices, have become part of the library and then of the language; soundness, coherence and completeness are proved in Lean for a model (section 7.1), and we have not yet searched the literature for each of the four changes.

**The grammar.** With rational numbers $q,a,b,l,r$, $-1\le a\le b\le1$ (for `tail`, $a<b$) and $l<r$:
$$\begin{array}{rcll}
t &::=& \mathtt{nat} \mid \mathtt{bool} \mid \mathtt{real} \mid t \to t & \text{new: } \mathtt{real} \text{ for } \mathtt I\\[4pt]
P &::=& x \mid \lambda x{:}t.P \mid P\,P \mid \mathrm Y P & \text{as in PCF}\\
  &\mid& n \mid \mathtt{true} \mid \mathtt{false} \mid (+1)(P) \mid (-1)(P) \mid (=0)(P) & \text{as in PCF}\\
  &\mid& \mathtt{if}\ P\ \mathtt{then}\ P\ \mathtt{else}\ P & \text{as in PCF}\\
  &\mid& \mathrm{cons}_{[a,b]}(P) \mid \mathrm{tail}_{[a,b]}(P) \mid \mathrm{rtest}_{l,r}(P) & \text{as in LRT}\\[4pt]
  &\mid& q & \text{new: a rational number}\\
  &\mid& f(P,\dots,P) & \text{new: an operation}\\
  &\mid& \mathtt{let}\ x=P\ \mathtt{in}\ P & \text{new: } x \text{ is one number}\\
  &\mid& \mathrm{limit}(P) & \text{new}\\[4pt]
f &::=& + \mid - \mid \times \mid / \mid \min \mid \max \mid \mathrm{abs} \mid \mathrm{sqrt}\\
  &\mid& \exp \mid \log \mid \sin \mid \cos \mid \arctan \mid \pi
\end{array}$$

The constructs that work on real numbers have the types
$$\begin{array}{ll}
\mathrm{cons}_{[a,b]},\ \mathrm{tail}_{[a,b]} : \mathtt{real}\to\mathtt{real}, & \mathrm{rtest}_{l,r} : \mathtt{real}\to\mathtt{bool},\\
f : \mathtt{real}\to\dots\to\mathtt{real}\to\mathtt{real}, & \mathrm{limit} : (\mathtt{nat}\to\mathtt{real})\to\mathtt{real},
\end{array}$$
and in $\mathtt{let}\ x=M\ \mathtt{in}\ N$, $M$ and $x$ have the type `real` and $N$ any type. Since `real` is the whole line, $\mathrm{cons}$ first cuts its argument to $[-1,1]$. So $\mathrm{cons}_{[a,b]}(M)$ is in $[a,b]$ whatever $M$ is. For $\mathrm{limit}(M)$ the programmer answers for $|M\,n-x|\le2^{-n}$.

In Edoxa all this can be written without new syntax: `let` is `X = ...`, and $2z^2-1$ is `tail [ratio 0 1, ratio 1 1] (Z * Z)` in the prototype. In the language itself the constructs are called `rcons`, `rtail`, `rtest` and `rlimit`, with r for *real*, since `tail` and `limit` are common names.

**What changes in the meaning.**

1. *Operations are constants.* Each $f$ comes with a function $F$ on intervals, where $x\in J$ implies $f(x)\in F(J)$. In LRT a product is a program that gains a bit with each step.
2. *The number of bits is part of the evaluation.* Instead of small steps there is $M\Downarrow_nJ$: $M$ is in $J$, and $J$ is no wider than $2^{-n}$. Each rule says how many bits it asks of its parts. If $b-a\le2^{-n}$, then $\mathrm{cons}_{[a,b]}(M)\Downarrow_n[a,b]$, and $M$ is not run; else, with $h=(b-a)/2$, $M$ is asked for $n+\log_2h$ bits. The test asks for $0,1,2,\dots$ bits, and never for more than it needs.
3. *Sharing, with remembered choices.* LRT is call by name. A variable that is used twice is computed twice, and with a test in it, it may be two different numbers. After `let` it is one. A computation may be repeated with more bits, but its tests keep their answers: **the choices are remembered, not the precision.** This is sound, since the answer of a test says something true about a number that does not change either.
4. *`limit`* asks $M\,(n+1)$ for $n+1$ bits. An endless nesting of `cons` is a special case.

**What is proved** of this language, soundness, coherence and completeness, is in section 7.1.

**The prototype** is a module of 145 lines in Edoxa (`dokumentation/prototypes/native_lrt`). The counterexample $M$ of section 7.3, to which `lrt` gave no answer within 25 s, is decided at once. Of 240 random programs of LRT, each asked for 6 and for 24 bits, all 480 answers held the exact rational number. For the logistic map in the form $z\mapsto2z^2-1$, to 20 bits:

| Steps | `lrt` | product as a program of LRT | product as a constant | `creal` alone |
|---:|---:|---:|---:|---:|
| 1 | 83 ms | 16 ms | 4 ms | – |
| 10 | 5.5 s | 2.0 s | 4 ms | 4 ms |
| 1,000 | – | – | 51 ms | 10 ms |
| 3,000 | – | – | 165 ms | 24 ms |

: Times of whole programs (best of up to three runs). A dash means "not measured".

Demand and memory alone make LRT about three to six times faster. Only the operations as constants bring it near to `creal`.

**In the library.** The four constructs now work on `creal` itself, under the names `rcons`, `rtail`, `rtest` and `rlimit`, and mix with its operations. Of 640 more random programs, now with the operations mixed in, each asked for 6, 30 and 12 bits, all 1,920 answers held the exact number. The map with its product as a constant, to 40 bits, takes 10 ms for 1,000 steps (`creal` alone: 10 ms), 27 ms for 3,000 (29 ms) and 177 ms for 10,000 (111 ms); with the product as a program of LRT, 10 steps to 20 bits take 3.4 s. The programs of the papers, `average`, `product`, `quotient` and `limit`, run on it with nothing changed but the names of the constructs: 384 random programs made of them, one inside of the other, gave 1,152 answers that all held the exact
number, and each of the 22 paths that the tests of four examples allow led to the right one. For a single such program the gain over `lrt` is small: a factor of 1.5 to 2 at 40 bits. The practical difficulty was to ask for *no bit too many*: a program that calls itself in the goal of an `rcons`
may have an answer for $n$ bits and none for $n+1$. So `rtest` asks for 1, 2, 3, ... bits, and a constant that loses precision asks its operands for more only after it has delivered less than was wanted. Completeness (section 7.1) says that an answer exists,
not that this way of asking finds it. It goes by whole bits: an interval a hair wider than $2^{-n}$, below which nothing more comes, may be overlooked.

**In the language.** A library cannot do everything. LRT passes arguments by name, and Edoxa by value, so in the library the argument of `rcons` has to be written as a goal. Since then the compiler knows the constructs, and no module has to be named:

```edoxa
func one  creal.
one = rcons [0, 1] one.

func average  creal -> creal -> creal.
average X Y = rcons [(I + J - 4) / 4, (I + J) / 4]
                    (average (rtail (third I) X) (rtail (third J) Y)) :-
    I = third_of X, J = third_of Y.
func third_of  creal -> rational.
third_of X = ( if rtest (~ 1 / 2) 0 X then 0
               else ( if rtest 0 (1 / 2) X then 1 else 2 ) ).
func third  rational -> list rational.
third I = [(I - 2) / 2, I / 2].
```

Three things are done by the compiler. It reads $M$ in `rcons [a, b] M` as an expression and makes the goal of it that runs later. It takes `rtest l r M` as a condition. And it refuses intervals and bounds that are written out and wrong, such as `rcons [0.5, 0.25] M`, which the grammar above excludes. The names are not keywords: a program that declares `rtest` for something else keeps its own, and one that uses none of them does not load the real numbers.

One difference to LRT remains. Only `rcons` delays its argument. A function whose argument never ends does not end either, even if it ignores the argument; in LRT it would.

## Numbers given by a test

So far a number comes from operations, from a limit, or digit by digit. The root of an equation needs an algorithm of its own each time. In Marshall a number is given by a Dedekind cut, two predicates that say what lies below and what above it [@Marshall; @BauerTaylor2009]:

```text
-- Marshall: the square root of a
cut x  left (x < 0 \/ x * x < a)  right (x > 0 /\ x * x > a)
```

Each predicate holds or runs on, and none says "no". So an evaluation has to attend to both, and that is the parallelism which LRT was made to avoid. But LRT has a test that always ends. So we ask for *one* test in place of two predicates: for given $P<Q$ it says that $x<Q$ or that $x>P$, and where both are right, either.

```prolog
-- the square root of 2, and x = cos x
cut [ratio 0 1, ratio 2 1] (p\ q\ s\ rtest (p * p) (q * q) (creal 2) s) X
inverse [ratio 0 1, ratio 1 1] (x\ x - cos x) (creal 0) X
```

This is `rtest` for a number that is not there yet: a number is known if it can be tested.

**It needs no new construct.** For a number in $[-1,1]$ and a test $s$, with $m=\frac38$:
$$\begin{array}{rl}
\mathrm{cut}(s)\;=&\mathtt{if}\ s\,(-\tfrac14)\,(\tfrac14)\\
&\mathtt{then}\ \mathrm{cons}_{[-1,1/4]}\bigl(\mathrm{cut}(\lambda P.\lambda Q.\,s\,(\tfrac58P-m)\,(\tfrac58Q-m))\bigr)\\
&\mathtt{else}\ \mathrm{cons}_{[-1/4,1]}\bigl(\mathrm{cut}(\lambda P.\lambda Q.\,s\,(\tfrac58P+m)\,(\tfrac58Q+m))\bigr)
\end{array}$$
Each step keeps $\frac58$ of the interval. The choices of the tests are remembered as all others are, so $\mathrm{cut}(s)$ is one number.

A test between two *real* bounds $u\ne v$ is a program too: $\mathrm{rtest}_{1/4,3/4}\bigl((x-u)/(v-u)\bigr)$. With it, the inverse of a function $f$ that always rises, or always falls, is the cut whose test for $P<Q$ is this one, applied to $y$ with the bounds $f(P)$ and $f(Q)$. No derivative is needed.

**Proved in Lean** (`LrtCut.lean`), from the rules of section 7.1, for programs without `limit` and for every honest $\sigma$:

- If $s$ always ends and is right about $x\in[-1,1]$, $\mathrm{cut}(s)$ is $x$: there is an answer for every $\varepsilon>0$, and all answers hold $x$.
- The test with real bounds $u\ne v$ ends, and is right.
- If a program computes $f$, rising or falling on $[-1,1]$, and another one $f(x)$ for an $x$ in there, the inverse program gives $x$. As an example, the cube root of $\frac18$ is found by tests alone.

Two things are assumed here of the ordered field: that $(\frac58)^n$ becomes as small as one likes, as in $\mathbb Q$ and $\mathbb R$, and that the $x$ exists.

**Speed.** One test gains only $\log_2\frac85\approx0.7$ bits. `inverse` in the library therefore guesses, by quadratic interval refinement [@Abbott2014]: the straight line through the ends proposes an interval $2^k$ times narrower, and two tests decide whether $x$ is in it. If so, $k$ is doubled, else halved. The guess proves nothing, the tests do. So a bad guess costs time and never a wrong digit.

| Places | $\sqrt[3]2$, plain cut | $\sqrt[3]2$, `inverse` | $\exp(\frac13\log2)$ | $x=\cos x$, plain cut | $x=\cos x$, `inverse` |
|---:|---:|---:|---:|---:|---:|
| 40 | 34 | 4 | 5 | 55 | 7 |
| 160 | 622 | 5 | 5 | 836 | 12 |
| 1,000 | – | 6 | 6 | – | 23 |
| 3,000 | – | 8 | 8 | – | 64 |

: Times of whole programs in ms (Apple M3 Max; best of 5, for $\exp(\frac13\log2)$ best of 3). A dash means "not measured".

**What is not caught.** The caller answers for the test, and for $f$. If $f$ rises and falls, the result is some number of the interval. If $y$ is not between the values of $f$ at the ends, there is an error, unless it lies outside by less than $\frac1{1024}$ of their distance: whether it is *exactly* at an end cannot be decided. The proof is about the plain program above, not about the guesses of the library.

## What holds of a whole interval

So far a program is asked about one number. Often the question is about all numbers from $A$ to $B$: does the arm of a robot keep clear of an obstacle on its *whole* way? Testing many points does not answer this. LRT offers a way, since its programs compute with intervals. Let $x$ be a number of which only $x\in[A,B]$ is known, and run $F\,x$. If the answer is an interval $J$, then $F\,x\in J$ for every $x\in[A,B]$, and one run has proved something about all of them.

**The question has to be redundant too.** Whether $F\,x>D$ for all $x\in[A,B]$ cannot be decided, for the same reason as $x>0$. So we ask, for a $T>0$:
$$\mathrm{above}_{D,T}(F)=\begin{cases}\mathtt{everywhere} & \text{may come if } F\,x>D \text{ for all } x\in[A,B],\\ \mathtt{except\_at}\ t & \text{may come if } t\in[A,B] \text{ and } F\,t<D+T.\end{cases}$$
If the least value of $F$ lies between $D$ and $D+T$, both may come. This is $\mathrm{rtest}_{D,D+T}$ applied to the least value of $F$, which does not have to be known. Decisions up to a $\delta$ have been studied for formulas over the real numbers in general [@GaoAvigadClarke2012].

```prolog
above_on [0, 1] (t\ 3 * cos t - 2 * t) (~ 1 / 2) (1 / 1000) E  -- everywhere
below_on [0, 1] (x\ x * (1 - x)) (249 / 1000) (1 / 10000) E
                                       -- except_at (479/1024)
```

**The search.** $F$ is run on $[A,B]$. If that shows $F\,x>D$, this piece is done. If it shows $F\,x<D+T$, one of its numbers is the answer. Else the piece is cut in two. $F$ is an ordinary program, and nothing in it has to be changed; only its argument is new. Plain intervals are too wide near a least value. So each number $y$ in the run has a *slope* as well [@KrawczykNeumaier1985]: an interval $S$ with $y(x)-y(m)\in S\,(x-m)$ for all $x$ of the piece, where $m$ is its middle. Unlike derivatives, slopes exist for `abs`, `min` and `max`.

**One answer is not enough.** With a test in $F$, the reasoning above fails, and we fell for it. Take
$$F\,x=\mathtt{if}\ \mathrm{rtest}_{0,1/10}(x)\ \mathtt{then}\ {-1}\ \mathtt{else}\ 1.$$
On $[\frac1{20},\frac15]$ it is certain that $x>0$, so `false` is a right answer for the whole piece, and with it $F\,x=1$. Yet for $x=\frac1{20}$ the answer `true` is right as well, and then $F\,x=-1$. Our first version, which had passed all its tests, said `everywhere` for $F\,x>0$.

The model of LRT explains why. It uses the Hoare powerdomain, in which more knowledge never takes an answer away, but may *add* one. A run on a piece therefore shows what $F\,x$ *may* be, and `everywhere` is a claim about all that it may be. So an answer may be left out only if it is wrong for every $x$ of the piece; else $F$ is run with both. Conversely, a value below $D+T$ counts only if the answers that lead to it are right at the place that is named.

The mistake was found by the attempt to prove the program right. In a test made afterwards with 120 random functions that test their argument, 9 answers were wrong; with the repair none was.

**Proved in Lean** (`Box.lean`), for a model of the search, with any number of bits and any number of arguments:

- If the answer is `everywhere`, then $F\,x$ has a value for each $x$ of the piece, and all its values, whichever right answers its tests get, are above $D$.
- If it is `except_at t`, then $t$ lies in the piece, and some right answers give a value of $F\,t$ below $D+T$.
- Each rule for intervals and slopes holds. No mean value theorem is used: an ordered field such as $\mathbb Q$ has none, and each function has an argument of its own.

Assumed are that the ends are rounded outwards, that the function values at single places are right, and that $F$ takes no root of a negative number. The arithmetic on the ends is tested, not proved.

**The search ends.** This is proved as well (`BoxEnds.lean`), for real numbers. Call the question *settled* at $x$ if all values of $F\,x$ are above $D$, or a right one is not; here also an answer counts for the first part whose bound is met exactly.

> If $F$ has a value at each $x$ of the piece, whichever answers come, and the question is settled at each $x$, then `above_on` and `above_in` come to an answer.

The reason is the old one for the compactness of an interval. If the search did not end, it would not end on one half, nor on one half of this, and so on. These pieces shrink to a number $x$. There the intervals become as exact as one likes, since each piece is given more bits than the one before. So every test, and the comparison with $D$ and $D+T$, is decided for a small enough piece around $x$, and the search would have stopped there.

Without tests the question is settled everywhere, so it is enough that $F$ has a value everywhere. With a test, the exception is a number that is exactly at a bound of the test, say $\frac1{10}$ in the example above, where the value is above $D$ with one answer and not with the other. Nothing shows this by intervals, as equality of real numbers is not decidable. Two conditions are on the program and not on $F$. The pieces must shrink in every direction, and for this every eighth cut is now through the longest interval, whatever the slopes say; the proof asked for it, and it costs nothing that we could measure. And the program has limits, on the depth and on the number of pieces, where it gives up with an error; the theorem speaks of the search without them.

**The least value** of $F$ on $[A,B]$ is a number of the language. In each step the pieces that cannot hold it are dropped, and the others cut in two. This yields bounds as close as one likes, and `limit` makes a `creal` of them, for an $F$ that has one value for each $x$:

```prolog
digits (greatest [0, 3] (x\ x * cos x)) 30
                                       -- 0.561096338191045067540403753161
```

That the bounds are right is proved as well. 30 places take 4 ms and 1,000 places 1.5 s, as whole programs.

**All zeros.** The same walk finds every $x$ of $[A,B]$ with $F\,x=0$, and proves that there are no others:

```prolog
zeros [1/20, 1] (x\ sin (1 / x)) (1 / 1000)      -- 1/(6 pi), 1/(5 pi), ..., 1/pi
```

A slope as above belongs to the middle $m$ and one other place. If instead $m$ may be any place of the piece, the same rules yield an interval that holds $(F\,x-F\,y)/(x-y)$ for each two places. If $0$ is not in it, $F$ rises on the whole piece, or falls, and has at most one zero there; the signs at the two ends tell whether it has one. Then the zero is a `creal`, computed by `inverse`, which otherwise has to take the caller's word that $F$ rises or falls.

No program can tell a function that touches $0$, such as $x^2$, from one that only comes close. So there is a second kind of answer: an interval, no longer than a given tolerance or a few of these side by side, of which nothing is known. Hence the list is always complete, but may have gaps in what it knows. Likewise a zero just outside $[A,B]$, by less than the tolerance, may be listed.

It is proved in Lean (`Zeros.lean`) that each zero lies in an interval of the list, that each interval with a zero has exactly one, and that they do not overlap. The sign changes, so there is a zero: this step usually rests on the intermediate value theorem. Here it takes only nested intervals, since the slope bounds how fast $F$ changes.

**Several numbers.** $F$ may take a list of numbers, each with its interval. Every number in the run then has one slope for each of them, and the interval that makes $F$ most uncertain is cut. An example is a robot arm with two links that turns past a round obstacle. For one way that is clear, this is proved in 0.2 ms. That it stays clear if each joint is off by up to $\frac1{10}$ degree at any moment is a statement about three numbers, and takes 0.8 ms. The cost grows quickly with the number of arguments, so two or three are realistic.

The least value of such an $F$ is a `creal` as well:

```prolog
least_over [[~ 2, 2], [~ 2, 2]] bowl     -- -0.78253883955501543870913...
```

Here `bowl` is $x^2+y^2-xy-\sin(x+2y)$. One step differs from the case of one number. There, if the slope from the middle is nowhere negative, the right half can be dropped. With several numbers this slope says nothing of the places where the others are not in the middle. So the slopes for any two places are needed, as for the zeros; if $F$ nowhere falls when $x$ grows, wherever the others are, only the side with the least $x$ is kept. The proof in Lean covers any number of arguments.

This search ends as well (`LeastEnds.lean`), if $F$ has a value everywhere, and any two values that it may have at one place, also by an answer whose bound is met exactly, differ by less than the tolerance. The argument is the one above: pieces that are never dropped would shrink to a place $x$. There the lower bound for the piece and the upper bound for its middle both come close to values of $F\,x$. Since the best value found is no larger than this upper bound, the piece would have been dropped. The theorem again leaves out the limits of the program. 30 places take some hundredths of a second for two numbers, and half a second for an $F$ of three. The program gives up where the least value is taken along a whole curve that is the bound of a test, as this takes too many pieces.

**What it does not do.** $F$ may test its argument with `rtest` only, and may not use it inside of `limit`, `rcons` or `rtail`. So not every program of LRT can be asked. And where $F$ is almost constant around its least value, the intervals do not show it, and the search for that value gives up.

# Related work

Exact real arithmetic has been programmed in several styles. Numbers as functions from a precision to an approximation go back to Boehm, Cartwright, Riggle and O'Donnell [-@Boehm1986]; Lester's
program is a short descendant whose algorithms were validated in PVS [@Lester2012], and Boehm's later interface adds a partial decision of equality for the numbers of a calculator [@Boehm2020]. Di Gianantonio treats the reals as an abstract data type in an extension of
PCF [@DiGianantonio1999]. Bauer and Kavkler derive an implementation from a specification with RZ [@BauerKavkler2008]. iRRAM made the restarting of a whole computation practical in C++ [@Mueller2001], and has multi-valued tests as well. Arb shows how fast balls can be, but leaves the choice of precision to
its caller [@Johansson2017]. 

Three younger languages have the real numbers built in. *Marshall* describes a number by two predicates, as section 9.4 shows, and has quantifiers over intervals besides [@Marshall]; ours, in section 9.5, need a tolerance, as the cut needs a test. Marshall says what a number is and leaves the way to it to the system; we took the idea of the cut and gave up the second predicate, so the
programmer has to supply a test that ends. *ERC* is imperative, with multi-valued tests, a semantics by powerdomains and a Hoare logic [@Park2024]. *Clerical* is imperative too, with limits and a guarded case [@BauerParkSimpson2024]: of several guards, each of which may run for ever, one that holds is chosen. That is more general than `rtest`, but the guards have to run
side by side. ERC and Clerical come with a logic for proving programs right. LRT in Edoxa has none: our proofs in Lean are about the language, and about single programs such as the cut and the search of section 9.5.

Computing on a whole interval is the subject of interval analysis [@Moore1966], and slopes are taken from there. In exact real arithmetic, Edalat and Escardó add a primitive for the greatest value of a function to Real PCF, which has the parallel conditional, and define integration with it [@EdalatEscardo2000]. Simpson gives sequential programs for both, on numbers as streams [@Simpson1998]. They take any computable function;
ours takes those made of the operations and of tests, and uses slopes instead. CoqInterval proves bounds of expressions in one variable inside of Coq, so each single answer has a proof there [@MartinDorelMelquiond2016]; we prove the search once, for a model. We know of none of these that deals with a test that has two right answers.

What we have not found elsewhere, without having searched systematically, is the combination of the redundant test as a relation in a logic programming language with a compiler that refuses equality and effects.

# Conclusion

LRT was designed to be sequential and to have a clear meaning. In Edoxa its test becomes what it is in the model, a relation, and takes one line. The effort went elsewhere: into finding the precision, into separating "unknown" from "false", and into a compiler that
refuses programs without a meaning. With `precise` the result can be used for real computations, though it is up to 3 times slower than iRRAM on the standard example with few steps, where 10,000 steps are faster, and at most about 3 times on the constants we tried; for $e$, $\log 2$ and $\sin 1$ it is faster (section 8.1). `creal`, whose numbers can be kept, takes 0.12 to 1.2 times the time of iRRAM on twelve classic algorithms, 0.60 times in the geometric mean, about as long as Arb, and more memory (section 8.2).

A program can also be asked about all numbers of an interval, and its answer is a proof (section 9.5). That tests with two right answers need care there was shown by the proof in Lean, not by our tests.

The weak points are plain. Soundness, coherence, completeness and conservativity over LRT are proved for a model of the amended language, not for the library, and a powerdomain semantics of the new constructs is missing. The correctness of `precise` is proved for a model of its four operations, square root, comparisons, `limit`, the loop of `approximate`, the graphs of `creal`, `exp`, `log`, `sin`, `cos`, `arctan`, $\pi$ and `from_exact`, not for the C++ code itself. The transcendental functions exist for `precise` and `creal`, and so for the constructs of LRT in the language, but not for the older module `lrt`. And the speed of its integers on processors of the x86-64 family has not been measured.

# Appendix: how to repeat the measurements {-}

iRRAM: `./configure --prefix=$HOME/.local/irram`, `make`, `make check`, `make install`, with GMP and MPFR in the path of the compiler. The measured kernels are, for the logistic map:

```cpp
REAL x = REAL(43)/64;                                  // iRRAM
for (long i = 0; i < N; i++) x = 4*x*(1-x);
approx(x, -20);
```

```edoxa
orbit N X R :-
    ( N = 0 -> R = X
    ; orbit (N - 1) (precise 4 * X * (precise 1 - X)) R ).
approximate (job 0 N) (ratio 1 1000000) = between Lo Hi
-- where job 0 N X :- orbit N (precise_ratio (ratio 43 64)) X
```

For the constants, the functions of the same name are called once, with an absolute error of $10^{-D}$ for $D$ decimal places. The answer of `precise` is an interval of at most this width; iRRAM and Arb are asked for the corresponding number of bits.

The race of section 8.2 is in `edoxac/examples/race`: `race.py 7 --tex FILE` builds the programs, runs them, compares the answers, and writes the two tables and the points of the figure to `FILE`. It needs GMP, iRRAM and FLINT 3.

The programs of section 9.4 are in `edoxac/tests/creals_cut_test.edoxa`, and the prototype of the cut in `dokumentation/prototypes/cut`. Those of section 9.5 are in `edoxac/tests`: `whole_intervals_test.edoxa`, `least_test.edoxa`, `several_numbers_test.edoxa` and `least_over_test.edoxa`; the arm is `edoxac/examples/robot_arm.edoxa`. For the times of the arm, one way was proved 1,000 times in one program, and with the errors 100 times.

# References {-}
