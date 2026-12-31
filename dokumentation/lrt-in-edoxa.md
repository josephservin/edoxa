---
title: "LRT in Edoxa: exact real numbers in a logic programming language"
author: "Joseph Servin"
date: "30 December 2026"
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
  constructs are a library there, because clauses with several solutions express the test directly. We then
  describe what was changed on the way to a usable type of real numbers: the depth of the computation is found by restarting,
  too little information is kept apart from falsehood, the compiler refuses equality on real numbers and refuses side effects in
  goals that are run again, and a second type, `precise`, keeps the test of LRT but computes with balls of a fixed precision.
  Sixty steps of the logistic map take 0.3 ms with `precise`, while ten steps take 50 s in LRT itself. Compared with
  iRRAM, `precise` was at first 2 to 725 times slower, depending on the task. Most of what we could trace lay in the integers below it; after these
  were rewritten, the operations on balls moved into the runtime, the series summed by binary splitting and the bits needed estimated instead of doubled, and the innermost loops written in assembly, the factor is 0.04 to 3.3, for the logistic map and for constants with 1,000 and 10,000 decimal places. The four operations, the square root, the exponential function, the logarithm, sine, cosine, arc tangent and $\pi$, the comparisons, limits, Gosper's arithmetic on continued fractions and the loop that finds the number of bits of `precise` are proved sound in Lean, for a model that is compared with the code; this uncovered a wrong answer for numbers near $2^{2^{63}}$, now repaired. We amend LRT by operations as constants, sharing and limits; soundness, coherence and completeness of the amended language are proved in Lean, for a model, as is that programs of LRT keep their values in it. Its constructs are now a part of
  Edoxa itself. Its exact type `creal`, whose numbers can be kept, takes 0.23 to 4.2 times the time of iRRAM on twelve classic algorithms.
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

Section 7 says what is proved, and what is not. Section 8 compares with iRRAM and Arb, and the integers with GMP. Section 9 shows how the real numbers
can become native to the language.

What is described in sections 4 to 6 is implemented and tested, unless the text says otherwise. The proofs of section 7 are checked by machine, except for those of section 7.3, which are
sketches. Section 9 began as a proposal; it says what has been built since.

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
one type and three operations:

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

All this makes LRT usable, but not fast. Its numbers grow by about one bit per `cons`, and each `cons` starts a process. Three facts led to a second type:
the information in a number is an interval; a whole computation can be repeated; and the test of LRT does not care how the interval was made.

A `precise` is a *ball*, $(M \pm R)\cdot 2^E$, with an integer $M$ of a bounded number of bits and a small error $R$. Every operation computes at once and
rounds outwards. `approximate G Eps` runs the goal `G` with 64 bits. If they do not suffice, it stops the run and repeats it with more, up to $2^{20}$ (section 8.6). This is the method of
iRRAM [@Mueller2001], and balls are the representation of Arb [@Johansson2017]. We claim neither as new.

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

- `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$. `exp` and `sin` sum a series after halving the argument, by binary splitting (section 8.4); `log`, `arctan` and $\pi$ correct an unproven first value by one
  proven step. Until its proof was written, $\pi$ used the arithmetic-geometric mean [@Salamin1976; @Brent1976] with Salamin's bound for the error; the measurements below are of that version, see the end of section 8.6;
- `limit F`, for a function with $|F(n)-x| \le 2^{-n}$. The programmer answers for this bound;
- `from_exact`, a bridge from the third type of the library, `exact`. Its numbers are continued fractions, computed on demand by Gosper's arithmetic
  [@Gosper1972; see also @Vuillemin1990], for which a program of Hsin-Hao Yu [@Yu] was the model, with the outward rounding of bounds taken from Edalat and Potts [-@EdalatPotts1997] and the
  expansions of the functions from Jones and Thron [-@JonesThron1980]. Ko [-@Ko1986] proved that the numbers with
  polynomial-time principal convergents are not closed under addition, and conjectured that addition on the continued fractions themselves is not computable in polynomial time either.

The three types compare as follows on the same map, to 7 decimal places (a single run each for `lrt` and `exact`, made with the first version of the integers; `precise` as in section 8.3):

| Steps | `lrt` | `exact` | `precise` |
|---:|---:|---:|---:|
| 4 | 6.6 s | – | – |
| 8 | 48 s | 0.08 s | – |
| 10 | 50 s | – | – |
| 13 | – | 3.1 s | – |
| 15 | – | 13 s | – |
| 60 | – | – | 0.0003 s |
| 1,000 | – | – | 0.0034 s |
| 10,000 | – | – | 0.54 s |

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

For `precise`, soundness is proved in Lean 4 [@Lean4] (`proofs/EdoxaProofs/Ball.lean`, `Loop.lean`, `Graph.lean`, `Exp.lean`, `Log.lean`, `Trig.lean`, `Arctan.lean`, `PrecisePi.lean` and `Gosper.lean`). Let $\lBrack (m,r,e) \rBrack$ be the numbers between $(m-r)2^e$ and $(m+r)2^e$. For any number of bits $p$:

- *Operations.* If $x\in\lBrack a \rBrack$, $y\in\lBrack b \rBrack$, and the operation $\circ\in\{+,-,\cdot,/\}$ on $a$ and $b$ gives a ball $c$, then $x\circ y\in\lBrack c \rBrack$; for the quotient also $y\neq0$. The same holds for rounding, for $-x$, $|x|$, $\min(x,y)$ and $\max(x,y)$.
- *Square root.* If $x\in\lBrack a \rBrack$, $y\ge0$, $y^2=x$, and `sqrt` of $a$ gives a ball, then $y$ is in it. If $x<0$ and the ball reaches above 0, the result holds 0, which is what the library promises for numbers that are not known to be negative.
- *Comparisons.* If `below` says true, then $x<y$, and if it says false, $y\le x$. If `rtest` with the bounds $a$ and $b$ gives the answer left, then $x<b$, and if right, $a<x$; and one of the two is given unless the run stops.
- *Expressions.* If an expression built from these operations is evaluated to a ball, no divisor in it was 0, and its value is in the ball. The proof is an induction over the expression.
- *Limit.* If $|F(n)-x|\le2^{-n}$ for all $n\ge0$, and each ball computed for $F(n)$ holds $F(n)$, then the ball of `limit F` holds $x$, whichever $n$ was used in the end.
- *The loop.* Suppose that each run of a goal $G$ that ends finds a ball which holds some number for which $G$ is true. If `approximate` answers `between Lo Hi`, then such a number lies between $Lo$ and $Hi$, and $Hi-Lo\le Eps$. **In this theorem the result of the trial run (section 8.7) is an arbitrary number**, so it cannot make an answer wrong.
- *The end of the loop.* If each run ends, so does `approximate`, with an interval, with `unknown`, or with an error: every run has more bits than the one before, until $2^{20}$ are exceeded. The proof shows that whenever the interval is too wide, the estimate asks for at least one bit more.

- *The exponential function.* Let $e$ be a function with $e(x+y)=e(x)e(y)$ whose values for $|x|\le1$ are the limits of $1+x+\dots+x^n/n!$. If $x\in\lBrack a \rBrack$ and `exp` of $a$ gives a ball, then $e(x)$ is in it. The proof covers the whole algorithm: the halving of the argument, its pieces of growing length, the number of terms, their sum by binary splitting (section 8.4), and the squarings.
- *The logarithm.* If $x\in\lBrack a \rBrack$ and `log` of $a$ gives a ball, then $x>0$ and $\log x$ is in it. With $z=x/\mathrm e^y$ and $u=(z-1)/(z+1)$, $\log x$ is $y+2u$, wrong by at most $|u|^3$ if $|u|\le\frac12$. Nothing is assumed of the first value $y$. The proof derives $1+x\le\mathrm e^x$ from the series and needs that every number is below some power of 2.
- *Sine and cosine.* Let $s$ and $c$ be functions with the formulas for sums, $s$ odd, $c$ even, $c(0)=1$, where $s(x)$ for $0<x\le1$ is the limit of $x-x^3/3!+\dots$. If $x\in\lBrack a \rBrack$ and `sin` or `cos` of $a$ gives a ball, then $s(x)$ or $c(x)$ is in it. Here too the proof covers the whole algorithm: the halving of the angle, its pieces, the series, the cosine as the root of $1-s^2$, and the doublings. It derives that an angle which is off by $d\le1$ changes both values by at most $d$; $\pi$ is not needed.
- *Arc tangent.* Let $a(x)$ be a number with $s(a(x))=x\,c(a(x))$, $c(a(x))>0$ and $|a(x)|\le\frac85$, as $\arctan x$ is, for $\pi/2<\frac85$. If $x$ is in a ball for which `arctan` gives a ball, then $a(x)$ is in that. From any $y$, the library computes $u=(x\,c(y)-s(y))/(c(y)+x\,s(y))$, and $a(x)$ is $y+u$, wrong by at most $|u|^3$. Nothing is assumed of $y$, because the library tests that $|y|<3$ and that the divisor is above 0. The proof needs neither a derivative nor $\pi$: the formulas for sums and a few halvings of the angle suffice.
- *The number $\pi$.* Let $p$ be a number with $s(p)=0$, $c(p)<0$ and $3\le p\le4$; there is at most one. If `precise_pi` gives a ball, $p$ is in it. From any $y$ the library computes $u=-s(y)/c(y)$, and $p$ is $y+u$, wrong by at most $|u|^3$, by the same lemma as for the arc tangent. It tests that $0<y<7$ and $c(y)<0$.
- *Continued fractions.* A number of the type `exact` is a machine that gives one step after the other. Call it right for $x$ if each step says something true about $x$ and the rest is right for what remains, for ever. If two machines are right for $x$ and $y$, those that Gosper's arithmetic makes of them are right for $x+y$, $x-y$, $x\,y$ and, if $y\neq0$, $x/y$. The machines of rationals and of square roots of rationals are right. If a machine is right for $x$ and `from_exact` gives a ball, $x$ is in it, whatever the limit on the number of steps. The proof writes a value as a pair $(n,d)$ up to a common factor, with $d=0$ for infinity, and so has no special case for it.
- *Numbers that are kept* (section 9.1). Each node of a graph keeps balls from earlier runs. Whatever any number of processes have looked up, computed, stored and emptied so far, in any order and stopped at any point, every ball that a run with $p>0$ bits has for a node holds the number of this node, and nothing below the node was divided by 0. **What a trial run stores is an arbitrary ball in this theorem.** So the interval that a request answers holds the number.
- *Tests inside of such numbers* (section 8.13, `Tests.lean`). All runs of a goal that come to an end give the same number, though the tests that a first ball decides are not written down, and it is a number which the goal gives with right answers.

The numbers $x,y$ are those of any ordered field, so the real numbers are included without being constructed (an expression may ask only for roots that exist in the field, which is no condition there), and the proofs need nothing beyond the core library of Lean and its standard axioms.

The theorems speak of a model, a program of about 350 lines that follows the C++ code step by step, and for `min`, `max`, `sqrt`, `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$ the library, where they are written in Edoxa. Two gaps lie between the two. First, the model could differ from the code. So it is run against the runtime: 127,000 results for random balls, long and short, exact and wide, are equal to the last bit, and so are the 29,491 cases among
them in which the operation stops. `limit` and `approximate` are compared on 2,050 computations made up for the purpose, which stop below some number of bits, get narrower at different speeds, and have trial runs that say anything. Nine deliberate mistakes in a copy of the model of the operations, such as a missing product of the two errors, each broke a proof and were each found by the
comparison. For the loop, mistakes that only change how many bits are tried break no proof, as it should be, and are found by the comparison alone. It missed two of them at first, until the made-up computations were chosen better. For continued fractions, 6,250 answers for random expressions of rationals, square roots and $\pi$ are compared; fifteen deliberate mistakes in the model each broke the proof, and were each found by the comparison, three of them because it did not come to an end. The rules for the slots of a node are compared on 5,000 random sequences of 40 steps; four deliberate mistakes in the C++ code were each found. This is a test and not a proof, and it takes the arithmetic on long integers for granted, which is tested against GMP. Second, the model has integers without a limit, while the
runtime keeps exponents in 64 bits.

**The second gap hid an error.** The runtime added exponents without looking for an overflow. For $1/(2^{2^{63}}+\frac13)$ it answered `3.000 +- 0.008`, without a message. No test had come near such numbers. Now a ball whose exponent lies beyond $2^{62}-2^{40}$ in absolute value stops the program with a message, and it is proved that with this
limit no sum of exponents in these operations overflows.

The functions `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$ are written in Edoxa, and add exponents, places and numbers of terms themselves. There an overflow is an error with a message, not a wrong number, unless a program is compiled so that whole numbers wrap around. It did happen: $\sin x$ stopped with "integer overflow" for $x$ near $2^{-3\cdot2^{60}}$. Now `sin` and `arctan` of a number near 0 are $x\pm|x|^3$, and `cos` is $1\pm x^2$, as soon as this is exact enough, and so the general algorithm never sees a tiny number. With this it is proved (`proofs/EdoxaProofs/Fits.lean`) that none of these sums overflows, for up to $2^{20}$ bits and every exponent that a ball may have. The proof follows the recursions step by step: the number of terms, the splitting of the sums, the growing pieces, and the shrinking numbers of bits. It speaks of the sums as we have read them from the program; that none was forgotten is not proved.

Of `exp`, mistakes in the inner steps are often too small to show in the result; so its product over the pieces is compared by itself, too. Six deliberate mistakes in the model of `exp` each broke the proof, and were each found by the comparison. For `sin` and `cos`, whose pieces are compared by themselves as well, ten deliberate mistakes each broke the proof. The comparison found eight of them; the other two leave out the tiny error from cutting off the angle, which the rounding hides. So only the proof shows that this error must be counted. For `arctan` ten deliberate mistakes broke the proof, and the comparison found all but two: to leave out the test of $y$ or that of the divisor changes no result, since the first guess is good in practice. The same holds for $\pi$: six unsafe mistakes broke the proof, four of them, in the tests of $y$, without a change of any result.

So all functions of `precise` are proved, on the assumption that the functions exist with the properties named. For `from_exact` it is not proved that the continued fractions which the library uses for $\mathrm e$, $\pi$, `arctan`, `log` and `exp` in the type `exact` have these values; this is taken from the literature. Nor is it proved that a machine ever gives a step that says something; if it does not, `from_exact` stops at its limit, and no ball is given. For numbers that are kept, the correctness of the functions is an assumption of the theorem, as is that loading and storing a slot are atomic. That a goal only computes, and so means the same in each run, is an assumption of the theorem on the loop; the compiler checks it (section 5). For the series, section 8.4 has a proof of the bound on paper. The rest is tested against independent computations with more digits, which is evidence and not a proof.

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

**The present state**, on 2026-12-29, in the set-up of the next section:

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

: The library of today. Times in milliseconds, measured in turn in one session (median of 5 processes).

`precise` is faster than iRRAM on $\mathrm e$ and $\log2$ at every length measured, on $\sin1$ from 1,000 places on (at 50 places they are equal), on $\sqrt2$ up to 1,000 places, on $\arctan\frac13$ at 10,000 places and on the logistic map at 10,000 steps. It is slower on $\pi$ at every length, on the logistic map up to 3,000 steps, on $\arctan\frac13$ up to 1,000 places, and slightly on $\sqrt2$ at 10,000. Arb is the fastest of the three at 50 and at 1,000 places everywhere, and on the logistic map at 60 steps. The sections that follow tell how it came to this, from the first version on; each of their tables shows the state of its time.

## Before the integers were rewritten

**Set-up.** Apple M3 Max, macOS 27.4. iRRAM from the branch `iRRAM-2014_01-maintenance` (commit b87335b), built with GMP 6.3.0 [@GMP] and MPFR 4.2.2 [@Fousse2007]; its
own seven tests pass. Arb as part of FLINT 3.6.0, in a loop that doubles the precision from 64 bits, as `precise` did then. iRRAM
uses its default settings, with a precision that grows by a factor of 1.25. Each number is the median of five fresh processes; the time is taken inside of the program, without its start. The logistic map is computed to an error of $10^{-6}$ and the
constants to the given number of decimal places. The leading digits agree in all programs, 7 for the map and 21 or more for the constants; the later digits were not compared.

| Task | Size | `precise` | iRRAM | Arb | `precise` / iRRAM |
|:---|---:|---:|---:|---:|---:|
| Logistic map, steps | 60 | 1.41 | 0.072 | 0.034 | 20 |
| | 1,000 | 32.2 | 1.25 | 1.62 | 26 |
| | 3,000 | 341 | 10.3 | 16.9 | 33 |
| | 10,000 | 5,596 | 149 | 374 | 38 |
| $\sqrt2$, places | 50 | 0.20 | 0.064 | 0.027 | 3 |
| | 1,000 | 2.20 | 0.115 | 0.032 | 19 |
| | 10,000 | 159 | 0.219 | 0.161 | 725 |
| $e$ | 50 | 0.76 | 0.366 | 0.027 | 2 |
| | 1,000 | 10.8 | 1.28 | 0.095 | 8 |
| | 10,000 | 773 | 39.2 | 2.15 | 20 |
| $\log 2$ | 50 | 2.33 | 0.341 | 0.019 | 7 |
| | 1,000 | 20.6 | 1.20 | 0.022 | 17 |
| | 10,000 | 1,207 | 29.0 | 3.57 | 42 |
| $\sin 1$ | 50 | 1.06 | 0.113 | 0.027 | 9 |
| | 1,000 | 17.4 | 0.473 | 0.180 | 37 |
| | 10,000 | 1,425 | 15.3 | 15.3 | 93 |
| $\arctan\frac13$ | 50 | 2.42 | 0.084 | 0.033 | 29 |
| | 1,000 | 27.8 | 0.404 | 0.208 | 69 |
| | 10,000 | 1,865 | 20.6 | 14.2 | 90 |
| $\pi$ | 50 | 1.08 | 0.102 | 0.015 | 11 |
| | 1,000 | 9.54 | 0.270 | 0.015 | 35 |
| | 10,000 | 543 | 4.17 | 1.93 | 130 |

: The first version of `precise`, before all that follows. Times in milliseconds.

**Reading.** `precise` was slower than iRRAM everywhere. On the logistic map the factor was moderate and grew slowly, from 20 to 38. On
$\sqrt2$ it grew from 3 to 725 with the number of digits, which points to a slower algorithm and not to overhead. The short times, below about a tenth of a millisecond, say little.

**Where the time goes.** We measured the integers alone:

| Bits | product, Edoxa | product, GMP | factor | quotient, Edoxa | quotient, GMP | factor |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 0.188 | 0.0059 | 32 | 0.259 | 0.0088 | 29 |
| 1,015 | 1.95 | 0.088 | 22 | 2.43 | 0.227 | 11 |
| 3,329 | 9.84 | 0.676 | 15 | 15.9 | 1.50 | 11 |
| 33,285 | 377 | 22.3 | 17 | 1,228 | 67.1 | 18 |
| 133,137 | 3,304 | 171 | 19 | 20,184 | 501 | 40 |

: Times in microseconds. The quotient divides a number of twice the length.

At that time Edoxa multiplied by Karatsuba's method and divided by the schoolbook method: from 33,000 to 133,000 bits the time of a quotient grew sixteenfold. This explains why the operations built on division, the square root above all, fell
behind. It also explains most of the logistic map. Arb needs 32,768 bits for 10,000 steps, and the balls and the doubling are the same in `precise`; 10,000 products of that size took 3.8 s of the 5.6 s, and would have taken 0.2 s with GMP.

## After the integers were rewritten

The measurements led to a new arithmetic for `integer`, in the runtime and without a new dependency: limbs of 64 bits instead of 32, division by halves after Burnikel and Ziegler [-@BurnikelZiegler1998], Zimmermann's square
root [-@Zimmermann1999], and for the greatest common divisor Lehmer's method [@Lehmer1938], with Stein's binary method [@Stein1967] once a number fits one limb. The last of these mattered more than expected: the answer of `approximate` is a fraction, and to
reduce it took longer than the square root itself. The new code was compared with GMP on more than 60,000 rounds of random and of deliberately awkward numbers, with memory checks, and no difference was found. The same measurements, in milliseconds:

| Task | Size | before | after | iRRAM | after / iRRAM |
|:---|---:|---:|---:|---:|---:|
| Logistic map, steps | 60 | 1.41 | 1.52 | 0.086 | 18 |
| | 1,000 | 32.2 | 15.3 | 1.25 | 12 |
| | 3,000 | 341 | 70.8 | 10.4 | 7 |
| | 10,000 | 5,596 | 796 | 153 | 5 |
| $\sqrt2$, places | 1,000 | 2.20 | 0.33 | 0.112 | 3 |
| | 10,000 | 159 | 1.63 | 0.245 | 7 |
| $e$ | 1,000 | 10.8 | 3.09 | 1.35 | 2 |
| | 10,000 | 773 | 81.8 | 38.2 | 2 |
| $\log 2$ | 1,000 | 20.6 | 9.40 | 1.28 | 7 |
| | 10,000 | 1,207 | 155 | 28.4 | 5 |
| $\sin 1$ | 1,000 | 17.4 | 4.52 | 0.490 | 9 |
| | 10,000 | 1,425 | 188 | 15.6 | 12 |
| $\arctan\frac13$ | 1,000 | 27.8 | 10.5 | 0.433 | 24 |
| | 10,000 | 1,865 | 281 | 21.1 | 13 |
| $\pi$ | 1,000 | 9.54 | 2.25 | 0.281 | 8 |
| | 10,000 | 543 | 27.8 | 4.28 | 6 |

: Times before and after. For 50 places the factors are 2 to 22.

On the logistic map the factor then fell with the length of the computation. Where the numbers are long, the integers of GMP are still 2.5 to 4.5 times faster. Where they are short, almost nothing was gained: there the cost was not in the integers but around them.

## After the operations of a ball moved into the runtime

Before this step each operation of `precise` was an Edoxa function with several `integer` intermediate results, all of them allocated. Now addition, subtraction, multiplication, division and rounding are one function of the runtime each. It unpacks its arguments once, computes with integers of
up to 640 bits without allocating memory, and rounds. The definitions in Edoxa were not thrown away: they are the reference in a test that compares both, to the last bit, on random balls. The set-up is that of section 8.1; the columns "balls" and "iRRAM" were measured in one new session.

| Task | Size | first | integers | balls | iRRAM | balls / iRRAM |
|:---|---:|---:|---:|---:|---:|---:|
| Logistic map, steps | 60 | 1.41 | 1.52 | 0.309 | 0.072 | 4.3 |
|  | 1,000 | 32.2 | 15.3 | 3.37 | 1.18 | 2.9 |
|  | 3,000 | 341 | 70.8 | 26.2 | 9.79 | 2.7 |
|  | 10,000 | 5,596 | 796 | 543 | 143 | 3.8 |
| $\sqrt2$, places | 50 | 0.20 | – | 0.093 | 0.059 | 1.6 |
|  | 1,000 | 2.20 | 0.33 | 0.238 | 0.107 | 2.2 |
|  | 10,000 | 159 | 1.63 | 1.42 | 0.233 | 6.1 |
| $e$ | 50 | 0.76 | – | 0.160 | 0.338 | 0.5 |
|  | 1,000 | 10.8 | 3.09 | 0.826 | 1.27 | 0.7 |
|  | 10,000 | 773 | 81.8 | 56.9 | 36.4 | 1.6 |
| $\log 2$ | 50 | 2.33 | – | 0.389 | 0.324 | 1.2 |
|  | 1,000 | 20.6 | 9.40 | 1.92 | 1.18 | 1.6 |
|  | 10,000 | 1,207 | 155 | 112 | 27.4 | 4.1 |
| $\sin 1$ | 50 | 1.06 | – | 0.207 | 0.111 | 1.9 |
|  | 1,000 | 17.4 | 4.52 | 1.37 | 0.450 | 3.0 |
|  | 10,000 | 1,425 | 188 | 154 | 14.6 | 10.5 |
| $\arctan\frac13$ | 50 | 2.42 | – | 0.392 | 0.086 | 4.6 |
|  | 1,000 | 27.8 | 10.5 | 2.53 | 0.411 | 6.2 |
|  | 10,000 | 1,865 | 281 | 218 | 19.9 | 11.0 |
| $\pi$ | 50 | 1.08 | – | 0.240 | 0.123 | 2.0 |
|  | 1,000 | 9.54 | 2.25 | 0.858 | 0.268 | 3.2 |
|  | 10,000 | 543 | 27.8 | 22.2 | 4.06 | 5.5 |

: Times in milliseconds: the first version, with the new integers, and with the ball operations in the runtime as well. A dash means that only the factor was recorded.

The gain is largest where the numbers are short, as expected: 60 steps are five times faster than with the new integers alone, 10,000 steps one and a half times. On the logistic map `precise` is now about 3 to 4 times slower than iRRAM at every length. For
$e$ up to 1,000 places it is faster. The largest factors, about 11, are those of $\sin 1$ and $\arctan\frac13$ at 10,000 places. There the series were the likely cause: at this stage `precise` summed them term by term, one long product for each term.

## After the series are summed by binary splitting

`exp`, `sin` and `cos` now sum their series by *binary splitting* [@BrentZimmermann2010, section 4.9]; `log` and `arctan`, which correct a first value with them, gain as well. The reduced argument is cut into pieces $r = h/2^b$, each about three times as long
as all before it. The first pieces are short numbers, the later ones are small and need few terms, and $\mathrm e^{x}$ is the product of the $\mathrm e^{r}$. For each piece the sum is computed exactly, as one fraction $T/(2^{bN}Q)$, by joining the
two halves of the sum; so nearly all products are of integers of equal length, where fast multiplication pays.

**The bound.** Let $W$ be the number of bits, $|r| < 2^{-q}$ with $q \ge 0$, and let $N$ be such that $qN + \sum_{k\le N}\lfloor\log_2 k\rfloor \ge W$. Then $|r|^N/N! < 2^{-W}$, and since $|r|<1$ and $N \ge 1$ the terms left out are together at most
$$\frac{|r|^N}{N!}\sum_{j\ge1}\Big(\frac{|r|}{N+1}\Big)^{j} = \frac{|r|^N}{N!}\cdot\frac{|r|}{N+1-|r|} < 2^{-W}.$$
For the sine of $r$, divided by $r$, the terms alternate and decrease, so the rest is below the first one left out. The digits of the argument after the last piece are worth $\theta < 2^{-W}$; they change $\mathrm e^x$ by a factor $1 \pm 2^{1-W}$ at most, and
sine and cosine by at most $\theta$. All these bounds are added to the ball. The other steps are operations on balls, which keep account of themselves.

We compared 2,400 random results, with 16 to 4,096 bits, with values computed independently in Python: every ball held the number. With the spare bits removed, again none was wrong. Deliberate errors in the sums, the signs and in the bound for the cut-off digits of $\mathrm e^x$ were found. The explicit bounds of the sine could be
removed without being missed, because doubling the angle widens the ball by more; for them we rely on the argument above.

| Task | Places | term by term | binary splitting | iRRAM | splitting / iRRAM |
|:---|---:|---:|---:|---:|---:|
| $e$ | 50 | 0.160 | 0.152 | 0.346 | 0.4 |
|  | 1,000 | 0.826 | 0.650 | 1.34 | 0.5 |
|  | 10,000 | 56.9 | 9.20 | 38.6 | 0.2 |
| $\log 2$ | 50 | 0.389 | 0.357 | 0.347 | 1.0 |
|  | 1,000 | 1.92 | 1.85 | 1.25 | 1.5 |
|  | 10,000 | 112 | 35.2 | 29.0 | 1.2 |
| $\sin 1$ | 50 | 0.207 | 0.205 | 0.112 | 1.8 |
|  | 1,000 | 1.37 | 0.768 | 0.489 | 1.6 |
|  | 10,000 | 154 | 11.9 | 15.5 | 0.8 |
| $\arctan\frac13$ | 50 | 0.392 | 0.504 | 0.092 | 5.5 |
|  | 1,000 | 2.53 | 2.58 | 0.432 | 6.0 |
|  | 10,000 | 218 | 55.0 | 20.9 | 2.6 |

: Times in milliseconds, both methods with the ball operations in the runtime.

For $e$ and $\sin 1$ the argument has few digits, which is the best case for this method. For $\sqrt2-1$, a number with all its digits, $\mathrm e^x$ to 10,000 places takes 26 ms instead of 130, and $\sin x$ 44 ms instead of 190. No threshold is needed: with the argument halved 16 times for $\mathrm e^x$ and 8 times for the sine, the
new method is about as fast as the old one for few digits. What remains slow is $\arctan$ with few digits, which computes sine and cosine several times.

What remained was the multiplication of long numbers.

## After long products go by a transform

Products of long integers now go by a number theoretic transform [@Pollard1971] modulo $2^{64}-2^{32}+1$, written in C++ in the runtime. A square needs two transforms instead of three. The faster of this method and Karatsuba's is chosen by an
estimate of both times; the transform won from about 45,000 bits on (later from other lengths, see sections 8.8 to 8.10). Division and square root use the same products. Times for integers of equal length, the quotient dividing a number of twice the length:

| Bits | product, before | now | GMP | quotient, before | now | GMP |
|---:|---:|---:|---:|---:|---:|---:|
| 33,280 | 71 | 71 | 21 | 136 | 136 | 56 |
| 98,304 | 373 | 229 | 112 | 1,418 | 692 | 261 |
| 262,144 | 1,872 | 802 | 337 | 3,632 | 3,081 | 904 |
| 1,048,576 | 17,031 | 3,507 | 1,637 | 63,179 | 19,288 | 4,482 |

: Times in microseconds. Part of the gain in the quotient comes from another repair: at some lengths the division did a whole step for a few bits.

| Task | Places | before | now | iRRAM | now / iRRAM |
|:---|---:|---:|---:|---:|---:|
| $\sqrt2$ | 10,000 | 1.51 | 1.50 | 0.251 | 6.0 |
|  | 100,000 | 31.4 | 23.4 | 2.09 | 11 |
| $e$ | 10,000 | 9.12 | 8.94 | 38.4 | 0.2 |
|  | 100,000 | 167 | 96.5 | 1,705 | 0.06 |
| $\log 2$ | 10,000 | 35.1 | 33.7 | 28.9 | 1.2 |
|  | 100,000 | 854 | 537 | 831 | 0.6 |
| $\sin 1$ | 10,000 | 12.0 | 11.2 | 15.5 | 0.7 |
|  | 100,000 | 255 | 134 | 5,805 | 0.02 |
| $\arctan\frac13$ | 10,000 | 55.3 | 52.2 | 20.8 | 2.5 |
|  | 100,000 | 1,482 | 830 | 2,485 | 0.3 |
| $\pi$ | 10,000 | 23.2 | 21.9 | 4.29 | 5.1 |
|  | 100,000 | 663 | 362 | 112 | 3.2 |

: Times in milliseconds, all three measured in turn in one session (median of 7 runs for 10,000 places, of 3 for 100,000).

At 1,000 places, and on the logistic map up to 10,000 steps, nothing changes: the numbers are too short. At 100,000 places the constants are computed 1.3 to 1.9 times faster than before. That four of them are then faster than with iRRAM is due mostly to binary splitting, and not to faster integers: GMP, which iRRAM uses,
still multiplies about twice as fast. For $\sqrt2$ and $\pi$ iRRAM stays ahead.

The new code was compared with GMP on several hundred thousand rounds. This found one error in the first version: a subtraction that is wrong when its operand is one of the $2^{32}-1$ words from $p$ on, which almost never happens with random digits. It showed only with numbers that have long runs of zeros and ones. After the repair no difference was found, not even with the transform used at every length.

## After the bits are estimated instead of doubled

`approximate` doubled the number of bits until the interval was narrow enough. For 10,000 decimal places about 33,220 bits are needed, but 32,768 are just too few, so that the last run had 65,536. Now a run that ends with too wide an interval says how much is missing. If the
ball was less than $2^w$ wide with $P$ bits, and must be less than $2^{w-k}$, the next run has $P+k$ bits and a few to spare. For most computations this suffices: 64 bits, and then one run with 33,247.

Two cases need care. A run that had to stop, at a comparison or at a number that is hardly known, has no width, and the bits are doubled as before (see section 8.7 for what came later). And a bit more does not always halve the width: $\sqrt{x-x}$ gains one bit for two. So a third run goes by what the
second has gained, and doubles the bits if that was less than a quarter of a bit for each. The estimate only decides how long the computation takes. Whether an interval is narrow enough is checked as before.

| Task | Places | doubled | estimated | iRRAM | estimated / iRRAM |
|:---|---:|---:|---:|---:|---:|
| $\sqrt2$ | 50 | 0.102 | 0.077 | 0.069 | 1.1 |
|  | 1,000 | 0.231 | 0.097 | 0.108 | 0.9 |
|  | 10,000 | 1.45 | 0.414 | 0.225 | 1.8 |
|  | 100,000 | 23.4 | 9.57 | 2.10 | 4.6 |
| $e$ | 50 | 0.153 | 0.109 | 0.352 | 0.3 |
|  | 1,000 | 0.600 | 0.250 | 1.26 | 0.2 |
|  | 10,000 | 8.71 | 2.19 | 37.6 | 0.06 |
|  | 100,000 | 98.3 | 33.4 | 1,744 | 0.02 |
| $\log 2$ | 50 | 0.373 | 0.263 | 0.380 | 0.7 |
|  | 1,000 | 1.77 | 0.658 | 1.20 | 0.5 |
|  | 10,000 | 33.8 | 8.19 | 29.0 | 0.3 |
|  | 100,000 | 531 | 179 | 823 | 0.2 |
| $\sin 1$ | 50 | 0.212 | 0.153 | 0.140 | 1.1 |
|  | 1,000 | 0.712 | 0.298 | 0.448 | 0.7 |
|  | 10,000 | 11.2 | 2.94 | 15.6 | 0.2 |
|  | 100,000 | 125 | 41.8 | 5,479 | 0.01 |
| $\arctan\frac13$ | 50 | 0.543 | 0.378 | 0.115 | 3.3 |
|  | 1,000 | 2.52 | 0.942 | 0.436 | 2.2 |
|  | 10,000 | 52.3 | 12.3 | 20.8 | 0.6 |
|  | 100,000 | 840 | 272 | 2,496 | 0.1 |
| $\pi$ | 50 | 0.228 | 0.154 | 0.122 | 1.3 |
|  | 1,000 | 0.833 | 0.322 | 0.262 | 1.2 |
|  | 10,000 | 21.9 | 5.15 | 4.28 | 1.2 |
|  | 100,000 | 370 | 122 | 114 | 1.1 |

: Times in milliseconds, all three measured in turn in one session (median of 7 or 9 runs, of 2 for 100,000 places).


The gain is 1.3 to 1.5 at 50 places, and 2.4 to 4.3 from 1,000 on. It depends on how far the old number of bits lay above what was needed. The logistic map gains nothing: its runs with too few bits stop on the way, so they give no width. There `precise` stays 2.7 to 3.9 times slower than iRRAM.

**The price of the proof of $\pi$.** The error bound of the arithmetic-geometric mean needs elliptic integrals, which are out of reach for our proofs. So $\pi$ is now computed as the arc tangent is, by one sine and cosine, from a constant or from the same function with a third of the bits. This is slower: 0.12 ms instead of 0.09 for 50 places, 0.61 instead of 0.23 for 1,000, 10.9 instead of 4.5 for 10,000 and 256 instead of 110 for 100,000 (both versions in one program, mean of two runs). The mean remains as a test, and agrees to 500 places.

## After a trial run for computations that stop

Each step of the logistic map costs two bits. So 10,000 steps need 20,020 bits, and with these one run takes 151 ms, as long as iRRAM needs in all. But `approximate` took 576 ms: the runs with 64 to 16,384 bits stopped on the way, and the last one had 32,768, far more than needed.

Another growth factor does not help. We calculated the total time for factors from 1.25 to 2, from the measured times of single runs. None was better than 2 on average: a smaller one wastes less in the last run, but stops more often before. It only makes the worst case milder.

What helps is to find out how many bits get lost, without the bits. When the run with 64 bits has stopped, the same computation runs once more with 64 bits, in a mode where the error may grow larger than the number. A ball $m \pm r$ is then no longer a statement about a number. But the errors still grow about
as they do in a run with enough bits, if they are added to first order only: for a product $|x|r_y+|y|r_x$, without $r_xr_y$, which would square an error once it is large. At the end the ball is about $2^w$ wide. If $2^t$ is asked for, the next run has $64+(w-t)$ bits and 3% to spare.

The trial proves nothing, and its result is thrown away; that it cannot make an answer wrong is proved in section 7.2. It only proposes a number of bits. The run after it is an ordinary one, with all its checks, and if it stops, the bits are doubled as before. This was tested with wrong proposals, 65 and 40,000 bits: the answers stay right. A trial must not follow a
decision that depends on the numbers, for these are meaningless. So it gives up at `below` and `rtest`, and also at `exp`, `log`, `sin`, `arctan` and `limit`, whose steps depend on the size of the argument. It covers `+`, `-`, `*`, `/`, `sqrt`, `min`, `max` and exact numbers.

| Steps | before | with trial | iRRAM | with trial / iRRAM |
|---:|---:|---:|---:|---:|
| 60 | 0.342 | 0.262 | 0.065 | 4.0 |
| 1,000 | 3.46 | 3.29 | 1.22 | 2.7 |
| 3,000 | 27.2 | 16.9 | 10.2 | 1.6 |
| 5,000 | 112 | 43.2 | 29.3 | 1.5 |
| 8,100 | 121 | 118 | 89.1 | 1.3 |
| 10,000 | 576 | 190 | 152 | 1.3 |

: Times in milliseconds, measured in turn in one session (median of 7 runs).

The gain depends on how far the doubled number of bits lay above what was needed: 8,100 steps need 16,220 bits, just below 16,384, and gain almost nothing. The time for 60 steps fell for another reason, too: a whole number such as the 4 and the 1 in the formula is no longer rounded, since it always fits. What remains on short numbers is the work around
the arithmetic. A trial that gives up is lost time, at most that of one more run with 64 bits: $\mathrm e^x$ for the $x$ after 5,000 steps takes 120 ms instead of 113. The constants of section 8.6 did not change.

## After Toom-Cook 3 between Karatsuba and the transform

Between 3,200 and about 77,000 bits, integers are now multiplied by Toom and Cook's method with three parts: five products of a third of the length instead of nine. An earlier, simple version had gained nothing below 250,000 bits. This one follows the sequence of steps of Bodrato [-@Bodrato2007], divides by 3 with multiplications only,
does the whole interpolation in one pass, keeps the few bits by which the sums exceed a third of the length out of the recursion, and takes numbers of unequal length, as long as the shorter one has a third part. Below 3,200 bits Karatsuba's method stays.

| Bits | product, before | now | square, before | now | quotient, before | now |
|---:|---:|---:|---:|---:|---:|---:|
| 13,314 | 16 | 12 | 11 | 9 | 29 | 29 |
| 33,285 | 75 | 56 | 49 | 36 | 133 | 125 |
| 66,569 | 180 | 160 | 130 | 104 | 409 | 364 |
| 133,137 | 379 | 379 | 273 | 274 | 1,195 | 1,053 |

: Times in microseconds, the least of 1,200 runs. The factors differ in length by about 2%; the quotient is that of the product by one of them.

| Places | $\sqrt2$ | $\mathrm e$ | $\log 2$ | $\pi$ | $\sin1$ | $\arctan\frac13$ |
|:---|---:|---:|---:|---:|---:|---:|
| 10,000, before | 0.378 | 2.04 | 7.43 | 11.6 | 2.61 | 11.4 |
| now | 0.346 | 1.77 | 6.71 | 10.1 | 2.21 | 9.96 |
| 100,000, before | 9.17 | 31.8 | 178 | 273 | 40.2 | 270 |
| now | 8.03 | 30.2 | 166 | 252 | 38.4 | 249 |

: Times in milliseconds, the least of 36 runs for 10,000 places and of 12 for 100,000, both versions in turn in one session. The times cannot be compared with those of earlier sections, which are medians of single processes.

At 1,000 places nothing changes. The code agrees with GMP on 170,000 rounds, a part of them with the transform switched off. At this point GMP was still two to three times as fast on numbers of up to some 6,000 bits, where no better method helps, only a faster innermost loop.

## After the innermost loops are written in assembly

All these methods end in two loops: the sum of two numbers, and the product of a number and one digit of 64 bits, added to a third. C++ has no name for the carry of the processor, and the compiler kept it in a register, so each digit waited for the one before: 2.8 cycles for a digit, in both loops. They are now written in assembly for ARM64,
four digits at a time. The product adds the lower halves of the four products first and the upper halves with the incoming carry after that, so that only the second row waits for the four digits before. The sum takes 0.8 cycles for a digit and the product 1.2 (GMP: 0.8 and 1.6). The additions inside of Toom and Cook's method use the same loops.

| Bits | product, before | now | GMP | square, before | now | GMP | quotient, before | now | GMP |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 13,314 | 12 | 6 | 6 | 9 | 5 | 5 | 29 | 13 | 16 |
| 33,285 | 56 | 25 | 22 | 36 | 20 | 18 | 125 | 56 | 65 |
| 66,569 | 160 | 72 | 62 | 106 | 56 | 48 | 364 | 166 | 180 |
| 133,137 | 378 | 205 | 167 | 274 | 161 | 133 | 1,052 | 476 | 470 |
| 266,274 | 782 | 569 | 338 | 562 | 451 | 246 | 2,925 | 1,357 | 1,113 |

: Times in microseconds, the least of 900 runs, and of 1,000 for GMP. "Before" is the state of section 8.8.

With faster loops the simple methods last longer: Karatsuba's method starts at 1,800 bits (3,600 for squares), that of Toom and Cook at 5,800, and the transform, whose own loops are as before, only at some 320,000 to 380,000 bits.

| Task | Size | before | now | iRRAM | now / iRRAM |
|:---|---:|---:|---:|---:|---:|
| Logistic map, steps | 60 | 0.289 | 0.274 | 0.084 | 3.3 |
| | 1,000 | 3.31 | 3.24 | 1.24 | 2.6 |
| | 3,000 | 16.4 | 13.6 | 10.3 | 1.3 |
| | 10,000 | 161 | 100 | 149 | 0.7 |
| $\sqrt2$, places | 1,000 | 0.106 | 0.109 | 0.128 | 0.9 |
| | 10,000 | 0.432 | 0.306 | 0.251 | 1.2 |
| | 100,000 | 8.46 | 5.12 | 2.11 | 2.4 |
| $\mathrm e$ | 1,000 | 0.275 | 0.266 | 1.34 | 0.2 |
| | 10,000 | 2.05 | 1.66 | 38.5 | 0.04 |
| | 100,000 | 31.8 | 25.2 | 1,770 | 0.01 |
| $\log2$ | 1,000 | 0.708 | 0.690 | 1.27 | 0.5 |
| | 10,000 | 7.34 | 5.39 | 28.8 | 0.2 |
| | 100,000 | 168 | 114 | 826 | 0.1 |
| $\sin1$ | 1,000 | 0.314 | 0.293 | 0.488 | 0.6 |
| | 10,000 | 2.49 | 1.71 | 15.3 | 0.1 |
| | 100,000 | 39.7 | 30.5 | 5,452 | 0.01 |
| $\arctan\frac13$ | 1,000 | 0.962 | 0.913 | 0.434 | 2.1 |
| | 10,000 | 10.7 | 7.02 | 20.7 | 0.3 |
| | 100,000 | 252 | 170 | 2,504 | 0.07 |
| $\pi$ | 1,000 | 0.894 | 0.829 | 0.286 | 2.9 |
| | 10,000 | 10.7 | 7.00 | 4.23 | 1.7 |
| | 100,000 | 255 | 171 | 112 | 1.5 |

: Times in milliseconds, measured in turn in one session (median of 11 processes, of 5 for 100,000 places). $\pi$ is computed in the proven way here (section 7.2).

On 10,000 steps of the logistic map `precise` is ahead of iRRAM for the first time, with integers that are about as fast at this length as those of GMP, which iRRAM uses. On short numbers the work around the arithmetic remains. The large differences for $\mathrm e$, $\log 2$ and $\sin 1$ are due to binary splitting, as in section 8.5.
The code agrees with GMP on 194,000 rounds, 13,000 of them with the loops in C++, for processors without loops in assembly. Those for x86-64 were written later; they are tested in the same way, under emulation, but their speed has not been measured.

## After the transform computes with doubles

The transform of section 8.5 multiplies whole numbers of 64 bits, of which this processor starts two in a cycle; its vector units start eight products of doubles, each with an addition. The library FLINT [@FLINT] shows how to use them, and we follow its idea: the transform is done modulo three primes just below $2^{50}$, and the coefficients of
the product are found from the three remainders. A digit is then a whole limb of 64 bits. Doubles are used here as whole numbers, and **nothing is rounded in the result**: fused multiply-add gives the error of a product exactly, and a remainder is exact as long as no number reaches $2^{53}$. That none does follows from bounds for each step, which are written down in the
program (`runtime/transform_fp.h`).

The bounds are proved in Lean (`proofs/EdoxaProofs/Doubles.lean`), from what the processor promises: a relative error of $2^{-53}$, no error for whole numbers up to $2^{53}$, and one rounding for a fused multiply-add. In units of the prime $p$, no number is above 4.6 on the way forward, and none above 8 on the way back. So the program with doubles gives, modulo $p$, what the same program gives with whole numbers of any size, without rounding or reducing; and the limbs made of the three remainders, with their carries, are those of the product. One step is still a hypothesis there: that the program with whole numbers gives the coefficients of the product, which is the algebra of the transform. The model and the C++ code gave the same 4,032 doubles, for lengths of 16 to 192.

| Bits | product, before | now | GMP | square, before | now | GMP |
|---:|---:|---:|---:|---:|---:|---:|
| 66,569 | 72 | 73 | 63 | 56 | 57 | 49 |
| 98,268 | 130 | 94 | – | 102 | 71 | – |
| 133,137 | 206 | 196 | 167 | 161 | 146 | 133 |
| 266,274 | 569 | 380 | 331 | 451 | 278 | 241 |
| 1,109,474 | 3,408 | 1,670 | 1,654 | 2,437 | 1,195 | 1,194 |

: Times in microseconds, the least of 300 runs or more. "Before" is the state of section 8.9.

The new transform starts at about 58,000 bits. Its time grows in steps, since its length is $2^m$ or $3\cdot2^m$: for lengths that suit it, it is faster than GMP. A product of two numbers of 16,384 limbs, a million bits, takes 1.1 ms, and one of GMP 1.7 ms.

| 100,000 places | before | now | iRRAM | now / iRRAM |
|:---|---:|---:|---:|---:|
| $\sqrt2$ | 5.11 | 4.25 | 2.08 | 2.0 |
| $\mathrm e$ | 25.3 | 18.9 | 1,743 | 0.01 |
| $\log2$ | 115 | 90.6 | 829 | 0.1 |
| $\sin1$ | 30.3 | 21.3 | 5,472 | 0.004 |
| $\arctan\frac13$ | 169 | 125 | 2,491 | 0.05 |
| $\pi$ | 172 | 127 | 112 | 1.1 |

: Times in milliseconds, measured in turn in one session (median of 5 processes).

For 10,000 places and for the logistic map nothing changes, since the numbers are too short. Long quotients remained a weakness: for a divisor of 1,109,474 bits Edoxa took 9.5 ms and GMP 5.3 (see section 8.11). The code agrees with GMP on 183,000 rounds, and on products of numbers of up to 33 million bits all of which are 1. Other processors keep the transform of section 8.5.

## After long quotients are divided by Newton's method

Division by halves makes many products of all lengths, among them many that are too short for the transform. For long numbers the quotient is now found with the inverse of the divisor, and that by Newton's method [@BrentZimmermann2010]: from an approximation $x_1$ of half the length to $1/d$ follows $x = x_1 - x_1(d x_1 - 1)$ of the whole length, with an
error of about the square of the former. Two properties of the transform make this fast. It gives products modulo $B^L-1$ by nature, with $B=2^{64}$. Since $d x_1$ is known to be close to a power of $B$, and the remainder of a division is known to be short, $L$ need only be as large as what is *not* known, which halves the
length of these transforms. And $x_1$, the inverse and the divisor each occur in several products, but are transformed only once. The quotient is computed in blocks, whose number, mostly two or three, is chosen by an estimate of the time; then the inverse needs only the length of a block.

Each block of the quotient is wrong by less than 7 at first. The remainder shows how much is missing, so that **quotient and remainder are exact**. This is proved in Lean (`proofs/EdoxaProofs/Newton.lean`), for a model with all that the program cuts off and with products of which only the rest modulo $B^L-1$ is known: the inverse $x$ of a number $d$ of $k$ limbs satisfies $|dx-B^{2k}|\le2B^k$, the lengths $L$ are large enough to
see each error with its sign, and after the correction of the last block the result is that of the division. The model and the C++ code gave the same limbs for 120 random inverses and blocks of up to 4,000 limbs. The arithmetic on limbs is not proved but tested, and so is the algebra of the transforms.

| Bits | quotient, before | now | GMP |
|---:|---:|---:|---:|
| 66,569 | 166 | 142 | 179 |
| 133,137 | 456 | 333 | 472 |
| 266,274 | 1,159 | 686 | 1,092 |
| 1,109,474 | 9,547 | 4,444 | 5,350 |

: Times in microseconds, the least of 300 runs or more, for a dividend of twice the length. "Before" is the state of section 8.10.

The method is used from 65,000 to 80,000 bits on for a dividend of twice the length, and earlier for longer ones. At 32,767 limbs, two million bits, a quotient takes 6.3 ms, and one of GMP 10.3.

| 100,000 places | before | now | iRRAM | now / iRRAM |
|:---|---:|---:|---:|---:|
| $\sqrt2$ | 4.23 | 3.36 | 2.08 | 1.6 |
| $\mathrm e$ | 18.8 | 17.1 | 1,727 | 0.01 |
| $\log2$ | 89.9 | 87.4 | 834 | 0.1 |
| $\sin1$ | 21.0 | 19.1 | 5,448 | 0.004 |
| $\arctan\frac13$ | 125 | 119 | 2,507 | 0.05 |
| $\pi$ | 127 | 121 | 112 | 1.1 |

: Times in milliseconds, measured in turn in one session (median of 5 processes).

Nothing changes for 10,000 places. The code agrees with GMP on several hundred thousand rounds, with two compilers and on both families of processors (x86-64 under emulation), among them 3,500 with numbers of up to 20,000 limbs. The method serves both transforms.

## Against earlier LRT

On 60 steps, `precise` takes 0.3 ms here, where the tail-recursive LRT of 2014 reports 120 ms. The computers are more than twelve years apart and the method is another one, so this is no measure of progress in LRT. The ratio to
iRRAM on the same computer is more telling: 73 there and 4 here.

## The type `creal` on classic algorithms

The sections before measure `precise`, mostly on one loop and some constants. A program in Edoxa would use `creal` (section 9.1), whose numbers can be kept, passed on and asked again. Here it runs against iRRAM on twelve classic algorithms, and the integers below it, the type `integer`, run against GMP on eight. The two programs of a pair do the same steps, but for one comparison named below, and all their answers agree to the places asked for.

**What was done for short numbers.** At first `creal` was 15 times slower than iRRAM on Ackermann's function with a real argument, where there is hardly any arithmetic, but one test for each call. Three things changed that:

- *Constants are fractions.* As long as numerator and denominator are short, $+$, $-$, $\cdot$ and $/$ of two fractions give a fraction, and no node of a graph.
- *Each number has a first ball.* It has 64 bits and is computed when the number is made, for the four operations, `min`, `max`, `sqrt` and $\pi$. `rtest` asks it first, and only if it does not decide does a run begin. Making a number with `sqrt` in it and testing it takes 150 ns instead of 3,800.
- *Such answers are not written down.* Section 9.1 says that the first run which decides a test settles what it offers. For a test that the first ball decides this is not needed.

**Why the third is right.** The first ball depends only on how the number is made, not on the bits of a run or on what other processes have found, so each run gets the same answer from it. In Lean it is proved for a model (`proofs/EdoxaProofs/Tests.lean`) that all runs of a goal that come to an end give the same number, in whatever order several processes run it, and that it is a number which the goal gives with right answers. It is also proved that the first balls hold their numbers. A counterexample, proved too, shows the limit: a ball left by an earlier request may *not* be used in this way, or one goal gives two numbers. That a goal depends on nothing but the answers of its tests is assumed; the compiler checks that it only computes.

**What was done for long loops.** In a first race the harmonic sum and the nested roots took 5.3 times as long as in iRRAM, and Muller's recurrence 2.9 to 4.4 times. Three causes were found:

- *Runs with few bits used long integers.* Twenty places after 100,000 steps take about 100 bits. Now a run with up to 120 bits computes in machine numbers, also `sqrt`, `min` and `max`, and gives the same balls to the last bit as the long integers. So the proofs of section 7.2 hold for it as before. The two were compared on 11 million random operations and on 12,000 numbers of random graphs.
- *Quotients had digits that mean nothing.* A quotient was computed with all bits of the run, even if its operands had lost most of theirs. Now it gets as many as the less exact operand is good for, and 34 more, of which rounding leaves 32 for the error. The proof of division holds for any number of digits.
- *Too many runs.* For Muller's recurrence the trial run of section 8.7 is misled, since with meaningless numbers the recurrence goes to 100, where errors shrink. Then the bits were doubled from 97 up to 6,208 for 1,000 steps. Now each run of a graph notes how far it came. The steps that the last bits have won tell how many bits the rest takes, but never more than eight times as many are tried. Such a proposal is an arbitrary number in the theorem on the loop, as the result of the trial run is.

**The algorithms with real numbers.** *Ackermann 2* and *3* are $A(2,x)$ and $A(3,x)$ for a real number $x$, where $x=0$ is found by a test between $\frac14$ and $\frac34$. The *harmonic sum* is $1+\frac12+\dots+\frac1n$. *Nested roots* are $\sqrt{n+\sqrt{(n-1)+\cdots}}$. *Sorting* merges $n$ square roots, with `rtest` as its comparison; the program for iRRAM uses `<`, which is allowed, since no two are equal. *Simpson* integrates $\mathrm e^{-x^2}$ from 0 to 1 with $2n$ pieces. The *logistic map* is that of the introduction. *Muller* is $x_{k+1}=108-(815-1500/x_{k-1})/x_k$ from $4$ and $\frac{17}4$, a recurrence of the kind that J.-M. Muller devised and Kahan discusses [@Kahan2005]: the limit is 5, but with floating-point numbers of any fixed length it is 100, for an error grows by a factor of about 20, or 4.3 bits, with each step. *Hilbert matrix* solves $Hx=(1,\dots,1)$ by elimination. *Newton* computes $\sqrt2$, *Gauss and Legendre* $\pi$ by the arithmetic-geometric mean [@Brent1976; @Salamin1976], and *Functions* is $\exp(\sin\sqrt2)+\log(1+\arctan\sqrt3)$. Where the size is not a number of places, 20 places are asked for, 5 for Ackermann's function.

```{=latex}
\begin{figure}[htbp]
\centering
\begin{tikzpicture}
\begin{groupplot}[group style={group size=1 by 2, vertical sep=1.8cm}, race plot]
\nextgroupplot[xmin=0.1, xmax=10, ymin=0.4, ymax=12.6, y dir=reverse, height=7.44cm,
  ytick={1,...,12}, yticklabels={{Ackermann 2},{Ackermann 3},{Harmonic sum},{Nested roots},{Sorting},{Simpson},{Logistic map},{Muller},{Hilbert matrix},{Newton},{Gauss and Legendre},{Functions}}, xlabel={time of \texttt{creal} / time of iRRAM}]
\draw[thick, black!60] (axis cs:1,0.4) -- (axis cs:1,12.6);
\draw[black!30, line width=1.2pt] (axis cs:1.931,1) -- (axis cs:2.989,1);
\draw[black!30, line width=1.2pt] (axis cs:1.684,2) -- (axis cs:2.889,2);
\draw[black!30, line width=1.2pt] (axis cs:1.391,3) -- (axis cs:2.160,3);
\draw[black!30, line width=1.2pt] (axis cs:0.722,4) -- (axis cs:0.864,4);
\draw[black!30, line width=1.2pt] (axis cs:0.281,5) -- (axis cs:0.798,5);
\draw[black!30, line width=1.2pt] (axis cs:1.023,6) -- (axis cs:4.155,6);
\draw[black!30, line width=1.2pt] (axis cs:0.570,7) -- (axis cs:1.728,7);
\draw[black!30, line width=1.2pt] (axis cs:0.869,8) -- (axis cs:1.580,8);
\draw[black!30, line width=1.2pt] (axis cs:0.401,9) -- (axis cs:1.587,9);
\draw[black!30, line width=1.2pt] (axis cs:0.636,10) -- (axis cs:1.010,10);
\draw[black!30, line width=1.2pt] (axis cs:0.775,11) -- (axis cs:1.128,11);
\draw[black!30, line width=1.2pt] (axis cs:0.234,12) -- (axis cs:1.312,12);
\addplot[small size] coordinates {(1.931,1) (1.684,2) (1.391,3) (0.722,4) (0.798,5) (1.023,6) (1.414,7) (1.580,8) (0.401,9) (0.753,10) (0.775,11) (1.312,12)};
\addplot[middle size] coordinates {(2.250,1) (2.241,2) (1.956,3) (0.840,4) (0.764,5) (3.231,6) (1.728,7) (1.240,8) (1.096,9) (0.636,10) (1.088,11) (0.773,12)};
\addplot[large size] coordinates {(2.989,1) (2.889,2) (2.160,3) (0.864,4) (0.281,5) (4.155,6) (0.570,7) (0.869,8) (1.587,9) (1.010,10) (1.128,11) (0.234,12)};
\nextgroupplot[xmin=0.1, xmax=10, ymin=0.4, ymax=8.6, y dir=reverse, height=5.36cm,
  ytick={1,...,8}, yticklabels={{Ackermann 3},{Ackermann 4},{Logistic map},{Factorial},{Fibonacci},{Machin},{Lucas and Lehmer},{Euclid}}, xlabel={time of \texttt{integer} / time of GMP}]
\draw[thick, black!60] (axis cs:1,0.4) -- (axis cs:1,8.6);
\draw[black!30, line width=1.2pt] (axis cs:0.227,1) -- (axis cs:0.353,1);
\draw[black!30, line width=1.2pt] (axis cs:0.400,2) -- (axis cs:6.300,2);
\draw[black!30, line width=1.2pt] (axis cs:0.605,3) -- (axis cs:1.636,3);
\draw[black!30, line width=1.2pt] (axis cs:3.250,4) -- (axis cs:3.879,4);
\draw[black!30, line width=1.2pt] (axis cs:3.176,5) -- (axis cs:4.096,5);
\draw[black!30, line width=1.2pt] (axis cs:2.154,6) -- (axis cs:3.238,6);
\draw[black!30, line width=1.2pt] (axis cs:1.120,7) -- (axis cs:2.087,7);
\draw[black!30, line width=1.2pt] (axis cs:1.364,8) -- (axis cs:4.952,8);
\addplot[small size] coordinates {(0.227,1) (0.400,2) (1.636,3) (3.250,4) (3.231,5) (2.154,6) (2.087,7) (1.364,8)};
\addlegendentry{small size}
\addplot[middle size] coordinates {(0.234,1) (6.300,2) (0.724,3) (3.879,4) (4.096,5) (3.238,6) (1.495,7) (4.350,8)};
\addlegendentry{middle size}
\addplot[large size] coordinates {(0.353,1) (0.605,3) (3.512,4) (3.176,5) (2.184,6) (1.120,7) (4.952,8)};
\addlegendentry{large size}
\end{groupplot}
\end{tikzpicture}
\caption{The time of Edoxa divided by that of iRRAM (above) and of GMP (below), on a logarithmic scale. Left of the line Edoxa is faster. The three sizes of each problem are those of the two tables, from the smallest to the largest; Ackermann 4 has only two.}
\label{fig:race}
\end{figure}
```

| Task | Size | `creal` | iRRAM | `creal` / iRRAM |
|:---|---:|---:|---:|---:|
| Ackermann 2, argument | 20 | 0.056 | 0.029 | 1.9 |
|  | 40 | 0.090 | 0.040 | 2.2 |
|  | 80 | 0.275 | 0.092 | 3.0 |
| Ackermann 3, argument | 2 | 0.032 | 0.019 | 1.7 |
|  | 3 | 0.065 | 0.029 | 2.2 |
|  | 4 | 0.208 | 0.072 | 2.9 |
| Harmonic sum, terms | 1,000 | 0.267 | 0.192 | 1.4 |
|  | 10,000 | 2.23 | 1.14 | 2.0 |
|  | 100,000 | 23.4 | 10.8 | 2.2 |
| Nested roots, roots | 100 | 0.078 | 0.108 | 0.72 |
|  | 1,000 | 0.336 | 0.400 | 0.84 |
|  | 10,000 | 2.85 | 3.29 | 0.86 |
| Sorting, numbers | 100 | 0.150 | 0.188 | 0.80 |
|  | 1,000 | 1.28 | 1.68 | 0.76 |
|  | 10,000 | 15.6 | 55.5 | 0.28 |
| Simpson, double pieces | 10 | 0.487 | 0.476 | 1.0 |
|  | 100 | 4.19 | 1.30 | 3.2 |
|  | 1,000 | 39.4 | 9.49 | 4.2 |
| Logistic map, steps | 100 | 0.188 | 0.133 | 1.4 |
|  | 1,000 | 2.15 | 1.25 | 1.7 |
|  | 10,000 | 85.2 | 150 | 0.57 |
| Muller, steps | 100 | 0.384 | 0.243 | 1.6 |
|  | 1,000 | 6.69 | 5.40 | 1.2 |
|  | 10,000 | 1,127 | 1,296 | 0.87 |
| Hilbert matrix, rows | 10 | 0.057 | 0.142 | 0.40 |
|  | 20 | 0.936 | 0.854 | 1.1 |
|  | 40 | 21.1 | 13.3 | 1.6 |
| Newton, places | 50 | 0.055 | 0.073 | 0.75 |
|  | 1,000 | 0.117 | 0.184 | 0.64 |
|  | 10,000 | 1.72 | 1.71 | 1.0 |
| Gauss and Legendre, places | 50 | 0.093 | 0.120 | 0.78 |
|  | 1,000 | 0.260 | 0.239 | 1.1 |
|  | 10,000 | 3.10 | 2.75 | 1.1 |
| Functions, places | 50 | 0.509 | 0.388 | 1.3 |
|  | 1,000 | 1.49 | 1.92 | 0.77 |
|  | 10,000 | 16.9 | 72.3 | 0.23 |

: Real numbers. Times in milliseconds, without the start of the programs, on an Apple M3 Max on 2026-12-30: the median of 7 processes, the two programs in turn.

Figure \ref{fig:race} shows both tables. `creal` is faster in 14 of the 36 cases. The factor lies between 0.23 and 4.2, with a geometric mean of 1.15.

- *Loops with short numbers* are where iRRAM leads: by 2.2 for 100,000 terms of the harmonic sum, by up to 3.0 for Ackermann's function. `creal` makes a node for each operation and keeps it; iRRAM computes and forgets. The nested roots and sorting go to `creal` (0.72 to 0.86, and 0.28 for 10,000 numbers).
- *Simpson's rule* is the worst case, 4.2. Its loop computes 2,001 exponentials with few places, and `exp` with few places is slow in Edoxa. That is the next thing to improve.
- *Loops with long numbers* are even or better: 0.57 for 10,000 steps of the logistic map, 0.87 for as many of Muller's recurrence.
- *Functions with many places go to `creal`*: 0.23 for 10,000 places. This is binary splitting (section 8.4). Newton's method and the arithmetic-geometric mean, which are products, quotients and roots of long numbers, are about even.

The graph costs memory. At its peak the process of `creal` held 47 MB for 100,000 terms of the harmonic sum, 42 for sorting 10,000 numbers, 15 for 10,000 steps of Muller's recurrence and 11 for as many of the logistic map; that of iRRAM held 2, 9, 3 and 2.

**The algorithms with whole numbers.** *Ackermann 3* is the naive recursion for $A(3,n)$. *Ackermann 4* starts from $A(2,k)=2k+3$ and reaches $A(4,2)$, a number of 19,729 digits. The *logistic map* is an exact fraction, whose length doubles with each step. *Factorial* multiplies by one factor after the other, *Fibonacci* adds $n$ times. *Machin* is his formula for $\pi$ in fixed point. *Lucas and Lehmer* is their test of $2^n-1$, and *Euclid* his algorithm for $3^n$ and $2^{3n/2}$.

| Task | Size | `integer` | GMP | `integer` / GMP |
|:---|---:|---:|---:|---:|
| Ackermann 3, argument | 5 | 0.223 | 0.983 | 0.23 |
|  | 7 | 3.22 | 13.8 | 0.23 |
|  | 9 | 78.2 | 221 | 0.35 |
| Ackermann 4, argument | 1 | 0.002 | 0.005 | 0.40 |
|  | 2 | 60.1 | 9.53 | 6.3 |
| Logistic map, steps | 10 | 0.018 | 0.011 | 1.6 |
|  | 16 | 0.370 | 0.511 | 0.72 |
|  | 20 | 7.40 | 12.2 | 0.60 |
| Factorial, factors | 100 | 0.013 | 0.004 | 3.2 |
|  | 1,000 | 0.128 | 0.033 | 3.9 |
|  | 10,000 | 9.77 | 2.78 | 3.5 |
| Fibonacci, sums | 1,000 | 0.042 | 0.013 | 3.2 |
|  | 10,000 | 0.684 | 0.167 | 4.1 |
|  | 100,000 | 46.7 | 14.7 | 3.2 |
| Machin, places | 100 | 0.028 | 0.013 | 2.2 |
|  | 1,000 | 0.489 | 0.151 | 3.2 |
|  | 10,000 | 30.0 | 13.8 | 2.2 |
| Lucas and Lehmer, bits | 500 | 0.167 | 0.080 | 2.1 |
|  | 2,000 | 2.74 | 1.83 | 1.5 |
|  | 8,000 | 74.1 | 66.2 | 1.1 |
| Euclid, power | 100 | 0.015 | 0.011 | 1.4 |
|  | 1,000 | 0.174 | 0.040 | 4.3 |
|  | 10,000 | 4.16 | 0.839 | 5.0 |

: Whole numbers. Times in milliseconds, measured as in the table before.

GMP is faster in 17 of the 23 cases, and the geometric mean is 1.6. `integer` wins where numbers stay short, since one of up to 64 bits needs no memory of its own (Ackermann 3, 0.23 to 0.35), and where long numbers are multiplied (logistic map, 0.60 for 20 steps). It loses most, by a factor of up to 6.3, where a long number meets a short one or is changed a little many times, as in Ackermann 4, the factorial, Fibonacci's numbers and Euclid's algorithm. The programs for GMP change such a number in place there, while in Edoxa each result is a new number.

What follows for the main aim: what is left to gain in `creal` lies in `exp` and its relatives with few places, and in the memory of the graph, not in the arithmetic of long numbers.

# Towards a native part of the language

The real numbers began as four library modules, and two declarations of the compiler that were made for them. What should "native" mean?

**What is native already.** `incomparable` is part of the language and `repeats` part of the compiler. They could not have been written as a library, and they are what makes a real number behave like one: it
cannot be compared by accident, and cannot be computed with effects.

**What need not become native.** The grammar of LRT. `cons`, `tail` and `rtest` are ordinary names with ordinary types, and the grammar of the papers [@Lucatero2012] is available through the module without a change to that of Edoxa. New keywords would break
existing programs. Section 9.3 shows what the compiler does instead.

**What should become native**, in this order, and now is:

1. *The integers.* Done, as described in sections 8.2 and 8.5. The alternative was to use GMP, which is still 1.6 to 4.5 times faster on long numbers. It would bring a dependency under the LGPL into a runtime that builds without it.
2. *The operations of a ball in the runtime.* Done, as described in section 8.3. The precision is still a clause that is looked up in each operation. To make it a field of the process would save about 5% on short numbers, so we left it.
3. *Literals.* Done. `precise 4 * X * (precise 1 - X)` can now be written `4 * X * (1 - X)`. Where the type `precise` is expected, the compiler reads `4` as an exact integer, and `0.1` as $1/10$ and not as the nearest floating-point number. The module says so with `literals precise, decimal.`, which names the two functions that make such numbers, and any module can do the same for a type of its own. The rule for overloading is simple: a literal is an `int` or a `real` wherever that reading is possible, so programs that were right before keep their meaning.
4. *Printing.* Done. `print` shows the answer of `approximate` as `1.41421356 +- 5e-9`: a number and an error of one digit at its last place, rounded up, so that the interval lies inside of what is shown. Digits that are certain one by one would not do, since the numbers just below and just above 1 have none in common. An exact answer is shown without an error, as `5` or `3/8`.

**What LRT is for, then.** It keeps two tasks. It is the *specification*: a native `precise` has to give, for each program written with `rtest`, only answers that the relational reading of the program allows. And it is the *reference implementation*: slow, close to the papers, and usable to
test the fast one. The adequacy theorem would then be proved for `lrt`, and `precise` related to it by an argument about intervals, instead of being proved from nothing.

**A choice.** Counterexample $M$ of section 7.3 would disappear if `cons` ran its goal only when more than $[a,b]$ is asked for. This needs numbers that are computed on demand *and* remembered. It would bring Edoxa closer to LRT, and might make a by-value semantics unnecessary. Section 9.3 does this, as a change of LRT itself.

## Numbers that can be kept

A `precise` is a ball with a fixed number of bits and has no meaning outside of `approximate`. So $\sqrt2$ could not be made in one place, put into a list, and asked for 50 digits in another. The type `creal` can: `X = sqrt (creal 2) + exp (creal 1)` computes nothing, and `digits X 50` does.

Such a number is a graph of operations. A node that is used twice must be computed once, or the logistic map would take time $2^n$. So each node has a slot for the ball that was found last, with its number of bits, and a second one for trial runs, whose balls prove nothing. A request puts the nodes into an order in which operands come first and runs through them with more and more bits, as `approximate` does. Afterwards
only the numbers that were asked for keep their ball.

| Steps of the logistic map | `precise` | `creal` | ratio |
|---:|---:|---:|---:|
| 60 | 0.26 | 0.45 | 1.7 |
| 1,000 | 3.4 | 5.9 | 1.7 |
| 3,000 | 17 | 28 | 1.6 |
| 10,000 | 189 | 238 | 1.26 |

: Times in milliseconds, with the making of the graph (median of 7 runs).

The table is from the first version; section 8.13 has newer times, against iRRAM and on more algorithms.

This is an old idea, as in the numbers of Boehm and others (section 10). What it adds here is the trial run with its own slots, processes that share a number safely, and the proof (section 7.2). The price is memory for each operation, as long as the number is kept; a long loop can be made one node with `number G`. This also answers a part of the open choice above: numbers that are computed on demand and remembered exist now, but not for LRT.

A goal inside of such a number may use `rtest`, and then several numbers are right answers. The first version made these choices anew in each run, so that one and the same number was $1.73205$ when asked for 5 digits, and $1.41421\ldots$ when asked for 40. The proof did not
show this, for it assumes that a node has one value. Now the first run that decides a test settles which answers it offers, and every later run offers the same ones.

## When to stop

We would call the type native in earnest when the logistic map is within a small factor of iRRAM, and when the soundness statement has a complete proof. With a factor of 0.7 to 3.3 the first condition is met. The second is met for the four operations, `min`, `max`, `sqrt`, the comparisons, `limit` and the loop of `approximate` (section 7), for the graphs of `creal`, for `exp`, `log`, `sin`, `cos`, `arctan` and $\pi$, and for `from_exact` of numbers made from rationals and square roots. What is left are the gaps named in section 7.2, above all that a model is compared with the code, and not proved equal to it.

## A language in which the two meet

LRT and `precise` can become one language. A prototype of the evaluation came first; since then the constructs, and the memory for choices, have become part of the library and then of the language; soundness, coherence and completeness are proved in Lean for a model (section 7.1), and we have not yet searched the literature for each of the four changes.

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

# Related work

Exact real arithmetic has been programmed in several styles. Numbers as functions from a precision to an approximation go back to Boehm, Cartwright, Riggle and O'Donnell [-@Boehm1986]; Lester's
program is a short descendant whose algorithms were validated in PVS [@Lester2012], and Boehm's later interface adds a partial decision of equality for the numbers of a calculator [@Boehm2020]. Di Gianantonio treats the reals as an abstract data type in an extension of
PCF [@DiGianantonio1999]. Bauer and Kavkler derive an implementation from a specification with RZ [@BauerKavkler2008]. iRRAM made the restarting of a whole computation practical in C++ [@Mueller2001], and has multi-valued tests as well. Arb shows how fast balls can be, but leaves the choice of precision to
its caller [@Johansson2017]. 

Three younger languages have the real numbers built in. *Marshall* describes a number by two predicates, as section 9.4 shows, and has quantifiers over intervals besides, which we have not [@Marshall]. It says what a number is and leaves the way to it to the system; we took the idea of the cut and gave up the second predicate, so the
programmer has to supply a test that ends. *ERC* is imperative, with multi-valued tests, a semantics by powerdomains and a Hoare logic [@Park2024]. *Clerical* is imperative too, with limits and a guarded case [@BauerParkSimpson2024]: of several guards, each of which may run for ever, one that holds is chosen. That is more general than `rtest`, but the guards have to run
side by side. ERC and Clerical come with a logic for proving programs right. LRT in Edoxa has none: our proofs in Lean are about the language, and about single programs such as the cut.

What we have not found elsewhere, without having searched systematically, is the combination of the redundant test as a relation in a logic programming language with a compiler that refuses equality and effects.

# Conclusion

LRT was designed to be sequential and to have a clear meaning. In Edoxa its test becomes what it is in the model, a relation, and takes one line. The effort went elsewhere: into finding the precision, into separating "unknown" from "false", and into a compiler that
refuses programs without a meaning. With `precise` the result can be used for real computations, though it is up to 3.3 times slower than iRRAM on the standard example with few steps, where 10,000 steps are faster, and at most about 3 times on the constants we tried; for $e$, $\log 2$ and $\sin 1$ it is faster (section 8.9). `creal`, whose numbers can be kept, takes 0.23 to 4.2 times the time of iRRAM on twelve classic algorithms, 1.15 times in the geometric mean, and more memory (section 8.13).

The weak points are plain. Soundness, coherence, completeness and conservativity over LRT are proved for a model of the amended language, not for the library, and a powerdomain semantics of the new constructs is missing. The correctness of `precise` is proved for a model of its four operations, square root, comparisons, `limit`, the loop of `approximate`, the graphs of `creal`, `exp`, `log`, `sin`, `cos`, `arctan`, $\pi$ and `from_exact`, not for the C++ code itself. The transcendental functions exist for `precise` and `creal`, not for LRT. And the speed of its integers on processors of the x86-64 family has not been measured.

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

For the constants, the functions of the same name are called once, with an absolute error of $10^{-D}$ for $D$ decimal places. The first tables were made with Edoxa at commit 741904f, those of section 8.2 with the commit that brings the new integers, those of section 8.3 with the commit after it, and those of section 8.4 with the commit that brings binary splitting, those of section 8.5 with the commit that brings the transform, those of section 8.6 with the commit that changes how `approximate` chooses the bits, those of section 8.8 with the commit that brings Toom-Cook 3, those of section 8.9 with the commit that brings the loops in assembly, and those of section 8.10 with the commit that brings the transform with doubles. The answer of `precise` is an interval of at most this width; iRRAM and Arb are asked for the corresponding number of bits.

The race of section 8.13 is in `edoxac/examples/race`: `race.py 7 --tex FILE` builds the programs, runs them, compares the answers, and writes the two tables and the points of the figure to `FILE`.

The programs of section 9.4 are in `edoxac/tests/creals_cut_test.edoxa`, and the prototype of the cut in `dokumentation/prototypes/cut`.

# References {-}
