---
title: "Adequacy of LRT in Edoxa: a draft of the statement"
date: "2026-12-28"
geometry: margin=2.4cm
fontsize: 11pt
colorlinks: true
---

*This is about the module `lrt`. For the amended language, soundness, coherence and completeness are proved in Lean since 2026-12-30: section 7.1 of `lrt-in-edoxa.pdf`.*

*Status: a draft to be discussed. The proofs are sketches; nothing is checked in Lean. Of section 6, examples 1 and 2 were run.*

## 1. The question

LRT is the language of J. R. Marcial-Romero and M. H. Escardó, *Semantics of a sequential language for exact real-number
computation* (Theoretical Computer Science, 2007), called [ME] here. Its theorem 5.10 says, for every closed term $M$ of ground
type, that the operational and the denotational meaning agree:
$$[M] = \lBrack M \rBrack .$$
The module `lrt` of Edoxa does not perform the reductions of [ME]. It runs a program with a *budget* of nested `cons`, stops where
too little is known, and starts again with twice the budget. What remains of the theorem? In short:

- **soundness** holds without any condition: each interval that Edoxa gives is one that LRT allows;
- **completeness** needs a condition: each run with a fixed budget must end. Without it there are counterexamples (section 6);
- **`evaluate`** follows one path only, so that it needs the strong convergence of [ME];
- numbers passed **by value**, as the programs of the library do, need one condition more. [ME] leaves call by value open.

## 2. LRT, as in [ME]

$\mathcal I$ is the domain of the closed intervals in $[-1,1]$ with $a \sqsubseteq b \iff b \subseteq a$ and $\bot = [-1,1]$. The
ends of $a$ are $\underline a \le \overline a$, and $ab = \mathrm{cons}_a(b)$. The terms are those of PCF with a type `I` and
$$\mathrm{cons}_a\,M, \qquad \mathrm{tail}_a\,M, \qquad \mathrm{rtest}_{l,r}\,M \quad (l < r).$$
Here $a$ is not a single point in $\mathrm{tail}_a$. Ground types denote Hoare powerdomains, $\lBrack \mathtt I \rBrack = \mathcal P^H \mathcal I$,
whose elements are the non-empty Scott-closed sets, and $\sigma \to \tau$ denotes the continuous functions.

## 3. Evaluation with a budget

For closed $M$ of ground type and $N \ge 0$ the relation $M \Downarrow_N v$ is defined inductively. The result $v$ is an interval, a
number, a truth value, or $\mathsf{stop}$ ("too little is known").

$$\begin{array}{lll}
\text{(C0)} & \mathrm{cons}_a M \Downarrow_0 a & \\
\text{(C1)} & \mathrm{cons}_a M \Downarrow_{N+1} ab & \text{if } M \Downarrow_N b \\
\text{(C2)} & \mathrm{cons}_a M \Downarrow_{N+1} a & \text{if } M \Downarrow_N \mathsf{stop} \\
\text{(T)} & \mathrm{tail}_a M \Downarrow_N \mathrm{tail}_a(b) & \text{if } M \Downarrow_N b \\
\text{(R1)} & \mathrm{rtest}_{l,r} M \Downarrow_N \mathsf{true} & \text{if } M \Downarrow_N b \text{ and } \overline b < r \\
\text{(R2)} & \mathrm{rtest}_{l,r} M \Downarrow_N \mathsf{false} & \text{if } M \Downarrow_N b \text{ and } l < \underline b \\
\text{(R3)} & \mathrm{rtest}_{l,r} M \Downarrow_N \mathsf{stop} & \text{if } M \Downarrow_N b \text{ and } \underline b \le l,\; r \le \overline b
\end{array}$$

The other rules are those of call-by-name PCF, with the same $N$ throughout: $(\lambda x.P)\,Q$ evaluates as $P[Q/x]$, $\mathrm Y P$ as
$P(\mathrm Y P)$, and the conditional evaluates its condition first. Everywhere except in (C2), $\mathsf{stop}$ of a part that is evaluated is
$\mathsf{stop}$ of the whole. So $\mathsf{stop}$ is not false, and the next `cons` around it ends it.

**What this models.** (C0) to (C2) are `cons` with `depth N`; $\mathsf{stop}$ is the error `too_little`, which ends the process in which `cons` runs its
goal. (R1) and (R2) are the two solutions of `rtest`; if both apply, both are results. `evaluate` runs budgets 16, 32, ..., 4096 and
takes $\bot$ for $\mathsf{stop}$.

## 4. From LRT to Edoxa

A term $M$ of ground type becomes a goal $M^\ast$ with one argument, its value. A variable of type `I` stands for a goal, not for a number:
this is call by name.

| LRT | Edoxa |
|---|---|
| $x$ of type `I` | a variable `X` of type `unit -> o` |
| $\mathrm{cons}_a\,M$ | `z\ cons [A1, A2] M* z` |
| $\mathrm{tail}_a\,M$ | `z\ sigma y\ (M* y, z = tail [A1, A2] y)` |
| $\mathrm{rtest}_{l,r}\,M$ | `s\ sigma y\ (M* y, rtest L R y s)`, with `left` for true |
| $\mathtt{if}\ B\ \mathtt{then}\ P\ \mathtt{else}\ Q$ | `z\ sigma s\ (B* s, ( s = left -> P* z ; Q* z ))` |
| $\lambda x.P$, and $P\,Q$ | `x\ P*`, and `P*` applied to the goal `Q*` |
| $\mathrm Y (\lambda f.P)$ | a predicate `f` whose clause is what $P$ gives |

**Assumption 0 (the implementation).** The solutions of `M*` with `depth N` are the $v \neq \mathsf{stop}$ with $M \Downarrow_N v$,
if one takes all solutions also inside of `cons`; and `M*` ends with `too_little` only if $M \Downarrow_N \mathsf{stop}$. In fact `cons` and `evaluate`
take the first solution of their goal only, which is one of these. This is a statement about the compiler, not to be proved here.

## 5. The statements

**Theorem 1 (soundness).** Let $M$ be closed of ground type. If $M \Downarrow_N v$ and $v \ne \mathsf{stop}$, then $v \in \lBrack M \rBrack$.

*Sketch.* Induction on the derivation. $\lBrack M \rBrack$ is closed downwards, so that (C0) and (C2), which only say less, are right. For (R1), if
$b \in \lBrack M \rBrack$ and $\overline b < r$, then $\mathsf{true} \in \lBrack \mathrm{rtest}_{l,r} M \rBrack$; (R2) likewise. $\beta$ and $\mathrm Y$ keep the
denotation.

**Definition.** $M$ is *budgeted* if for each $N$ every evaluation of $M$ with budget $N$ ends, whatever `rtest` answers. For
example, a recursion that gives a number and calls itself only inside of `cons` is budgeted.

**Lemma 2 (a larger budget says more).** Let $M$ be budgeted. If $M \Downarrow_N v \ne \mathsf{stop}$, then there is $v'$ with $M \Downarrow_{N+1} v'$ and
$v \sqsubseteq v'$; for numbers and truth values $v' = v$.

*Sketch.* Give the same answers in each `rtest`. They remain allowed, since intervals only shrink: $\overline{b'} \le \overline b < r$. What is evaluated
in addition lies inside of a `cons` that (C0) cut off; it ends, since $M$ is budgeted, and if it ends with $\mathsf{stop}$, (C2) gives the old interval.

**Theorem 3 (completeness).** Let $M$ be closed, budgeted and of type `I`. If $b \in \lBrack M \rBrack$ and $b_0 \ll b$, then there are $N$ and $c$ with
$M \Downarrow_N c$ and $b_0 \sqsubseteq c$. For the types of numbers and truth values: if $v \in \lBrack M \rBrack$, $v \neq \bot$, then $M \Downarrow_N v$ for some $N$.

*Sketch.* By theorem 5.10 of [ME] and since $b_0 \ll b$, there is a reduction $M \to^\ast \mathrm{cons}_a M'$ with $b_0 \sqsubseteq a$. It remains to show, for a single
step $M \to M'$ of [ME]: if $M' \Downarrow_N v \ne \mathsf{stop}$, then $M \Downarrow_{N'} v'$ for some $N'$ and $v' \sqsupseteq v$. This goes by cases on the
rules, with lemma 2 to bring the parts of a term to a common budget. Their rules (1) and (3) to (6) become identities between intervals, such as $(ab)c = a(bc)$.

**Corollary 4 (adequacy).** For closed, budgeted $M$ of type `I`, $\lBrack M \rBrack$ is the Scott closure of
$\{\bot\} \cup \{\, b \mid \exists N.\ M \Downarrow_N b \ne \mathsf{stop} \,\}$.

**Theorem 5 (`evaluate`).** Let $M$ be closed of type `I`, $\varepsilon > 0$ rational.

(a) If `evaluate M* Eps` gives `between Lo Hi`, then $[Lo, Hi] \in \lBrack M \rBrack$ and $Hi - Lo \le \varepsilon$. If $M$ denotes one number, i.e.
$\lBrack M \rBrack = \mathord\downarrow [x,x]$, then $Lo \le x \le Hi$.

(b) If $M$ is budgeted and strongly convergent ([ME], definition 6.5), and there were no largest budget, `evaluate M* Eps` would give an interval for each
$\varepsilon$, whichever answers `rtest` gives first.

*Sketch.* (a) is theorem 1. For (b) one needs, for each $\varepsilon$, an $N_0$ such that *every* $c$ with $M \Downarrow_N c$ and $N \ge N_0$ is no wider than $\varepsilon$: evaluations
branch finitely, so if there were wide results for arbitrarily large $N$, König's lemma would give one strategy that does not converge.
**This is the weakest of the sketches**: each budget is a new run, which may answer otherwise than the one before.

## 6. Why the conditions are needed

With $\mathsf{one} = \mathrm Y\,\mathrm{cons}_{[0,1]}$ and $\Omega = \mathrm Y(\lambda x.x)$:

1. **Not budgeted.** $M = \mathtt{if}\ \mathrm{rtest}_{0,1/2}(\mathrm{cons}_{[-1,-1/2]}\,\Omega)\ \mathtt{then}\ \mathsf{one}\ \mathtt{else}\ \mathsf{one}$. In LRT the test is true at once, since
   $-1/2 < 1/2$, and $M$ converges to 1. In Edoxa each budget from 1 on runs $\Omega$ inside of `cons`. Tried: no answer in 25 s. With $\mathsf{one}$ in place of $\Omega$ the
   answer is `between (65535/65536) 1`. The reason is that LRT may leave a `cons` alone when enough is known, and a budget may not.
2. **By value.** $(\lambda x.\mathsf{one})\,S$, where $S$ always ends with $\mathsf{stop}$, is 1 in LRT, and so it is in Edoxa if $S$ is passed as a goal. Passed as a number, $S$ is
   evaluated first, and the answer is `unknown`. Tried.
3. **One path.** If a wrong turn in an `rtest` leads to a number that never becomes narrow, `evaluate` may take this turn in every run,
   although another path converges. So (b) asks for strong convergence, not only for a total element in $\lBrack M \rBrack$.

## 7. Numbers by value

`average`, `product` and the others take numbers (`unit`), not goals: each argument is evaluated once, with the budget of the place where it is made, and the
interval is used wherever the variable stands. Write $\Downarrow^v$ for this.

**Theorem 6.** Theorem 1 holds for $\Downarrow^v$ too: if $b \in \lBrack Q \rBrack$, then $\eta(b) \sqsubseteq \lBrack Q \rBrack$, and $\lBrack \lambda x.P \rBrack$ is monotone.

**Conjecture 7.** Theorem 3 holds for $\Downarrow^v$ if in addition each argument of type `I` that is evaluated ends with an interval, not with $\mathsf{stop}$, from
some budget on, and becomes as narrow as one likes.

Example 2 shows that some such condition is needed. This is a partial answer to what [ME] leave open, a semantics by value; there may be a better one.

## 8. To decide

1. Is "budgeted" the right condition, or should the implementation change, so that it is not needed? A `cons` could give what is known after a time limit,
   or run its goal only when somebody asks for more than $a$. The second is nearer to LRT, but needs lazy numbers.
2. Should the main theorem be about goals (sections 3 to 5) or about numbers by value (section 7), which is what programs use?
3. For Lean: theorem 1 and lemma 2 need intervals and an inductive relation only, if soundness is first stated for a relation "$x$ is a value of $M$" in place of the
   Hoare powerdomain. Theorem 3 needs theorem 5.10 of [ME], or a proof of its own by logical relations. I would begin with theorem 1.
