# Finite ranks with a classical exit

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

## Domains and interpretation

Take a full classical exit with $E_e=\mathbb N$ and
$E_{\bar\sigma t}=\mathcal P(\prod E_{\sigma})$. At the root take $D_e=\{*\}$,
with exit value $0$. Once the argument domains are defined, build each relational
domain $D_\rho$, $\rho=\bar\sigma t$, by finite stages.

* Stage zero records $(A,c)$ with $A\subseteq\prod D_\sigma$ arbitrary and
  $c\in E_\rho$. For propositions the two entries are bits.
* At stage $n$, in addition record for each $i<n$ a sequence of stage-$i$ records
  of the same type and exit value $c$, modulo finite disagreement.
* Embed stage $n$ in stage $n+1$ by retaining these fields and adding the constant
  sequence of the record itself at $n$.

Take the direct limit. A record of least rank $n$ thus has residuals $a_{i,k}$
of rank at most $i$ at each priority $i$, constantly itself if $i\ge n$.
The individual is fixed. Interpret names by the individual and the rank-zero
universal relations.

Here are details of closure under the term operations. Work by structural induction.
For a term and an environment of maximum rank $n$, give its value the ordinary
current extension, the classical value at the exit arguments and, at $i<n$, the
sequence of its own values at the residual environments. The last clause uses
induction on $n$ for the same term. Current abstraction evaluates the already
interpreted body on **all** local arguments, of arbitrary rank. Application takes a
section, identity compares whole records, and quantification ranges over the full
local carriers. Necessity compares the proposition to top. These prescriptions
are independent of finitely many changes of the sequences, since environments are
finite. Padding the rank adds constant self sequences, as is seen inductively at
the new priorities. Thus extra unused parameters have no effect. Substitution
holds on extensions and exits and then at each lower rank on residuals. The same
argument gives the abstraction laws, including equality of a relation and its
$\eta$-expansion. Pointwise theorem equivalence on all valuations at both the root
and exit gives equality in every field by induction on rank, justifying Logical
Equivalence. These checks give the interpretation of C.

## A single test at a fresh priority

Suppose $F$ has infinite current extension $A$. Take $i$ at least its rank.
If a tuple of $A$ has rank greater than $i$, repeat that tuple as $b_k$.
Otherwise take pairwise distinct $b_k$ in $A$. Use a relation $X$ with
universal current and exit fields and universal residuals below $i$. At $i$
give it the sequence $T_k$ of stage-$i$ relations omitting exactly $b_k$ currently,
with universal exit and universal residuals at **all** priorities below $i$.

For each fixed $a\in A$ its priority-$i$ residuals avoid $b_k$ cofinitely.
In the first case they have rank at most $i$. In the second they are cofinitely
$a$. Thus $T_k(a_{i,k})$ is top cofinitely, as lower-priority residuals of the
tester are universal. It follows that $X(a)$ is top as a whole record.
Nevertheless $\forall a(Fa\to Xa)$ is not top, since $F$ stays fixed at $i$ and
$b_k$ witnesses failure at every such row. So every weakly inextensible relation
has finite extension. For size $m$, the $m$th successor iterate of zero counts
that extension by induction using deletion. This proves local Finite Weak
Inextensibility.

## Necessary Grz and the two failures

Put $h(p)=\neg p\to\Box\neg p$ and $G(p)=p\land\Box h(p)$.
Induct on rank to show $p\ne\bot$ implies $G(p)\ne\bot$. If the exit bit is true
this is immediate. If both bits are false, some priority has infinitely many
nonbottom residuals, so apply induction. For current truth the only remaining
case is $h(p)\ne\top$. Its current and exit bits are both true. Infinitely many
residuals at one lower priority must therefore have $h(q)\ne\top$, whence
$q\ne\bot$. Again induction suffices. At rank zero these lower-priority cases
cannot occur. This proves Grz at the root. It holds classically at the exit,
so the closed rank-zero sentence is top.

At the exit the universal field of individuals is infinite and rigid. The actual
standard successor orbit of zero is available as an inductive field in the full
classical hierarchy, and none of its members counts that field. Thus both
Finite Rigidity and Finite Weak Inextensibility fail there. Their necessitations
fail at the root.
