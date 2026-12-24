# A reduced-power stack with a terminal floor

In the [reduced-power stack](reduced-power-stack.html) every layer has a
forecast. Here a finite chain of returns reaches a terminal depth with
only two propositions. This makes McKinsey necessary. At every positive
depth, the difference between testing weak inextensibility once and
testing it again at the entrances is visible on an infinite relation.

## Domains and tables

Work in ZFC. The stages have depths $d\in\mathbb N$, with evaluation at
depth one. There is one fixed individual and a single propositional
constant denoting top. Define the domains simultaneously at all depths
by induction on types. At type $\rho=\sigma_1\ldots\sigma_k t$ put
$A_d=\prod_{i=1}^k D_{d,\sigma_i}$, a singleton for $k=0$.

At depth zero a layer is just a subset of $A_0$. At depth $j>0$ a raw
layer has at every finite word $s$ of naturals a label in
$\mathcal P(A_{j+|s|})$. Two raw layers represent the same layer if
their labels agree on some broad tree, a prefix-closed tree containing
the empty word and retaining cofinitely many children at every node.
Intersection of two broad trees proves transitivity. Equivalent layers
have identical root labels and equivalent child trees at cofinitely many
indices, and conversely by grafting. In fact any relation on raw layers
satisfying that same root and child condition recursively implies
equivalence. Just retain each child pair still in the relation, starting
at the root.

An object of $D_{d,\rho}$ is a stack of layers at depths $d,d-1,\ldots,0$.
Use the root label of its uppermost layer as its current extension.
A return $r$ at positive depth removes that layer. An entrance $h_n$
at positive depth adds a new layer given by the $n$th child tree of a
representative of the uppermost layer, keeping the whole old stack below.
Thus $rh_n x=x$ exactly. The family of entrance images is determined
up to cofinite agreement. Depth zero has no entrances or further returns.

To evaluate a term with finitely many free parameters, first return to
each $j\le d$. At positive $j$ then follow each word of entrances, using
successive subtrees of the same representatives. Fill the output stack
by applying the local extension rule to the resulting assignments.
The local rules for truth functions and equality are classical, with
literal stack equality. Application takes a section of a current
extension. Abstraction collects the tuples satisfying the body locally,
and quantification ranges over the entire local domain.

Here is why these operations are well defined. At equal environments the
local outputs agree, the returned environments agree, and cofinitely many
corresponding child environments agree, by finite intersection over the
parameters. Thus the output trees at equal environments satisfy the
recursive condition above and have equal classes. This works for the
whole output extension, even with infinitely many bound arguments.
Restriction of the tables transports term values exactly on returns and
on a broad tree of entrance words, since every entrance remembers the
entire preceding stack. Induction on terms now gives substitution,
including under a binder where the bound argument is chosen afresh.
Taking sections and collecting them again gives beta and eta at all
rows. Current singleton predicates separate distinct objects. These
facts give the classical rules of H. An H-equivalence holds at all
shifted assignments and all local arguments, so the two abstracts have
identical tables. This verifies Logical Equivalence in C.

In particular $\Box B$ requires and suffices that $B$ hold after returning
to every $j\le d$ and, for each positive $j$, on a broad tree of entrances
there. This follows by comparing the entire propositional stack with top.

## Inextensibility forces finiteness

Write $W(Y)$ for weak inextensibility. The internal finiteness of a
relation here is precisely finiteness of its present extension. Indeed
the set of standard successor iterates of the zero cardinality is itself
an available current predicate, by freedom of the current label. It is
inductive and lies in every current inductive predicate. The $n$th
iterate counts exactly the extensions of size $n$, by induction using the
successor clause deleting one current tuple.

At depth $d>0$ suppose $\Box W(Y)$. Let $E$ be the current extension
and $G_n$ the extension at entrance $n$ in a fixed representative.
Then $W(Y)$ holds and $W(h_nY)$ holds for cofinitely many $n$.
At each such entrance we have

$$
 E\subseteq r[G_n].
$$

Indeed take a tester at depth $d+1$ full except at the current label
of its immediate predecessor, where it has extension $r[G_n]$. It
necessarily accepts every member of $G_n$. Weak inextensibility gives
necessary inclusion of $h_nY$ in the tester. Returning and using
$rh_nY=Y$ gives the displayed inclusion.

If $E$ were infinite, choose distinct $a_n\in E$ for those good $n$,
and choose $b_n\in G_n$ returning to $a_n$. At depth $d$ make one
tester full everywhere except for omission of $b_n$ at the one-letter
row $(n)$ for every good $n$. For each fixed $a\in E$ its image at $n$
can equal $b_n$ only if $a=a_n$. Discarding at most one first child
therefore gives necessary acceptance of $a$. Yet every broad tree retains
a good child, where the local inclusion fails on $b_n$. This contradicts
$W(Y)$. At zero all types are finite by induction from the singleton
individual and finite powersets. This proves the quantified implication
at every depth, hence necessary Finite Inextensibility.

## McKinsey and the weak variant

At any depth return a proposition $p$ all the way to zero. If its
terminal value is bottom, $\Diamond p$ fails there, so $\Box\Diamond p$
fails at the original depth. If its value is top, $\Box p$ holds there,
giving $\Diamond\Box p$ at the original depth. This proves McKinsey
for every local proposition at every depth.

At depth one take a property of propositions with full current extension
and every other label empty. A tester necessarily accepting all its
current members has full current extension by reflexivity. This suffices
for necessary inclusion since all other labels of the property are
empty. The property is weakly inextensible. Its current members include,
for every $m$, the proposition with false terminal bit and upper tree true
exactly at words of length $m$. Every broad tree meets every level, so
these propositions are distinct. This refutes Finite Weak Inextensibility
at the evaluation point and hence also its necessitation.
