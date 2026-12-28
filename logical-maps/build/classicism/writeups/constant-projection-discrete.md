# Constant projections to arithmetic components

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The model is evaluated at its *main object*. Some of the arrows from this object to itself, the *moves*, carry a *priority* $i$, taken from an ordered set, and a *column* $n\in\mathbb N$. A composite has the priority and the column of the first of its moves that has least priority. An entity of relational type has a table, which assigns to each arrow from the main object to itself a set of tuples of entities, its extension there; the set at the identity is the actual extension, and above some bound the priority and column make no difference. Two tables count as the same when they agree at the arrows that are not moves and, for each priority separately, in almost all columns, in a sense of "almost all" given below. So a single move acts on tables but not on entities, and this is not literally an [[action-model|action model]].

An *exit* is an arrow from the main object into another model. Where there is one, an entity has beside its table a component there, which the moves do not change.

The priorities are the pairs in $\omega_1\times\mathbb Q$, ordered lexicographically as in [[homogeneous-priority-tables]], with a least one added, and a word of moves reduces to its first move of least priority. The individuals are infinitely many: the natural numbers. The sets in a table must all be fixed by the order automorphisms of the priorities that fix everything up to some bound. "Almost all" columns is understood in the sense of a free ultrafilter.

There is one other object, and an exit to it. It is the main object, without the exit, as built inside a countable model $M$ of a fragment of set theory that disagrees with the real universe about the continuum hypothesis and about the arithmetical statement that the fragment is consistent; its individuals are $M$'s natural numbers. The component of an entity there must be given by a constant table. The exit sends every individual to $0$, and $0$ and top interpret the constants.

The moves have only a priority and a column, and there is one exit.

*A member of the group Least priority wins, with exits to other models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails Grz, Irrecoverability.

Let $p$ be true at the priorities $(0,-n)$ with $n$ a positive even number and false at those with $n$ odd; false at the least priority and at the exit; and true at the identity and at every other priority. (In the version with Cantor space it does not depend on the point of that space.) An order automorphism fixing every priority up to some bound beyond the first block of rationals fixes $p$, so it is admitted.

Suppose $p$ is true at a world, either the identity or after a move of priority $i$. Then $i$ is not the least priority, and there are priorities $k<j$, below $i$ if there is an $i$, with $p$ false at $j$ and true at $k$. A move of priority $j$ makes $p$ false, and one of priority $k$ after that makes it true again. So $p$ is never true and necessarily impossible if false: the Grzegorczyk axiom fails. For Irrecoverability let $q$ be true at that world and at the priorities above $j$, and false at the priorities up to $j$ and at the exit. It is a truth. After the moves of priority $j$ and then $k$, $q$ is false at every priority and at the exit, so impossible, while $p$ is true.

*Address: `constant-projection-discrete#alternating-proposition`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice.

This is the argument of [[homogeneous-priority-tables]]. For each priority $i$ let $a_i$ be the proposition true at $i$ and nowhere else, neither at the identity nor at the exit. Consider the relation between propositions that $a_i$ bears to $a_j$ whenever $i<j$, and that every other proposition bears to bottom. It is serial, and its extension is mapped to itself by every order automorphism, so it is admitted. Suppose it had a functional subrelation. The extension of this is mapped to itself by all the order automorphisms that fix the priorities up to some $c$. Take $i>c$, and let $a_j$ with $j>i$ be the value for $a_i$. Some order automorphism fixes the priorities up to $i$ and moves $j$. It fixes $a_i$ and takes $a_j$ to a different proposition, which would have to be a second value for $a_i$. So Relational Choice fails.

*Address: `constant-projection-discrete#later-priority`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal, □Intensional Choice.

*Transversal.* At the first object take the property of being a property given by a table with the same extension at the identity and at every move, and with the bottom value at the exit. The symmetries preserve it. Every actual extension is that of exactly one such property. At the second object take the properties given by constant tables. So Transversal holds at both objects, and as the truth of a closed sentence depends only on the object, it holds necessarily.

*Intensional Choice.* Let $F$ be necessarily instantiated, at the first object. Above some countable bound its extension is the actual one: let $G$ have there, and at the identity, a single tuple chosen from that extension. For each priority $i$ up to the bound and each column $n$ let $G$ have at $(i,n)$ a single tuple chosen from the extension of $F$ there, if there is one. There are countably many choices and each tuple is fixed by the order automorphisms that fix the priorities up to some bound, so one bound serves for all of them and $G$ is admitted. At the exit $F$ has a constant table with a nonempty extension; give $G$ there the constant table with one tuple from it. Then $G$ entails $F$ and necessarily has exactly one instance. At the second object the same argument works, without an exit, inside the model $M$ of set theory.

In the version with Cantor space, the extensions of $F$ at a priority $i$ depend on a point $x$, and as a function of $x$ the whole sequence of them is constant on each of countably many disjoint clopen sets whose union is dense. Choose one tuple for each priority up to the bound, each of these clopen sets and each column. There are still countably many choices, and $G$ is locally constant where $F$ is. Do the same at the exits, whose points also range over Cantor space.

*Address: `constant-projection-discrete#constant-tables`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Finite Weak Inextensibility, □Boolean Completeness (type t), □Axiom of Infinity (type e), □Truths are ND-necessary, □McKinsey. Fails Necessity of Arithmetic, Necessity of Analysis, Non-contingency of the Continuum Hypothesis.

The constant maps make the values at the two arithmetic components independent of the upper assignment. Calculate the Frege numerals with a single support.

*Write-up: [arithmetic-constant-projections](arithmetic-constant-projections.html). Address: `constant-projection-discrete#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □.3, □Atomicity.

Relative to the ultrafilter a proposition has one truth value at each priority, besides those at the identity and at the exit.
*Atomicity.* A relation that is not bottom has instances at almost all columns of some priority, or at the exit. In the first case keep one tuple from each of those extensions and nothing else. A part of this has at almost every column the chosen tuple, or at almost every column nothing, so it is an atom. In the second case keep a single tuple at the exit, where the value is a constant table.
*The axiom .3.* Put the exit first, then the priorities in their order, then the identity. A proposition necessary at one of these places is true there and at all the earlier ones. So $\Box p\land\neg q$ and $\Box q\land\neg p$ cannot be true at two of them. At the second object, which has no exit, the reasoning is the same.

*Write-up: [arithmetic-constant-projections](arithmetic-constant-projections.html). Address: `constant-projection-discrete#case-discrete`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Transversal, □Transversal.

Take a property whose actual extension is the set of entities with constant tables described in the condition. A property with actual extension $E$ is coextensive with the one whose table has $E$ at every move. It is coextensive with no other of them, since their tables and their components are determined by their actual extensions. This holds at every reachable object, which gives the boxed form.

*General argument `arguments/constant-tables-transversal-everywhere`. It requires that At every object reachable from the evaluation point, an entity of relational type is given by a table, which assigns an extension to each move, together perhaps with components at other objects. For every set $E$ that is an actual extension there, the entity whose table has $E$ at every move and whose component at every other object is bottom is in the domain; and the set of all these entities, for a given type, is an actual extension. Here: A constant table satisfies every condition on tables, and the set of entities with constant tables is mapped to itself by every symmetry. The component at the exit may be bottom. The second object is the same construction inside $M$, where the same reasoning applies. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Finite Weak Inextensibility.

Let $F$ be a relation at an object $V$ that can be reached whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables. Since $V$ was any object that can be reached, Finite Weak Inextensibility is necessary.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves`. It requires that At every object $V$ that can be reached from the evaluation object, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority, with $X$ omitting $b_n$ after the $n$th move of a single priority above all the bounds involved; $X$ is top at the exit. The priorities above a countable set have a bound in $\omega_1\times\mathbb Q$, and there are priorities between it and any later one. The second object is of the same kind. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Let $x_0>x_1>\dots$ be priorities. Take $p$ false after an exit, at the priorities at or below every $x_k$, and at the $x_{2k+1}$, and true elsewhere. From a $p$-world go to a lower $x_{2k+1}$: the truth that the priority is still above it is lost for good, and $p$ can be regained at $x_{2k+2}$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: The extension of $S$ is fixed by the order automorphisms that fix all priorities up to some bound $j$. For a priority $i$ let $p_i$ be the proposition true at the identity and at all letters except those of priority $i$ (and false at any exit). Let $U$ relate $p_i$ to $p_k$ when $i<k$, and everything else to $\bot$: it is fixed by all order automorphisms, so a constant table gives it. Let $x$ be $p_i$ for some $i\ge j$. For each $k>i$ an order automorphism fixes everything up to $i$ and moves $k$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Changing mathematics with constant projections, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/constant-projection-discrete.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
