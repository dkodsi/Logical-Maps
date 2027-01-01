# Homogeneous priorities with a classical exit

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ □Finite Rigidity.** Necessarily, every rigid relation, including a proposition, is finite.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.

## Definition

The model is evaluated at its *main object*. Some of the arrows from this object to itself, the *moves*, carry a *priority* $i$, taken from an ordered set, and a *column* $n\in\mathbb N$. A composite has the priority and the column of the first of its moves that has least priority. An entity of relational type has a table, which assigns to each arrow from the main object to itself a set of tuples of entities, its extension there; the set at the identity is the actual extension, and above some bound the priority and column make no difference. Two tables count as the same when they agree at the arrows that are not moves and, for each priority separately, in almost all columns, in a sense of "almost all" given below. So a single move acts on tables but not on entities, and this is not literally an [[action-model|action model]].

An *exit* is an arrow from the main object into another model. Where there is one, an entity has beside its table a component there, which the moves do not change.

The priorities are the pairs in $\omega_1\times\mathbb Q$, ordered lexicographically, and a word of moves reduces to its first move of least priority. The individuals are the natural numbers, fixed by every move. The sets in a table must all be fixed by the order automorphisms of the priorities that fix everything up to some bound. "Almost all" columns is understood in the sense of a free ultrafilter.

There is one exit, to the full type hierarchy over the natural numbers as computed inside a countable model $M$ of a fragment of set theory; this is one world, seeing only itself. $M$ disagrees with the real universe about the continuum hypothesis and satisfies the false arithmetical statement that the fragment is inconsistent. An entity may have any entity there as its component. The exit sends every individual to $0$. Relational constants denote top, and individual constants $0$. Evaluation is at the identity of the main object.

*A member of the group Least priority wins, with exits to other models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Finite Weak Inextensibility, □Axiom of Infinity (type e), □Boolean Completeness (type t). Fails Necessity of Arithmetic, Non-contingency of the Continuum Hypothesis, Necessity of Analysis, □Axiom of Infinity (type t), □Finite Rigidity.

Omission at two priorities bounds weakly inextensible relations locally. Tail symmetry gives scalar joins. The exit has infinite individuals, a rigid infinite field and only two propositions. Fixed labels at the outer point display the mathematical disagreements.

*Write-up: [return-series-priorities](return-series-priorities.html). Address: `homogeneous-classical-exit#construction`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Fails Grz, Irrecoverability.

Let $p$ be true at the priorities $(0,-n)$ with $n$ a positive even number and false at those with $n$ odd; true at the identity and at every other priority; and false at the exit. An order automorphism fixing every priority up to some bound beyond the first block of rationals fixes $p$, so it is admitted.

Suppose $p$ is true at a world, either the identity or after a move of priority $i$. There are priorities $k<j$, below $i$ if there is an $i$, with $p$ false at $j$ and true at $k$. A move of priority $j$ makes $p$ false, and one of priority $k$ after that makes it true again. So $p$ is never true and necessarily impossible if false: the Grzegorczyk axiom fails. For Irrecoverability let $q$ be true at that world and at the priorities above $j$, and false at the priorities up to $j$ and at the exit. It is a truth. After the moves of priority $j$ and then $k$, $q$ is false at every priority and at the exit, so impossible, while $p$ is true.

*Address: `homogeneous-classical-exit#alternating-proposition`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice, Atoms are self-atoms (type t).

For each priority $i$ let $a_i$ be the proposition true at $i$ and nowhere else, neither at the identity nor at the exit.

*Relational Choice.* This is the argument of [[homogeneous-priority-tables]]. Consider the relation between propositions that $a_i$ bears to $a_j$ whenever $i<j$, and that every other proposition bears to bottom. It is serial, and its extension is mapped to itself by every order automorphism, so it is admitted. Suppose it had a functional subrelation. The extension of this is mapped to itself by all the order automorphisms that fix the priorities up to some $c$. Take $i>c$, and let $a_j$ with $j>i$ be the value for $a_i$. Some order automorphism fixes the priorities up to $i$ and moves $j$. It fixes $a_i$ and takes $a_j$ to a different proposition, which would have to be a second value for $a_i$.

*Atoms.* At each priority a proposition has a single truth value, that at almost all the columns. So $a_i$ is an atom. After a move of priority $i$ it has become true at the identity and at every priority from $i$ on, and is not an atom. So it is not a self-atom.

*Address: `homogeneous-classical-exit#later-priority`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Atomicity, □.3.

*Atomicity.* Let $F$ be a relation at the source that is not bottom. If it has instances at the identity, it has them at every sufficiently high priority. If it has instances at almost all the columns of some priority $i$, choose one tuple from each of its extensions there and let $y$ have just those instances, and the bottom value at the exit. Each tuple is fixed by the order automorphisms fixing the priorities up to some bound, and one bound serves for these countably many, so $y$ is admitted. Whatever entails $y$ has at each of those columns the chosen tuple or nothing, and one of the two is the case at almost all of them; so $y$ is an atom. Otherwise $F$ has an instance at the exit, and the relation with that one instance there and none at the source is an atom. At the exit itself single tuples are atoms.

*The axiom .3.* A proposition has one truth value at the exit, one at each priority and one at the identity. Put the exit first, then the priorities in their order, then the identity. If $\Box p$ is true at one of these places, then $p$ is true there and at every earlier place, since a move of priority $i$ keeps the values at the lower priorities and at the exit. So if $\Box p\land\neg q$ were true at one place and $\Box q\land\neg p$ at another, the one that is not later would have both $p$ and $\neg p$, or both $q$ and $\neg q$. The exit sees only itself.

*Address: `homogeneous-classical-exit#single-tuples`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal, □Intensional Choice.

*Transversal.* At the source take the property of being a property given by a table with the same extension at the identity and at every move, and with the bottom value at the exit. The symmetries preserve it, and every actual extension is that of exactly one such property. At the exit coextensive properties are identical, so the property that holds of every property serves. The truth of a closed sentence depends only on whether one is at the source or at the exit, so Transversal holds necessarily.

*Intensional Choice.* Let $F$ be necessarily instantiated, at the source. Above some bound its extension is the actual one: let $G$ have there, and at the identity, a single tuple chosen from that extension. For each priority up to the bound and each column let $G$ have there a single tuple chosen from the extension of $F$, if there is one; and at the exit let $G$ have a single one of the instances of $F$ there. There are countably many choices, and each tuple is fixed by the order automorphisms that fix the priorities up to some bound, so one bound serves for all of them and $G$ is admitted. It entails $F$ and necessarily has exactly one instance. At the exit an instantiated property is entailed by one with a single instance.

*Address: `homogeneous-classical-exit#constant-tables`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Weakly Rigid Power, □Tame Rigidity.

At the source Finite Weak Inextensibility holds, and Weakly Rigid Power and Tame Rigidity follow from it on the map. At the exit there is a single world, which sees only itself. So every relation there is rigid, and both principles hold. The truth of a closed sentence depends only on whether one is at the source or at the exit, so both hold necessarily.

*Address: `homogeneous-classical-exit#rigid-powers`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The model at the exit is a single world with two propositions, and sees only itself. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □.2.

Let $p$ be a proposition of an object that can be reached, and suppose that $\Diamond\Box p$ and $\Diamond\Box\neg p$ are both true there. Then $p$ is necessary at one world seen and impossible at another. So $\neg p$ is not possible at the first, and $p$ is not possible at the second, against the condition. Hence $\Diamond\Box p\to\Box\Diamond p$ is true for every $p$ at every such object, and .2 is necessary.

*General argument `arguments/compatible-futures-necessary-dot-two`. It requires that At every object that can be reached, the evaluation object included, the following holds: if two worlds are seen from there and $p$ is a proposition there, then either $p$ is possible at both worlds or $\neg p$ is. This is so if some one world that sees only itself is seen from every world seen from the object, as when each object has exactly one arrow to a certain [[terminals|extensionalist sink]]; and if any two worlds see later worlds at which, up to a symmetry of the target, everything pinned down by a given admissible set has the same value. It is not so in general if there are several such worlds, even if they belong to one object and every other world sees them all. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Every world sees the exit, a sink. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Transversal, □Transversal.

Take a property whose actual extension is the set of entities with constant tables described in the condition. A property with actual extension $E$ is coextensive with the one whose table has $E$ at every move. It is coextensive with no other of them, since their tables and their components are determined by their actual extensions. This holds at every reachable object, which gives the boxed form.

*General argument `arguments/constant-tables-transversal-everywhere`. It requires that At every object reachable from the evaluation point, an entity of relational type is given by a table, which assigns an extension to each move, together perhaps with components at other objects. For every set $E$ that is an actual extension there, the entity whose table has $E$ at every move and whose component at every other object is bottom is in the domain; and the set of all these entities, for a given type, is an actual extension. Here: A constant table satisfies every condition on tables, and the set of entities with constant tables is mapped to itself by every symmetry. The component at the exit is arbitrary, and the exit is one world, where an entity is just its extension. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Finite Weak Inextensibility.

Let $F$ be a relation at the evaluation object $V$ whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves-here`. It requires that At the evaluation object $V$, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority, with $X$ omitting $b_n$ after the $n$th move of a single priority above all the bounds involved; $X$ is top at the exit. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Truths are ND-necessary.

At any object in question let $p$ be true, and let $q$ be a true proposition that entails $p$ and that stays false once false. Wherever $q$ is possible it is true, and so $p$ is true: $\Box(\Diamond q\to p)$. So every truth is ND-necessary there, and hence necessarily every truth is ND-necessary.

*General argument `arguments/lasting-guards-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, every true proposition is entailed by a true proposition in the domain that, once false, is false at every later arrow. In a model that is not literally an action model, “arrow” means “world seen”, sets of worlds that necessity disregards are left out, and “false at every later arrow” means “impossible”. Here: Let $p$ be true. Above some priority $\beta$ its extensions are its actual one. Let $q$ be true at the identity and at the moves of priority above $\beta$, and false at those of priority up to $\beta$, and false at the exit. It is fixed by the order automorphisms that fix everything up to $\beta$. It entails $p$. A composite has the least priority met, so once $q$ is false no move makes it true again. The exit leads to a world that sees only itself. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □.3.

At any object that can be reached: suppose .3 fails for $p$ and $q$: some world seen has $\Box p\land\neg q$ and some world seen has $\Box q\land\neg p$. Then $p$ is necessary at the first and $q$ at the second, but $p$ is false at the second and $q$ at the first, against the condition. So .3 is true at every world, and hence necessary.

*General argument `arguments/nested-futures-necessary-dot-three`. It requires that What nested-futures says of the evaluation object holds at every object that can be reached from it, itself included. Here: At the source a proposition has one value at each priority (in almost all columns) and one at the exit, and a world sees the lower priorities and the exit. These places form a line. The exit sees only itself. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □McKinsey.

Let $p$ be a proposition of any object that can be reached, and suppose $\Box\Diamond p$ there. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$. Hence McKinsey holds at every world, and is necessary.

*General argument `arguments/propositions-settle-necessary-mckinsey`. It requires that For each object that can be reached, the evaluation object included, and each proposition there, some world seen from that object is one at which the proposition is necessary or impossible. This is so if every world sees some world that sees only itself (at an [[terminals|extensionalist sink]], for instance), the same or different ones. A sink with loops is not enough. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Every world sees the exit, a sink, where nothing can change. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: There are at least three propositions; at the exit there are two, and it sees only itself. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Let $x_0>x_1>\dots$ be priorities with none below them all, and $p$ false exactly at the exit and at the $x_{2k+1}$. From a $p$-world go to a lower $x_{2k+1}$: the truth that the priority is still above it and the exit has not been taken is lost for good, and $p$ can be regained at $x_{2k+2}$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: The extension of $S$ is fixed by the order automorphisms that fix all priorities up to some bound $j$. For a priority $i$ let $p_i$ be the proposition true at the identity and at all letters except those of priority $i$ (and false at any exit). Let $U$ relate $p_i$ to $p_k$ when $i<k$, and everything else to $\bot$: it is fixed by all order automorphisms, so a constant table gives it. Let $x$ be $p_i$ for some $i\ge j$. For each $k>i$ an order automorphism fixes everything up to $i$ and moves $k$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, Ordinal priorities with a second mathematical universe, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/homogeneous-classical-exit.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
