# Priority profiles with two kinds of return [finite terminals]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the version whose constant denotes top, 24 December 2026.</p>

## Package

- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ □BF (relational types).** Necessarily, BF holds at every relational type.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The model is evaluated at its *main object*. Some of the arrows from this object to itself, the *moves*, carry a *priority* $i$, taken from an ordered set, and a *column* $n\in\mathbb N$. A composite has the priority and the column of the first of its moves that has least priority. An entity of relational type has a table, which assigns to each arrow from the main object to itself a set of tuples of entities, its extension there; the set at the identity is the actual extension, and above some bound the priority and column make no difference. Two tables count as the same when they agree at the arrows that are not moves and, for each priority separately, in almost all columns, in a sense of "almost all" given below. So a single move acts on tables but not on entities, and this is not literally an [[action-model|action model]].

An *exit* is an arrow from the main object into another model. Where there is one, an entity has beside its table a component there, which the moves do not change.

There are three objects: the main object $W$, the set of countable ordinals, and $V$ and $U$, each with one further point $s$. The arrows are functions generated by the inclusions of $W$ in $V$ and in $U$; at each object the projections, for $0<\alpha<\omega_1$, that send every ordinal from $\alpha$ on to $0$ and fix the rest; maps from $V$ and from $U$ to $W$ doing the same and sending $s$ to $\alpha$; and maps from $W$ to $V$ (but not to $U$) that send $\alpha$ to $s$, the larger ordinals to $0$, and fix the smaller ones.

Each arrow, between any two of the objects, also has a *grade*: the unit, or a pair of a priority $0<j<\omega_1$ and a column $n\in\mathbb N$. The grade of a composite is the first grade of least priority, the unit counting as larger than all others.

The individuals are the same at every object and are fixed by the arrows. An entity of relational type has *extra data*, which no arrow changes, and an extension at each graded arrow. For some countable bound $c$, that extension is unaffected by first projecting at $c$, and is the one for the unit grade whenever $j>c$. Two entities are the same if they have the same extra data, agree at the unit grade and, for each $j$, agree at all but finitely many columns for all functions at once. The constants of relational type have every tuple in their extensions.

There is a single individual. Extra data: for each natural number, an entity of the full one-world model on one individual. These are the values at countably many [[terminals|extensionalist sinks]] that can be seen from everywhere. The constants of relational type denote top.

*A member of the group Least priority wins, with exits to other models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Finite Weak Inextensibility, Finite Inextensibility. Fails □BF (relational types).

At one high priority omit a different member of an infinite extension in each column. A lower priority restores the omitted members but erases the column, so a fixed tuple can miss the test in at most one column. Applied to the universal property at $t$ this refutes even the local Barcan instance.

*Write-up: [filtered-cuts-with-a-signature-term-coordinate](filtered-cuts-with-a-signature-term-coordinate.html). Address: `priority-profiles-maximalist-exit-terms-terminals#two-priorities`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Holds Truths are 5-necessary. Fails 5-necessities are two-hat necessary, Two-hat necessities are ND-necessary.

A truth surviving the inclusion into $V$ is two-hat necessary. At $V$ the marked point forces every S5 operator to accept the proposition that the site has a mark. B then gives 5-necessity of every truth at $W$. A return from either marked site restores any one truth at $W$, but only at $V$ can the return preserve the possibility of each given local truth.

*Write-up: [filtered-cuts-with-a-signature-term-coordinate](filtered-cuts-with-a-signature-term-coordinate.html). Address: `priority-profiles-maximalist-exit-terms-terminals#returns`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Fails Countable Boolean Completeness (type t).

Partition a priority row into infinite blocks. From any upper bound of their indicators remove one accepted column per block. This makes a strict change but preserves every separate upper-bound test.

*Write-up: [filtered-cuts-with-a-signature-term-coordinate](filtered-cuts-with-a-signature-term-coordinate.html). Address: `priority-profiles-maximalist-exit-terms-terminals#columns`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Holds □Finite Weak Inextensibility, Axiom of Infinity (type t).

Each type at a terminal is finite. Thus the omission argument on the ordinary sites gives the boxed bound. Distinct rows give infinitely many propositions at every ordinary site.

*Write-up: [filtered-cuts-with-a-signature-term-coordinate](filtered-cuts-with-a-signature-term-coordinate.html). Address: `priority-profiles-maximalist-exit-terms-terminals#finite-or-absent`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Holds Mathematical Possibilism, Arithmetic Necessitism, Atoms are self-atoms (type t). Fails □Potential Infinity (type t).

Terminal bits are the only atoms and are self-atoms. Their finite intervals represent the algebras allowed by the singleton ordinal bound. Finite terminals defeat the boxed Peano guard and have only two propositions, so the third numeral cannot be instantiated there.

*Write-up: [filtered-cuts-with-a-signature-term-coordinate](filtered-cuts-with-a-signature-term-coordinate.html). Address: `priority-profiles-maximalist-exit-terms-terminals#terminal-intervals`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Fails .2, .3.

Every world sees every sink, and a sink sees only itself. The proposition whose extra data are top at the first sink and bottom at the second is therefore possibly necessary and possibly impossible, contrary to .2.

For .3, priority $1$ is the least. Let $p$ be true at the grades $H_{1,n}$ with $n$ even and $q$ at those with $n$ odd, both false at all other grades and top at every sink. After $H_{1,n}$ no later move changes the grade. So if $n$ is even $p$ is then necessary and $q$ is false, and if $n$ is odd it is the other way round. There are infinitely many columns of each kind, so neither $\Box(\Box p\to q)$ nor $\Box(\Box q\to p)$ is true.

*Address: `priority-profiles-maximalist-exit-terms-terminals#two-sinks`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Analytic Necessitism.

Let $V$ be the object of the condition, with finitely many entities of every type, and let a real number structure exist at the evaluation point. It is possible, so the antecedent of Analytic Necessitism holds. Any structure that is necessarily a real number structure would be one at the worlds into $V$, where every type is finite, but a real number structure has infinitely many numbers. So the consequent fails.

*General argument `arguments/analytic-necessitism-finite-object`. It requires that Some object reachable from the evaluation point has finitely many entities of every type, and there is a real number structure at the evaluation point. Here: Every type is finite at a sink. At $W$ take, for each $0<j<\omega_1$, the proposition true just at the priority $j$, with bottom extra data. Those with $j$ finite serve as numbers, and for each set $A$ of positive integers the proposition true just at the priorities $\omega+j$ with $j\in A$ serves as a real; every set of tuples of entities is an actual extension, so this gives a real number structure. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Fails Analytic Necessitism.

Let $\sigma$ be the type at which a real number structure is possible. The antecedent of Analytic Necessitism at $\sigma$ is true. Its consequent would give a real number structure whose property $N$ of being a number is rigid. By Finite Rigidity $N$ would be finite. But its successor relation is a bijection between $N$ and the property of being a number other than zero, and no finite property is in bijection with a subproperty that omits one of its instances ([[finite-subrelations-and-minimal-instances]], part 2). So the instance at $\sigma$ fails. This is the reasoning of [[finite-rigidity-excludes-a-necessary-real-structure]], used here in a model where a real number structure is known to be possible.

*General argument `arguments/analytic-necessitism-finite-rigidity`. It requires that Finite Rigidity holds in the model, and at some object reachable from the evaluation point there is a real number structure at some type: as when, at that object, there are a countably infinite set $A$ of entities of one type $\tau$ and, for each subset of $A$, an entity of type $\tau t$ with that subset as its actual extension, such that every set of tuples of these entities is an actual extension. For then the $\{a\}$ for $a\in A$ serve as numbers, in the order of some enumeration, and all the subsets as reals. What is true at that object is possible at the evaluation point. Here: The type is $t$. For each set $A$ of positive natural numbers there is the proposition true at just the arrows whose grade has its priority in $A$; it is unaffected by projections, and above the bound $\omega$ it is false, as at the unit grade. The entity with the same extension at every arrow is admitted, so every set of tuples is an actual extension. Finite Rigidity follows from [[finite-inextensibility-r]], which is proved separately for this model. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: There is an arrow to an extensionalist sink with one individual and full domains, where every type is finite. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: The extension at the unit grade may be any set of tuples, at each of the three objects; the extra data, if any, are arbitrary entities of full one-world models. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: The extension at the unit grade may be any set of tuples; the extra data put no limit on it. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: In the version `bare`: The propositions $\Box p$ and $\Box\neg p$, for the following proposition $p$. The proposition true at the grades of priority 1 with an even column: an arrow of priority 1 settles it, one way or the other, since later grades of priority 1 or more have no effect. In the version `terminals`: The propositions $\Box p$ and $\Box\neg p$, for the following proposition $p$. The proposition true at one sink and false at another. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Finite Weak Inextensibility.

Let $F$ be a relation at an object $V$ that can be reached whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables. Since $V$ was any object that can be reached, Finite Weak Inextensibility is necessary.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves`. It requires that At every object $V$ that can be reached from the evaluation object, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: At $W$, $V$ and $U$ countably many entities are unaffected by what happens above some countable ordinal $c$. The moves are the maps of a fixed cut above $c$ in the $n$th column, taken with every map that fixes the ordinals below $c$ (and $s$, if present); $X$ omits $b_n$ there. A cut at a lower ordinal above $c$ forgets the column. In the version with terminals, every type at a terminal is finite, and $X$ is top there. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: An entity with the same extension at every graded arrow to its own object, and the empty extension at arrows to the other objects, is admitted, whatever that extension and the extra data are; and the sinks of the setting with terminals are full. Take the universe itself, and a trivial group, at each object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

Let $R$ be the entity that the condition gives for the type. At every world that counts for necessity its extension is a transitive, antisymmetric and total relation on the domain there, and the extension of any property there has a least element if it is not empty. This is what $\operatorname{WO}(R)$ says at that world, so $\Box\operatorname{WO}(R)$ is true at the evaluation object. Only one entity's extensions are inspected, and "every world that counts for necessity" is whatever $\Box$ means in the model: every arrow in an action model, almost every arrow where tables are compared by a filter. In a Boolean-valued model $\operatorname{WO}(R)$ has value one at every such world. In an ultraproduct the principle holds because it holds in each factor.

*General argument `arguments/modal-well-ordering-uniform-well-orders`. It requires that For each type there is an entity $R$ at the evaluation object whose extension, at every world that counts for necessity there, is a well-order of the domain of that type at the world: every nonempty extension that a property has there contains a least element. (In a Boolean-valued model, all this has value one.) If the model is an ultraproduct or is obtained by compactness, this is required of each factor. The usual case: a table is admitted that has at every arrow one well-order, chosen outside the model, of the domain at the arrow's target. The model need not be an action model. The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: For each type, the constant table: at every arrow, one fixed well-order of the domain at the arrow's target. It is unaffected by projections and does not depend on the grade. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at each object, and at each sink that provides extra data. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at each object, and at each sink that provides extra data. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □McKinsey.

Let $p$ be a proposition of any object that can be reached, and suppose $\Box\Diamond p$ there. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$. Hence McKinsey holds at every world, and is necessary.

*General argument `arguments/propositions-settle-necessary-mckinsey`. It requires that For each object that can be reached, the evaluation object included, and each proposition there, some world seen from that object is one at which the proposition is necessary or impossible. This is so if every world sees some world that sees only itself (at an [[terminals|extensionalist sink]], for instance), the same or different ones. A sink with loops is not enough. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Every world outside the sinks sees all the sinks, and at a sink nothing can change. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Priority cuts with two kinds of return, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Filtered cuts and a term coordinate and Universal Henkin coordinates on paired priority profiles, 25 December 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired priority profiles, Priority profiles with finite terminals, with a maximalist exit and with an exit to paired and unpaired individuals, 24 December 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Cantor families of priority profiles, the two-hat comparisons and the Barcan test, 24 December 2026.
- **Priority omissions and the singleton bound** — The omission method of [[priority-profiles]] and the singleton bound for [[forcing-possibilism]].
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, One observation about B and four reinterpretations, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/priority-profiles-maximalist-exit.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
