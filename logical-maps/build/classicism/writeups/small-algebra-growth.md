# Small complete algebras with exits

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.

## Definition

The source is that of [[shifted-pair-stack]] at the lower point, with one individual: a relational entity is a class of tables giving an extension after each finite sequence of moves, two tables being identified when they agree on a broad tree of such sequences, and every set of tuples is an actual extension. As no single move need act on the classes, this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]].

Let $K$ be the version of [[cofinite-priority-growth]] in which a free ultrafilter replaces the cofinite filter in comparing the stages reached. It starts with one individual and can reach any larger finite number. Let $L$ be the product of the complete Boolean algebras, one from each isomorphism class, of cardinality less than a strong limit $\mu$. As in [[universal-boolean-retraction]], $L$ is the quotient of the power set of a set $I$ by an ideal $J$. A relational entity of the source has, beside its table, a function from $I$ to the entities of $K$, two functions being identified when they differ on a set in $J$. A proposition is necessary when its table is true on a broad tree and its value in $K$ is necessary outside a set in $J$. The propositions whose table is false and whose function takes values below a fixed atom of $K$ form a copy of $L$. Moves of the source leave the function alone. There are no other exits. So every object that can be reached has finitely many individuals. Evaluation point: the source. $\Sigma$ is interpreted by the individual and by relations true of everything.

*A member of the group Moves that a matching return undoes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails .2.

Divide $I$ into two sets neither of which is in $J$. Let $p$ be the proposition that is false in the table and has the value $\top$ over the first set and $\bot$ over the second. After an exit over the first set $p$ is necessary, and after one over the second it is impossible, since nothing returns from an exit. So $\Diamond\Box p$ and $\Diamond\Box\neg p$ are both true, and .2 fails.

*Address: `small-algebra-growth#two-families-of-exits`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

There is just one individual at the source. After an exit to $K$ and a move there to a larger stage there are more, and at every later stage there are at least as many. So the sentence that there is just one individual is true but not necessarily possible.

*Address: `small-algebra-growth#one-individual-at-first`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Analytic Necessitism.

At the source there are at least as many propositions as sets of natural numbers, and every set of tuples is an extension, so there is a real number structure of type $t$. If Analytic Necessitism held there would be one given by rigid relations, whose numbers would be infinitely many. But at the source every weakly inextensible relation is finite, and rigid relations are weakly inextensible.

*Address: `small-algebra-growth#no-infinite-rigid-relation`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Well-Ordering, Necessity of Arithmetic, Necessity of Second-Order Analysis.

At the source every set of tuples is an actual extension. At each stage of $K$ the actual extensions are all the sets of tuples in a set universe, and that universe is an elementary extension of the one in which the model is built. So a set well-ordering the domain of any type is always an extension. Where the numbers of a type do not run out they are the numbers of the universe in question, and a real number structure is isomorphic to its numbers and sets of numbers, with second-order quantifiers ranging over all its relations on them. As all the universes satisfy the same sentences, so do all these structures.

*Address: `small-algebra-growth#universes-at-each-stage`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Mathematical Possibilism, □Potential Infinity (type e). Fails Infinity Schema (type e), Truths are 5-necessary, 5-necessities are two-hat necessary, Two-hat necessities are ND-necessary.

The growing targets supply all finite sizes. The small complete algebras and the specified return maps control the available witnesses.

*Write-up: [small-algebras-with-growing-targets](small-algebras-with-growing-targets.html). Address: `small-algebra-growth#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Finite Weak Inextensibility. Fails Possible Infinity (type e).

At the source, given infinitely many tuples with a relation, a second relation can be admitted that holds necessarily of each of them but is not entailed by the first; its values at the exits are $\top$. So weakly inextensible relations are finite there. They are finite in $K$ too, at every stage, so this is necessary. And every object that can be reached has finitely many individuals, in the sense of its own universe, so it is not possible that there be infinitely many.

*Write-up: [small-algebras-with-growing-targets](small-algebras-with-growing-targets.html). Address: `small-algebra-growth#case-growing`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Analytic Necessitism.

Let $\sigma$ be the type at which a real number structure is possible. The antecedent of Analytic Necessitism at $\sigma$ is true. Its consequent would give a real number structure whose property $N$ of being a number is rigid. By Finite Rigidity $N$ would be finite. But its successor relation is a bijection between $N$ and the property of being a number other than zero, and no finite property is in bijection with a subproperty that omits one of its instances ([[finite-subrelations-and-minimal-instances]], part 2). So the instance at $\sigma$ fails. This is the reasoning of [[finite-rigidity-excludes-a-necessary-real-structure]], used here in a model where a real number structure is known to be possible.

*General argument `arguments/analytic-necessitism-finite-rigidity`. It requires that Finite Rigidity holds in the model, and at some object reachable from the evaluation point there is a real number structure at some type: as when, at that object, there are a countably infinite set $A$ of entities of one type $\tau$ and, for each subset of $A$, an entity of type $\tau t$ with that subset as its actual extension, such that every set of tuples of these entities is an actual extension. For then the $\{a\}$ for $a\in A$ serve as numbers, in the order of some enumeration, and all the subsets as reals. What is true at that object is possible at the evaluation point. Here: The type is $t$. The propositions whose table is false, and whose value in $K$ is everywhere $\top$ or $\bot$, form the algebra $L$, a product of algebras one of which is that of all sets of natural numbers. Every set of tuples is an actual extension at the source. Finite Rigidity follows from [[finite-weak-inextensibility-r]], which is proved separately for this model. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: Every set of tuples is an actual extension at the source, after any path of moves; and at each stage of $K$ the actual extensions are all the sets of tuples in the universe of that stage, which satisfies Zermelo set theory with Choice. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: At the source every set of tuples is an actual extension, as the record says, and the group is trivial. At a stage of $K$ take the universe of that stage, or an ultrapower of it, in which every set of tuples is an actual extension. These are elementary extensions of one another, and have the same analytical truths. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

Let $R$ be the entity that the condition gives for the type. At every world that counts for necessity its extension is a transitive, antisymmetric and total relation on the domain there, and the extension of any property there has a least element if it is not empty. This is what $\operatorname{WO}(R)$ says at that world, so $\Box\operatorname{WO}(R)$ is true at the evaluation object. Only one entity's extensions are inspected, and "every world that counts for necessity" is whatever $\Box$ means in the model: every arrow in an action model, almost every arrow where tables are compared by a filter. In a Boolean-valued model $\operatorname{WO}(R)$ has value one at every such world. In an ultraproduct the principle holds because it holds in each factor.

*General argument `arguments/modal-well-ordering-uniform-well-orders`. It requires that For each type there is an entity $R$ at the evaluation object whose extension, at every world that counts for necessity there, is a well-order of the domain of that type at the world: every nonempty extension that a property has there contains a least element. (In a Boolean-valued model, all this has value one.) If the model is an ultraproduct or is obtained by compactness, this is required of each factor. The usual case: a table is admitted that has at every arrow one well-order, chosen outside the model, of the domain at the arrow's target. The model need not be an action model. The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: For each type, the constant table: at every arrow, one fixed well-order of the domain at the arrow's target. The function from $I$ is constant, its value being the entity of $K$ described for [[cofinite-priority-growth]]. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □McKinsey.

Let $p$ be a proposition of any object that can be reached, and suppose $\Box\Diamond p$ there. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$. Hence McKinsey holds at every world, and is necessary.

*General argument `arguments/propositions-settle-necessary-mckinsey`. It requires that For each object that can be reached, the evaluation object included, and each proposition there, some world seen from that object is one at which the proposition is necessary or impossible. This is so if every world sees some world that sees only itself (at an [[terminals|extensionalist sink]], for instance), the same or different ones. A sink with loops is not enough. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: From the source, after any path, one can take an exit to $K$, and a proposition of the source becomes one of $K$. At a stage of $K$ the next stage has a size that lies in every set of the ultrafilter there. So after a move to a later stage a proposition has at every arrow the truth value given by its germ, which is true or false on a set of the ultrafilter and never changes. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Mathematical Possibilism with growing finite domains, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/small-algebra-growth.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
