# Coloured cofinite cuts with an arithmetic exit [two sinks, one of them finite]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the original disagreement model, 24 December 2026, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, two readings of the version with fixed exits, 27 December 2026.</p>

## Package

- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.

## Definition

The source is the base object $o$. Let $M$ be a countable transitive model of enough of ZFC, and let $A$ be a countably infinite set of [[words-and-coefficients|index points]]. A generic filter partitions $A$ into infinitely many infinite classes and gives each class its own Cohen real; call this real the *colour* of the points in the class. The loops at $o$ are the colour-preserving bijections from a cofinite subset of $A$ onto the whole of $A$. A loop thus deletes finitely many points and rearranges the rest. Loops compose as partial maps.

An arrow $j$ leads from $o$ to an object $K$ whose only arrows are its own loops, and $j$ [[loops-and-returns|absorbs]] every loop at $o$, so $jh=j$. The last paragraph describes $K$, and says whether there is a second arrow of this kind. The individuals are the same at every object, and every arrow fixes them. Constants of type $e$ denote a fixed individual, and relational constants denote the top element of their type. Evaluate at the source.

An entity at $o$ of a relational type consists of an entity of $K$, to which $j$ carries it (and likewise for the second arrow, if there is one), which is arbitrary unless the last paragraph restricts it, and a table in $M$ assigning Boolean values to tuples of arguments at each loop. The table must be [[pinning|finitely pinned]]: for some finite $F\subseteq A$, its values at $h$ depend only on which points of $F$ the loop $h$ deletes and where it sends the others. It must also be [[symmetry-constraint|symmetric]] under the permutations of $A$, which act on the Boolean values too, and it must respect identity of arguments. The generic filter turns the Boolean values into extensions, and two entities are identified if they then have the same extensions at all loops and are carried to the same entities at the sinks.

There is one individual, and there are two arrows from the base object to sinks. One sink is a countable one-object [[action-model|action model]] with one individual, which disagrees with the base object about a sentence of arithmetic. The other is the full type hierarchy over the single individual, and sees only itself. At this second sink every type has finitely many entities, so nothing at the base object satisfies the axioms of arithmetic necessarily, and Arithmetic Necessitism holds vacuously.

*A member of the group Generic labelled classes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Grz, □Grz, Second-Order Analytic Necessitism.

Delete maximally many pinned sites retaining truth, or continue in an exit where the scalar can hold. The erasures reduce the support of any real code to that of its structure, missing a fresh real.

*Write-up: [cohen-cuts](cohen-cuts.html). Address: `cohen-cuts-construction-veto#cuts`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Necessity of Arithmetic.

The exit negates the consistency sentence true at the source.

*Write-up: [cohen-cuts](cohen-cuts.html). Address: `cohen-cuts-construction-veto#inconsistency-sentence`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Arithmetic Necessitism.

The finite exit defeats every necessary Peano guard.

*Write-up: [cohen-cuts](cohen-cuts.html). Address: `cohen-cuts-construction-veto#veto`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Intensional Choice.

Intensional Choice fails. For an index point $a$ let $L_a$ be the proposition true at the loops that do not delete $a$ and false at the sinks. Let $F$ hold at each loop of just the propositions $L_a$, for all the index points $a$, and at the sinks of the necessary proposition alone. It is admitted, with empty pin, and necessarily has instances. Suppose that $G$ entails $F$ and necessarily has exactly one instance. Let the finite set $N$ pin $G$, and let $h$ be a loop that deletes every member of $N$. After $h$ the pin of $G$ is empty, so its extension is unchanged by the colour-preserving permutations of the index points. The one instance of $G$ after $h$ is some $L_a$. But one of these permutations moves $a$ to another point $b$ of the same class, which is infinite, so $L_b$ is an instance of $G$ too, and it is distinct from $L_a$, because some loop deletes one of the two points and not the other.

*Address: `cohen-cuts-construction-veto#every-point-moves`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Axiom of Infinity (type t). Fails Atomlessness, Atomicity (type t).

The proposition true at the second sink alone is an atom, since that sink sees only itself; so Atomlessness fails. The proposition true at all the loops and false at both sinks has no atom below it. For let $q$ be a possible proposition that entails it, with finite pin $S$, and let $a$ be an index point not in $S$. If $q$ is true at a loop $h$, then it is true at every loop that agrees with $h$ on $S$, and some of these delete $a$ and others do not. So the proposition that $q$ is true and $a$ not deleted is possible and strictly stronger than $q$. So Atomicity (t) fails. For Axiom of Infinity (t), at the base object the propositions that a given point has not been deleted are infinitely many, and the property that holds of just the propositional properties with a finite extension is admitted, having empty pin; so induction gives that no finite cardinality belongs to the property that every proposition has.

*Address: `cohen-cuts-construction-veto#finite-sink-propositions`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: There are two at the second sink, which sees only itself. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: The propositions of $K$ are infinite and countable in number. Take infinitely many pairwise incompatible ones, and let $a_0,a_1,\dots$ be the propositions of the evaluation object that have these as their components there and are false elsewhere. There are only countably many propositions at $K$, so some infinite set $E$ of numbers is, for no proposition $z$ of the evaluation object, the set of all $n$ for which $a_n$ entails $z$. Let the $p$'s be the $a_n$ with $n\in E$. If they all entail $z$, then some $a_n$ with $n\notin E$ entails $z$ too, and $r$ may be that $a_n$. The enumeration and $E$ are taken in the ground model, which contains the component, an enumeration of it, and the tables of the evaluation object, and the loops and symmetries of the evaluation object do not change components at $K$, so they leave any set of the $a_n$ as it is; so the property and the pairing with numerals are admitted. (The property is given by the Boolean value of "$x$ is one of the $a_n$ with $n\in E$", which respects identity.) By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: For two index points $a$ and $b$, the proposition true at the loops that delete $a$ and at the sinks, and the same for $b$. A deleted point stays deleted, and either can be deleted without the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: The arrow to the second sink, which sees only itself. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The proposition true only at one sink, and the proposition true only at the other. No arrow connects the sinks. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: There are two at the second sink. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Intensional Choice.

At the type of the condition's $F$. Suppose $G$ entails $F$ and is necessarily uniquely instantiated. Let $h$ be the world that the condition gives for $G$, and let $\{y\}$ be the extension of $G$ at $h$. Then $y$ is in the extension of $F$ at $h$, since $G$ entails $F$. By the condition a permutation moves $y$ and preserves the extension of $G$ at $h$; so that extension also contains something other than $y$, a contradiction. $F$ is necessarily instantiated, so Intensional Choice fails for it. In the usual case let the set $N$ pin $G$ down and take $h$ and $g$ as described there. Since $g\circ h$ agrees with $h$ on $N$, the extension of $G$ at $g\circ h$ is the same as at $h$; by symmetry it is also the image of that extension under $g$. So $g$ preserves the extension of $G$ at $h$. The condition collapse-onto-point describes the case in which $h(N)$ is a single point outside the extension of $F$ at $h$.

*General argument `arguments/intensional-choice-moved-instances`. It requires that There is a necessarily instantiated entity $F$ of some type $\sigma t$ at the evaluation object such that, for every entity $G$ of that type there, some world $h$ that counts for necessity there has every member of $F$'s extension at $h$ sent to something else by a permutation of the domain that preserves $G$'s extension at $h$. (The usual case: entities are [[symmetry-constraint|symmetric]] and [[pinning|pinned down]] by small sets of points, and for every pinning set $N$ there is an arrow $h$ (where tables are compared by a filter, one in every large set of the arrows compared) such that each member of $F$'s extension at $h$ is moved by a symmetry $g$ of $h$'s target that fixes $h(N)$ pointwise, with $g\circ h$ again an arrow. If the model is obtained by compactness from models with the same true pure sentences, this is required of those.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "some world that counts" may be read as some arrow in each large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: $F$ holds, at every loop, of the propositions that $a$ survives (each false at the sinks), and at the sinks of everything. Given $N$, let $h$ be a loop that deletes all of $N$. Some invertible loop, which preserves the colours or labels, moves any given point; it fixes the generic filter and so preserves the extension of $G$ at $h$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Stated for permutations that preserve the extension of $G$, with symmetry and pinning as the usual case, so that it no longer requires symmetric-domains and covers infinite pinning sets, sinks and symmetries that are not arrows.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: Let the finite set $F$ pin the table of $S$ down and exchange two points outside it in one class: a colour-preserving loop, which exchanges the propositions that the one survives and that the other does (false at the sinks). By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Arithmetic disagreement with Grz and no possible continuum, 24 December 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Cohen cuts with an elementary arithmetic exit, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Arithmetic exits, finite vetoes and reversible classes, 25 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Complete scalar algebras at a restricted arithmetic exit, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/cohen-cuts.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
