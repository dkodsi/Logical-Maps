# Coloured cofinite cuts with an arithmetic exit [a sink with the same arithmetic]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the original disagreement model, 24 December 2026, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, two readings of the version with fixed exits, 27 December 2026.</p>

## Package

- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Rigid Rigidity.** Necessarily, being rigid is a rigid property of relations, including propositions.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.

## Definition

The source is the base object $o$. Let $M$ be a countable transitive model of enough of ZFC, and let $A$ be a countably infinite set of [[words-and-coefficients|index points]]. A generic filter partitions $A$ into infinitely many infinite classes and gives each class its own Cohen real; call this real the *colour* of the points in the class. The loops at $o$ are the colour-preserving bijections from a cofinite subset of $A$ onto the whole of $A$. A loop thus deletes finitely many points and rearranges the rest. Loops compose as partial maps.

An arrow $j$ leads from $o$ to an object $K$ whose only arrows are its own loops, and $j$ [[loops-and-returns|absorbs]] every loop at $o$, so $jh=j$. The last paragraph describes $K$, and says whether there is a second arrow of this kind. The individuals are the same at every object, and every arrow fixes them. Constants of type $e$ denote a fixed individual, and relational constants denote the top element of their type. Evaluate at the source.

An entity at $o$ of a relational type consists of an entity of $K$, to which $j$ carries it (and likewise for the second arrow, if there is one), which is arbitrary unless the last paragraph restricts it, and a table in $M$ assigning Boolean values to tuples of arguments at each loop. The table must be [[pinning|finitely pinned]]: for some finite $F\subseteq A$, its values at $h$ depend only on which points of $F$ the loop $h$ deletes and where it sends the others. It must also be [[symmetry-constraint|symmetric]] under the permutations of $A$, which act on the Boolean values too, and it must respect identity of arguments. The generic filter turns the Boolean values into extensions, and two entities are identified if they then have the same extensions at all loops and are carried to the same entities at the sinks.

There is one arrow from the base object to a sink $K$. $K$ is a countable one-object [[action-model|action model]] with infinitely many individuals. It satisfies the same sentences as the base object satisfies when there is no sink, but it has an additional number, fixed by all its loops. So the base object and $K$ agree on every arithmetical sentence, although $K$ has a nonstandard number.

*A member of the group Generic labelled classes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Grz, □Grz, Second-Order Analytic Necessitism.

Delete maximally many pinned sites retaining truth, or continue in an exit where the scalar can hold. The erasures reduce the support of any real code to that of its structure, missing a fresh real.

*Write-up: [cohen-cuts](cohen-cuts.html). Address: `cohen-cuts-construction-agreement#cuts`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □.2, □BF, □Axiom of Infinity (type e), □Inextensible Comprehension, □Atomlessness, □Rigid Rigidity. Fails Arithmetic Necessitism.

Permutations invert the ordinary moves on any finite pin. At the sole exit unrestricted coordinates give lifts and inverse images lift rigid relations. Source numbers still miss an exit number despite necessary infinity.

*Write-up: [cohen-cuts](cohen-cuts.html). Address: `cohen-cuts-construction-agreement#infinite-domain`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Necessity of Arithmetic.

At every type arithmetic is standard at the source and elementarily equivalent at the exit.

*Write-up: [cohen-cuts](cohen-cuts.html). Address: `cohen-cuts-construction-agreement#elementary`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Intensional Choice.

Intensional Choice fails. For an index point $a$ let $L_a$ be the proposition true at the loops that do not delete $a$ and false at the sinks. Let $F$ hold at each loop of just the propositions $L_a$, for all the index points $a$, and at the sinks of the necessary proposition alone. It is admitted, with empty pin, and necessarily has instances. Suppose that $G$ entails $F$ and necessarily has exactly one instance. Let the finite set $N$ pin $G$, and let $h$ be a loop that deletes every member of $N$. After $h$ the pin of $G$ is empty, so its extension is unchanged by the colour-preserving permutations of the index points. The one instance of $G$ after $h$ is some $L_a$. But one of these permutations moves $a$ to another point $b$ of the same class, which is infinite, so $L_b$ is an instance of $G$ too, and it is distinct from $L_a$, because some loop deletes one of the two points and not the other.

*Address: `cohen-cuts-construction-agreement#every-point-moves`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: The propositions of $K$ are infinite and countable in number. Take infinitely many pairwise incompatible ones, and let $a_0,a_1,\dots$ be the propositions of the evaluation object that have these as their components there and are false elsewhere. There are only countably many propositions at $K$, so some infinite set $E$ of numbers is, for no proposition $z$ of the evaluation object, the set of all $n$ for which $a_n$ entails $z$. Let the $p$'s be the $a_n$ with $n\in E$. If they all entail $z$, then some $a_n$ with $n\notin E$ entails $z$ too, and $r$ may be that $a_n$. The enumeration and $E$ are taken in the ground model, which contains the component, an enumeration of it, and the tables of the evaluation object, and the loops and symmetries of the evaluation object do not change components at $K$, so they leave any set of the $a_n$ as it is; so the property and the pairing with numerals are admitted. (The property is given by the Boolean value of "$x$ is one of the $a_n$ with $n\in E$", which respects identity.) By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: For two index points $a$ and $b$, the proposition true at the loops that delete $a$ and at the sinks, and the same for $b$. A deleted point stays deleted, and either can be deleted without the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Intensional Choice.

At the type of the condition's $F$. Suppose $G$ entails $F$ and is necessarily uniquely instantiated. Let $h$ be the world that the condition gives for $G$, and let $\{y\}$ be the extension of $G$ at $h$. Then $y$ is in the extension of $F$ at $h$, since $G$ entails $F$. By the condition a permutation moves $y$ and preserves the extension of $G$ at $h$; so that extension also contains something other than $y$, a contradiction. $F$ is necessarily instantiated, so Intensional Choice fails for it. In the usual case let the set $N$ pin $G$ down and take $h$ and $g$ as described there. Since $g\circ h$ agrees with $h$ on $N$, the extension of $G$ at $g\circ h$ is the same as at $h$; by symmetry it is also the image of that extension under $g$. So $g$ preserves the extension of $G$ at $h$. The condition collapse-onto-point describes the case in which $h(N)$ is a single point outside the extension of $F$ at $h$.

*General argument `arguments/intensional-choice-moved-instances`. It requires that There is a necessarily instantiated entity $F$ of some type $\sigma t$ at the evaluation object such that, for every entity $G$ of that type there, some world $h$ that counts for necessity there has every member of $F$'s extension at $h$ sent to something else by a permutation of the domain that preserves $G$'s extension at $h$. (The usual case: entities are [[symmetry-constraint|symmetric]] and [[pinning|pinned down]] by small sets of points, and for every pinning set $N$ there is an arrow $h$ (where tables are compared by a filter, one in every large set of the arrows compared) such that each member of $F$'s extension at $h$ is moved by a symmetry $g$ of $h$'s target that fixes $h(N)$ pointwise, with $g\circ h$ again an arrow. If the model is obtained by compactness from models with the same true pure sentences, this is required of those.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "some world that counts" may be read as some arrow in each large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: $F$ holds, at every loop, of the propositions that $a$ survives (each false at the sinks), and at the sinks of everything. Given $N$, let $h$ be a loop that deletes all of $N$. Some invertible loop, which preserves the colours or labels, moves any given point; it fixes the generic filter and so preserves the extension of $G$ at $h$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Stated for permutations that preserve the extension of $G$, with symmetry and pinning as the usual case, so that it no longer requires symmetric-domains and covers infinite pinning sets, sinks and symmetries that are not arrows.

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
