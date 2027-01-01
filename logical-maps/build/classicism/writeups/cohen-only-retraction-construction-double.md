# Cohen entrances, atoms and rigid images [two returns]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the single-return case, 24 December 2026.</p>

## Package

- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

There is one site $F$ for each $G$. Its only arrow to a site is its identity, but two arrows return from it to the ground. So an entity at $F$ consists of an extension and two ground entities, which may differ.

In every version, $M$ is a countable transitive model of enough of ZFC together with $V=L$, and $G$ ranges over the $M$-generic filters for the forcing that adds $\aleph_2$ Cohen reals. The base object $R$, *the ground*, has domains built in $M$. For each $G$ there are further objects, the *sites*, with domains built in $M[G]$. The setting says which arrows there are between the sites over one $G$, and which arrows return from a site to the ground. There is one arrow from $R$ to each site. An arrow into a site followed by a return is the identity on ground entities; a return followed by an arrow into a site need not be the identity. The individuals are the natural numbers at every object, and every arrow fixes them.

A relational entity at $R$ consists of an extension, which may be any set in $M$ of tuples from the ground, and a single forcing name that specifies for all $G$ at once its extensions at the arrows into the sites. A relational entity at a site consists of an arbitrary extension in $M[G]$ for each arrow from it to a site, and, for each return, an arbitrary ground entity, to which that return carries it. When a ground entity is carried to a site, it is itself the ground entity stored for every return, so nothing is forgotten.

The model is evaluated at $R$. Constants of type $e$ denote zero, and relational constants denote the top element of their type.

*A member of the group A ground and its forcing extension, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Rigid Comprehension, □Inextensible Comprehension.

Send each current field to its exact image through the unique direct entrance to each site. A return to the ground restores every member. Fresh site extensions can use empty return coordinates for Inextensible Comprehension.

*Write-up: [cohen-only-retraction](cohen-only-retraction.html). Address: `cohen-only-retraction-construction-double#ground-images`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Functional Choice, □Axiom of Infinity (type e), □Axiom of Infinity (type t), □Atoms are self-atoms. Fails □Countable Boolean Completeness (type t), Necessity of Analysis, Non-contingency of the Continuum Hypothesis.

Either return recovers each input, so chosen ground outputs can be prescribed on its entrance images. Ground atoms can be instantiated only at the ground. A new real picks a family with no join in the ground coordinate, and forcing changes both analysis and CH.

*Write-up: [cohen-only-retraction](cohen-only-retraction.html). Address: `cohen-only-retraction-construction-double#recoverable`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Strong Actuality.

The only true scalar atom acquires two independently restrictable return coordinates at the entrance.

*Write-up: [cohen-only-retraction](cohen-only-retraction.html). Address: `cohen-only-retraction-construction-double#independent-returns`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Actuality.

At $R$ and at each site the proposition true at the identity alone is admitted, and it entails every truth. So Actuality holds necessarily.

*Address: `cohen-only-retraction-construction-double#identity-alone`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: The extensions at the ground are all sets of tuples in $M$ (in the fork, all names for such sets, read in $M[G]$), and those at a site all sets of tuples in $M[G]$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Countable Boolean Completeness (type t).

At the object given by the condition, Countable Boolean Completeness fails at type $t$, so it is not necessary there or at the evaluation point. Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join-somewhere`. It requires that At some object reachable from the evaluation point there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. In a model that compares tables along a filter or trees, a reachable object is the target of some entrance in every set of entrances belonging to the filter. Here: Let $a_0,a_1,\dots$ be infinitely many pairwise incompatible propositions, given by a sequence in the ground, and let $c$ be an infinite set of numbers, with infinite complement, generic over the ground, so that no infinite ground set is included in it or in its complement. At a site, whose actual extensions are arbitrary sets of the forcing extension, the $a_n$ are taken as ground propositions, reached by the return and false at the site itself. The property with extension $\{a_n:n\in c\}$ is admitted there. If $z$ is entailed by all $a_n$ with $n\in c$, the set of $n$ for which $a_n$ entails $z$ is in the ground and includes $c$, so it contains some $n\notin c$, and $r$ may be $a_n$. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

Let $R$ be the entity that the condition gives for the type. At every world that counts for necessity its extension is a transitive, antisymmetric and total relation on the domain there, and the extension of any property there has a least element if it is not empty. This is what $\operatorname{WO}(R)$ says at that world, so $\Box\operatorname{WO}(R)$ is true at the evaluation object. Only one entity's extensions are inspected, and "every world that counts for necessity" is whatever $\Box$ means in the model: every arrow in an action model, almost every arrow where tables are compared by a filter. In a Boolean-valued model $\operatorname{WO}(R)$ has value one at every such world. In an ultraproduct the principle holds because it holds in each factor.

*General argument `arguments/modal-well-ordering-uniform-well-orders`. It requires that For each type there is an entity $R$ at the evaluation object whose extension, at every world that counts for necessity there, is a well-order of the domain of that type at the world: every nonempty extension that a property has there contains a least element. (In a Boolean-valued model, all this has value one.) If the model is an ultraproduct or is obtained by compactness, this is required of each factor. The usual case: a table is admitted that has at every arrow one well-order, chosen outside the model, of the domain at the arrow's target. The model need not be an action model. The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: At the ground a well-order in $M$ of the domain; at the arrows into the sites, one name for a well-order of the domain there. A return brings the same ground entity back. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At a site every set in $M[G]$ of tuples of arguments is the actual extension of some entity, and at $R$ every set in $M$ is; and these universes are right about which of their sets are finite. In the version `fork` an extension at $R$ assigns values in the forcing algebra, and the property that assigns to each entity the value with which its extension is finite is admitted. It holds in the world determined by $G$ of just the entities with a finite extension there. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: The individuals are the natural numbers at every object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At a site every set in $M[G]$ of tuples of arguments is the actual extension of some entity, and at $R$ every set in $M$ is; and these universes are right about which of their sets are finite. In the version `fork` an extension at $R$ assigns values in the forcing algebra, and the property that assigns to each entity the value with which its extension is finite is admitted. It holds in the world determined by $G$ of just the entities with a finite extension there. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: There are infinitely many propositions at $R$, since a name can give any value in the forcing algebra to a proposition at the sites. An entity at a site includes, for each return, an arbitrary ground entity, so there are infinitely many propositions there too. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Rigid power with new reals and changing analysis, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two returns from a Cohen site, A Cohen entrance to a two-return category and Atomless grounds with a fork before return, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/cohen-only-retraction.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
