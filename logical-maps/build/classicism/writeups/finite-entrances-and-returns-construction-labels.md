# Finite approximations at the entrance [finite labels]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **ND.** Distinct things of any type are necessarily distinct.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ □Finite Rigidity.** Necessarily, every rigid relation, including a proposition, is finite.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Work in the universe of sets. There is a root $R$ and, in place of a single site, a family of sites $S_i$, so that the site changes with the index of the entrance. An [[roots-and-entrances|entrance]] $H_i$ leads from $R$ to $S_i$ and a [[loops-and-returns|return]] $J$ from $S_i$ to $R$. The indices, and the ultrafilter by which sequences are compared, are given with the version. At each relational type an entity $x$ of the root is a pair $(X,[Y])$: any extension $X$ at $R$, and the [[reduced-returns|germ]] of a sequence whose $i$-th term $Y_i$ is an extension at $S_i$. The root has arrows to itself other than the identity in one version only. An entity of $S_i$ is a pair $(Z,x)$ of an extension $Z$ at $S_i$ and an entity $x$ of the root, on which some versions place a restriction. The return $J$ sends $(Z,x)$ to $x$. The entrance $H_i$ sends $(X,[Y])$ to $(Y_i,(X,[Y]))$. Since $Y_i$ depends on the representative chosen, a single $H_i$ is not a map on entities. Only statements about almost all $i$ are well defined, so this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]: necessity at $R$ is truth at $R$ and at $S_i$ for almost all $i$, and C is verified directly in the write-up. There is no forcing entrance. No Cohen reals are added. There are no entrances into [[terminals|sinks]] or old models. The individuals are given with the version. The designated point is the initial root. Individual constants denote zero, or the single individual, and relational constants denote top.

There is one individual. Fix a countably infinite set $A$ of labels, acted on by all its permutations. The sites are indexed by the nonempty finite sets $F\subset A$. An entity of the root is an extension together with an extension $Y_{a,F}$ at $S_F$ for each label $a$ and each finite $F$ containing $a$. The whole is required to have finite [[pins-and-supports|support]] under permutation of the labels. Two such arrays are identified when, for each $a$, they agree for almost all $F$ containing $a$; by finite support this depends only on the size of $F$, and a free ultrafilter on sizes decides it. At $S_F$ the root value must be fixed by every permutation fixing each member of $F$.

*A member of the group Reduced-power retractions, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds ND, Gallin Extensional Comprehension, Plenitude, B for sentences of Σ, Axiom of Infinity (type t). Fails □Axiom of Infinity (type t).

Each site has finitely many scalar labels. Orbit representatives for a functional graph can be corrected to respect their stabilizers, which gives Plenitude at the root.

*Write-up: [finite-entrances-and-returns](finite-entrances-and-returns.html). Address: `finite-entrances-and-returns-construction-labels#labels`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails □Finite Rigidity.

Let $R$ be the entity, of type $\sigma t$, at $V$. It is rigid there: if every member $x$ it has is necessarily $S$, then at any arrow $h$ out of $V$ every member of $R$ is the image of such an $x$, and so is $S$; hence $R$ entails $S$. The converse is clear, since the images of the members it has remain members. The same holds after any further arrow, by the assumption about all arrows out of $V$, so $R$ is rigid. But $R$ is not finite at $V$: the property of being an entity with a finite extension, mentioned in the condition, holds of the empty entity and is closed under adding one member, and it does not hold of $R$. So at $V$ some rigid property is not finite, and Finite Rigidity is false there. Hence it is not necessary.

*General argument `arguments/infinite-rigid-relation`. It requires that At some object $V$ that can be reached from the evaluation point there is an entity of relational type $\sigma t$ whose extension at the identity is infinite, and whose extension at each arrow out of $V$ consists exactly of the images there of the members it has at the identity. And the domain at $V$ contains a property of entities of type $\sigma t$ whose extension at the identity of $V$ holds only of entities with a finite extension there, and among them of the empty entity, and is closed under adding one member. (The model need not be an action model; for arrows then read the worlds that count for necessity.) Here: At a site fix an entity $x$ of the root of a type at which the site has infinitely many extensions. The relation holds there, and after any loop, of the entities of the site with root value $x$; at the root and beyond, of the images of $x$ alone. Extensions at the site are arbitrary. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: Take the universe at the root and at the sites, and an ultrapower of it, which has the same analytical truths, at the ultrapowers to which entrances lead. An entity of a site has any extension there, so the group is trivial at the sites. At the root it is trivial also with finite individuals, with translations and with a constant tail, where every set of tuples is an actual extension (with translations the table may have it at every sequence). In the setting `labels` it is, at the root, the group of permutations of $A$, with the subgroups fixing finitely many labels: a set with such a support is an actual extension. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □.3.

At any object that can be reached: suppose .3 fails for $p$ and $q$: some world seen has $\Box p\land\neg q$ and some world seen has $\Box q\land\neg p$. Then $p$ is necessary at the first and $q$ at the second, but $p$ is false at the second and $q$ at the first, against the condition. So .3 is true at every world, and hence necessary.

*General argument `arguments/nested-futures-necessary-dot-three`. It requires that What nested-futures says of the evaluation object holds at every object that can be reached from it, itself included. Here: From the root every world seen can return. From a site one sees the site itself and, by the return, the root and what lies beyond it, where any two worlds see each other's futures by returning. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **New R-to-T via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite entrances and returns, Possibility+ with restricted rigidity and comprehension, and Rigidity under returns, 26 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite scalar entrances with unrestricted extensions, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/finite-entrances-and-returns.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
