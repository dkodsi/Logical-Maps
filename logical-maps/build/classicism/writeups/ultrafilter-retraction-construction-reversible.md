# Retraction with an optional stack or Stone exit [stack with reversible moves]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Finite Weak Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is finite.
- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **ND.** Distinct things of any type are necessarily distinct.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Work in the universe of sets. Two kinds of [[core-and-stages|stage]] alternate, roots and sites: an [[roots-and-entrances|entrance]] leads from a root to a site, and a [[loops-and-returns|return]] from a site to a root. The entrance indices are the natural numbers. A fixed free ultrafilter on them takes the place of the filter of cofinite sets used in [[reduced-power-retraction]]. An entity of relational type at the root is a pair. One part is its actual extension, a set of tuples of root entities. The other is a sequence of extensions at the site, two sequences being identified when they agree for almost all indices, in the sense of the ultrafilter ([[reduced-returns]]). There are loops at the root in one version only. An entity at the site is a pair too: an extension there together with a root entity, which the return gives back. The entrance at $n$ takes a root entity $x$ to the $n$th member of its sequence together with $x$. This structure, with one root and one site, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]]. There is no forcing entrance. No Cohen reals are added. Nothing else is entered, except in the version with a Stone exit. The individuals are the natural numbers at both stages, unaffected by all moves, unless the version says otherwise. The designated point is the initial root. Relational constants denote top.

The site has the further moves $H_j$ and $J$ of the version `fixed`, and there is one individual at each stage. The root has additional loops $a_{b,j,d}$, each its own inverse and otherwise unrelated, where $b$ ranges over an uncountable set of blocks, $j$ over the order $(\omega_1^*+\omega_1)\times\mathbb Q$, and $d$ is 0 or 1. The external symmetries act separately in each block, by order automorphisms on $j$ and by the *flip*, which exchanges the two values of $d$. An entity is admitted when it is fixed by all symmetries that fix some countable set of blocks pointwise ([[external-support]]), and moreover, after any sequence of loops and in each block, it is fixed by the loops with $j$ high enough, and the loops with $j$ low enough take it to something fixed by the flip of that block; and all but countably many blocks have only loops that fix it.

Where a version has more moves, an entity has an extension after each finite sequence of moves, and two tables are identified when they agree along a tree of such sequences in which each member is continued by every return, every loop and almost every entrance. All entities of the kind described are admitted unless a restriction is stated.

*A member of the group Reduced-power retractions, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Weak Rigidity, □Finite Inextensibility, □Potential Infinity (type t), Possible Infinity (type t).

Each point has its own entrances and return, so the two finiteness tests apply everywhere. Iterated returns inside the stack give arbitrarily many site propositions.

*Write-up: [ultrafilter-stack](ultrafilter-stack.html). Address: `ultrafilter-retraction-construction-reversible#stack`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds ND. Fails Transversal.

Returns and inverse words recover distinctions. A selected name would have to respect the flip of a block and distinguish its two colours.

*Write-up: [ultrafilter-stack](ultrafilter-stack.html). Address: `ultrafilter-retraction-construction-reversible#reversible`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails □Countable Boolean Completeness (type t).

At the object given by the condition, Countable Boolean Completeness fails at type $t$, so it is not necessary there or at the evaluation point. Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join-somewhere`. It requires that At some object reachable from the evaluation point there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. In a model that compares tables along a filter or trees, a reachable object is the target of some entrance in every set of entrances belonging to the filter. Here: At the later stage, whose moves include the entrances $H_j$ and the return $J$, let $p_k$ be true exactly after $k+2$ successive entrances $H_j$, with false entries at the root. Let $z$ be entailed by every $p_k$. For each $n$ let $k(n)$ be the greatest $k\le n$ such that, beyond the entrance numbered $n$, $z$ is true wherever $p_0,\dots,p_k$ are, as the model compares tables (if there is none, let $r$ be false there); $k(n)$ exceeds any given number for almost all $n$. Let $r$ be true, beyond the entrance numbered $n$, exactly where $p_{k(n)}$ is. Then $r$ is compatible with $z$, being true after almost every entrance only where $z$ is, and incompatible with each $p_k$, since $k(n)\ne k$ for almost all $n$. The symmetries and the restrictions on tables do not affect these propositions, so the property that holds of just the $p$'s, and the pairing with numerals, continued unchanged wherever those restrictions require, are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At every stage every set of tuples that has a finite support, or in the reversible version the kind of support required there, is the actual extension of some entity, and identity is literal. The set of the properties with finite extension is fixed by every symmetry, so some entity has it as its extension. In the version with a complete atomless algebra: every set of tuples is an actual extension, and identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: At the later stage the extensions after the finite sequences of moves $H_j$ and $J$ are independent, up to the filter, so for example the propositions true exactly after $k$ returns $J$, for different $k$, are different. At the root, fix a block $b$. For each place $c$ in the order of its loops there is a proposition false at present that some loops at places below $c$ make true and that every loop at $c$ or above leaves unchanged. These are different for different $c$. In the version with a complete atomless algebra: the propositions at the root form the product of the two-element algebra and $L$, which is infinite, and at the site there are more. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □.3.

At any object that can be reached: suppose .3 fails for $p$ and $q$: some world seen has $\Box p\land\neg q$ and some world seen has $\Box q\land\neg p$. Then $p$ is necessary at the first and $q$ at the second, but $p$ is false at the second and $q$ at the first, against the condition. So .3 is true at every world, and hence necessary.

*General argument `arguments/nested-futures-necessary-dot-three`. It requires that What nested-futures says of the evaluation object holds at every object that can be reached from it, itself included. Here: From the root every world seen can return, and any loops at the root are invertible. At the later stage a world after $m$ unmatched returns $J$ (if there are any) sees almost all worlds after at least $m$ of them, and every world there sees the root and what lies beyond it; two worlds beyond the root see each other's futures by returning to it. In the version with a complete atomless algebra: a proposition of the root that is necessary at the site after a set of entrances that is not negligible is necessary after the return, and so is the top element. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: In these versions there is one individual at each stage; in the version with a Stone exit this includes the stages of Stone retraction with an atomless intermediate algebra. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: In these versions there is one individual at each stage; in the version with a Stone exit this includes the stages of Stone retraction with an atomless intermediate algebra. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, retraction with an atomic forecast, 24 December 2026.
- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, the reduced-power retraction, 26 November 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, An entrance that hides a stack, 25 December 2026.
- **Astra via Kodsi, 25 Dec (Stone exit)** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, unrestricted Stone exit, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Relational Choice, maximalist exits and tagged returns, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Symmetries of the stack and retraction, 25 December 2026.
- **New R-to-T via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Inverse images on the stack, 26 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Retraction with a complete atomless quotient, 26 December 2026.
- **Sikorski** — Roman Sikorski, homomorphism extension theorem, Annales de la Société Polonaise de Mathématique 21 (1948), 332–335.

<p class='cert'>Record: <code>topics/classicism/models/ultrafilter-retraction.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
