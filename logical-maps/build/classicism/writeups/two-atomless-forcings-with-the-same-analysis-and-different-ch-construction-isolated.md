# Two Boolean coordinates with different CH [a Cohen extension and infinitely many atoms]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

Work in the indicated universe. The algebra $A$ is a product of two complete Boolean algebras, described at the end. There is a domain of individuals, whose size is also stated at the end. Set $B=A$. To obtain ordinary truth values, pass to a countable elementary substructure of the structure described next, and choose an ultrafilter on its algebra which, whenever it contains the value of an existential statement with parameters from the substructure, also contains the value of some instance. A proposition is true when it belongs to the ultrafilter, and necessary when it is top. The set of all such ultrafilters, each seeing every other, gives an equivalent model with ordinary worlds. Set $D_t=B$ and $D_{\sigma\tau}=D_\tau^{D_\sigma}$ for each admitted type $\sigma\tau$ with $\tau\ne e$. Use ordinary application and abstraction, Boolean connectives, meets and joins for the quantifiers, and crisp identity at every type. Thus $\Box p$ has value $\top$ if $p=\top$ and $\bot$ otherwise. Constants of Σ may denote any entities of the substructure.

The construction is carried out in an arbitrary model of ZFC, unless a universe is named below.

This is not literally an [[action-model|action model]]. Work in Gödel's $L$, with one individual. The first factor of $B$ is the algebra of the forcing that adds $\aleph_2$ Cohen reals, and the second is the algebra of all sets of natural numbers. The ultrafilter consists of the propositions that lie above a chosen atom $\{n\}$ of the second factor.

*A member of the group Full Boolean-valued models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □ND. Fails Non-contingency of the Continuum Hypothesis.

Identity is crisp throughout. Membership values of names on the ground labels supply every relation needed in the two interpretations of CH. Both coordinates admit real structures, at least at $t$.

*Write-up: [two-atomless-forcings-with-the-same-analysis-and-different-ch](two-atomless-forcings-with-the-same-analysis-and-different-ch.html). Address: `two-atomless-forcings-with-the-same-analysis-and-different-ch-construction-isolated#labels`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Necessity of Analysis.

Only the Cohen coordinate adds a real. The same structures as for CH disagree on whether every real is constructible.

*Write-up: [two-atomless-forcings-with-the-same-analysis-and-different-ch](two-atomless-forcings-with-the-same-analysis-and-different-ch.html). Address: `two-atomless-forcings-with-the-same-analysis-and-different-ch-construction-isolated#changing-analysis`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Functional Choice, Mathematical Possibilism.

Before restriction, a principal atom admits every actual choice function. With one individual the ordinal benchmark is finite, so finite intervals suffice. Keeping this atom in the elementary restriction preserves both conclusions.

*Write-up: [two-atomless-forcings-with-the-same-analysis-and-different-ch](two-atomless-forcings-with-the-same-analysis-and-different-ch.html). Address: `two-atomless-forcings-with-the-same-analysis-and-different-ch-construction-isolated#isolated-points`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, applying elementary restriction to the isolated coordinates of GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □ND, □BF.

At any type $\sigma$, the value of $x\ne y$ is $\bot$ or $\top$ and is therefore fixed by $\Box$. For a predicate $X$ on $D_\sigma$, both $\bigwedge_x\Box X(x)$ and $\Box\bigwedge_x X(x)$ are $\top$ if all the $X(x)$ are $\top$, and $\bot$ otherwise. So each universally closed instance of ND and BF has value $\top$, as does its box.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#crisp-identity-and-barcan`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, combining the Boolean calculations in the members, 2026-12-25.*

### Holds □Intensional Choice.

Here $\Box p$ is $p=\top$, so $\Box\exists x\, .\,Fx$ says $\bigvee_{x\in D_\sigma}F(x)=1_B$. Well-order $D_\sigma$ and put $G(x):=F(x)\land\neg\bigvee_{y<x}F(y)$. Then $G\le F$ pointwise, the $G(x)$ are pairwise disjoint, and $\bigvee_xG(x)=\bigvee_xF(x)=1_B$. With crisp equality $\exists x\, .\,(Gx\land\forall y\, .\,(Gy\to y=x))$ has value $\bigvee_x(G(x)\land\bigwedge_{y\ne x}\neg G(y))=\bigvee_xG(x)=1_B$, and so does its box. The function domains are full, so $G$ is in the domain. Every closed instance has value $1_B$, so Intensional Choice holds necessarily.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#disjoint-refinement`. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, at Cian Dorr's suggestion, 2026-10-03.*

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Transferred from full-boolean-valued-atom-and-atomless. The argument uses only complete Boolean values, full domains, crisp equality and a ground well-order.

### Holds Modal Well-Ordering, □Transversal Choice.

Give $D_\sigma$ a ground well-order, interpreted by its crisp characteristic function (reflexive for the order, strict for $<$). For any predicate $P$, the values $P(y)\land\neg\bigvee_{z<y}P(z)$ are disjoint with join $\bigvee_y P(y)$, by induction on the initial segments of the order. These are exactly the values of being the least instance of $P$. Hence the order is necessarily a well-order.

For a binary relation $R$ let $b$ be the Boolean value of its being an equivalence relation. Fullness supplies the single predicate $F(y)=\neg\bigvee_{z<y}R(z,y)$. On $b\land R(x,y)$ we have $R(z,y)\leftrightarrow R(x,z)$ for every $z$, by symmetry and transitivity. Thus $b\land R(x,y)\land F(y)$ is the preceding disjoint refinement for $P(y)=b\land R(x,y)$. Its join over $y$ is $b$ by reflexivity. With crisp identity this gives exactly one selected member in each class throughout $b$. The closed implication therefore has value $\top$, as does its box.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#first-in-each-class`. By Claude Fable 5.1 (Anthropic), at Cian Dorr's request, 2026-10-03.*

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Transferred the least-member argument from full-boolean-valued-atom-and-atomless and included the well-order calculation used by the two countably closed members. The calculation works directly below the equivalence value, avoiding any transfer claim for arbitrary box-free formulas with identity between relations.

### Holds □Axiom of Infinity (type t).

As $\Box p$ is $p=\top$, it suffices that the Axiom of Infinity at type $t$ has value $\top$. Let $\Phi\in D_{(tt)t}$ send $X\in B^{B}$ to $\bigvee_F\bigwedge_{b\notin F}\neg X(b)$, the join over the finite sets $F\subseteq B$: the value of the claim that $X$ holds of only finitely many propositions. It is in the domain, which holds every function, and so is $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, whose value at $Y$ is $\bigwedge_X(Y(X)\to\Phi(X))$. $W\mathbf 0_t$ has value $\top$, since $\mathbf 0_t(X)=\bigwedge_b\neg X(b)\le\Phi(X)$, taking $F=\varnothing$. And $WY\le W(\operatorname{Suc}_tY)$: $\operatorname{Suc}_tY(X)=\bigvee_y X(y)\land Y(X_y)$, where $X_y$, the value of $\lambda u\, .\,Xu\land u\ne y$, agrees with $X$ except that $X_y(y)=0$, equality being crisp; so $\Phi(X_y)\le\Phi(X)$, each $F$ for $X_y$ giving $F\cup\{y\}$ for $X$. Hence the value of $\operatorname{FiniteCardinality}_t(Z)$ is at most that of $WZ$, and that of $\operatorname{FiniteCardinality}_t(Z)\land Z(\lambda u\, .\,\top)$ is at most $\Phi(\lambda u\, .\,\top)=\bigvee_F\bigwedge_{b\notin F}\bot=\bot$, $B$ being infinite, as $A$ is in every member. So the existential has value $\bot$ and the Axiom value $\top$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-axiom-of-infinity-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: All functions from tuples to the algebra are admitted, and identities have the value top or bottom. So the relational entities are all the names for sets of tuples of members of the ground domains, as the Boolean-valued universe has them. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

Let $R$ be the entity that the condition gives for the type. At every world that counts for necessity its extension is a transitive, antisymmetric and total relation on the domain there, and the extension of any property there has a least element if it is not empty. This is what $\operatorname{WO}(R)$ says at that world, so $\Box\operatorname{WO}(R)$ is true at the evaluation object. Only one entity's extensions are inspected, and "every world that counts for necessity" is whatever $\Box$ means in the model: every arrow in an action model, almost every arrow where tables are compared by a filter. In a Boolean-valued model $\operatorname{WO}(R)$ has value one at every such world. In an ultraproduct the principle holds because it holds in each factor.

*General argument `arguments/modal-well-ordering-uniform-well-orders`. It requires that For each type there is an entity $R$ at the evaluation object whose extension, at every world that counts for necessity there, is a well-order of the domain of that type at the world: every nonempty extension that a property has there contains a least element. (In a Boolean-valued model, all this has value one.) If the model is an ultraproduct or is obtained by compactness, this is required of each factor. The usual case: a table is admitted that has at every arrow one well-order, chosen outside the model, of the domain at the arrow's target. The model need not be an action model. The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: Take the relation whose value is top or bottom according to a fixed well-order of the domain in the ground universe. For any property $X$, the join of its values is below the join over $x$ of the meet of $X(x)$ with the complements of the values of $X$ at earlier members, by induction along the order; so the claim that $X$ has a least instance if it has any has value top. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every world. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every world. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two atomless forcings with the same analysis and different CH, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Reusing the analysis models, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/two-atomless-forcings-with-the-same-analysis-and-different-ch.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
