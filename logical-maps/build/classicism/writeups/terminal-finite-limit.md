# Unbounded finite individual domains by compactness

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **Extensionality.** At each relational type, coextensive relations are identical; include the nullary propositional case.
- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

For each positive integer $m$ let $M_m$ be the model with exactly $m$ individuals described below. The factors are these models; in the version `free`, where $M_m$ depends also on a finite set of sentences, there is one for each $m$ and each such set. $U$ is an ultrafilter that contains, for each index, the set of the indices with at least as large an $m$ (and, in the version `free`, at least as large a set of sentences). Regard each factor as a many-sorted first-order structure, with sorts for the arrows and for each type, composition, transport, application, the logical constants, the constants of Σ, and a predicate on the sort of $t$ for truth at the evaluation point. By Łoś's theorem a first-order sentence holds in the ultraproduct of the factors over $U$ iff it holds in $U$-many factors. The conditions on a model of C (closure under each fixed term among them) and the truth of each fixed sentence of the object language are such sentences, one at a time, so the ultraproduct is a Henkin model of C, and a sentence of the object language is true in it iff it is true in $U$-many factors (see the write-ups). It is not full: its domains consist of the internal entities, hyperfinite where the factors are finite. The model is the ultraproduct $M$ of the factors over $U$ itself, its evaluation point being the class of the factors' evaluation points.

The interpretation of Σ is that of the factors.

So every sentence true in all the factors from some index on is true in the model; these include every instance of the Infinity Schema at $e$. Nothing else about the ultraproduct is used, and any Henkin model of these sentences, obtained by compactness, would do as well.

$M_m$ is the full extensional model on $m$ individuals: one object, with only its identity arrow, where every relation on the domains is admitted. Names are interpreted arbitrarily.

*A member of the group Ultraproducts and hyperfinite models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Infinity Schema (type e). Fails Potential Infinity (type e).

In each factor the numeral one greater than the bound counts no possible extension of individuals. Thus the same denial of Potential Infinity persists while each standard finite lower bound can be imposed at the source.

*Write-up: [finite-and-shrinking-limits](finite-and-shrinking-limits.html). Address: `terminal-finite-limit#finite-bound`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Extensionality.

A single point with relations interpreted as extensions gives Extensionality.

*Write-up: [finite-and-shrinking-limits](finite-and-shrinking-limits.html). Address: `terminal-finite-limit#terminal`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Finitude, Functional Choice, Well-Ordering.

Each verdict holds in every factor $M_m$ (for $m\ge2$ where it matters), at the same instance, and so in the model obtained by compactness. A full extensional model on finitely many individuals has finitely many entities of each type, and every set of tuples and every function on the domains is available. So every relation has a finite cardinality, a serial relation includes the graph of an operation, and every domain is well-ordered by a relation.

*Address: `terminal-finite-limit#finite-domains`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Second-Order Analytic Necessitism, Analytic Necessitism, Necessity of Second-Order Analysis.

All three principles hold, vacuously. An instance of Analytic Necessitism or of its second-order form at a type $\sigma$ has as antecedent that there could be a real number structure at $\sigma$, which is false at the evaluation point. Each disjunct of an instance of the Necessity of Second-Order Analysis says that necessarily every real number structure at $\sigma$ verifies a given sentence, or its negation, and there are none at any reachable object.

*General argument `arguments/analysis-vacuous-without-real-number-structures`. It requires that At no object reachable from the evaluation point is there a real number structure at any type. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: In each $M_m$ every type is finite at every object, so for each type the sentence that necessarily there is no real number structure at that type is true in it; and the model verifies every sentence true in all the $M_m$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: Each factor is a model in which every set of tuples is an actual extension at every world, being a full one-world model. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

Let $R$ be the entity that the condition gives for the type. At every world that counts for necessity its extension is a transitive, antisymmetric and total relation on the domain there, and the extension of any property there has a least element if it is not empty. This is what $\operatorname{WO}(R)$ says at that world, so $\Box\operatorname{WO}(R)$ is true at the evaluation object. Only one entity's extensions are inspected, and "every world that counts for necessity" is whatever $\Box$ means in the model: every arrow in an action model, almost every arrow where tables are compared by a filter. In a Boolean-valued model $\operatorname{WO}(R)$ has value one at every such world. In an ultraproduct the principle holds because it holds in each factor.

*General argument `arguments/modal-well-ordering-uniform-well-orders`. It requires that For each type there is an entity $R$ at the evaluation object whose extension, at every world that counts for necessity there, is a well-order of the domain of that type at the world: every nonempty extension that a property has there contains a least element. (In a Boolean-valued model, all this has value one.) If the model is an ultraproduct or is obtained by compactness, this is required of each factor. The usual case: a table is admitted that has at every arrow one well-order, chosen outside the model, of the domain at the arrow's target. The model need not be an action model. The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: In each factor, one well-order of the domain at each world. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite bounds by compactness and a shrink after infinity, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite retractions, a rectangular band, and an unbounded family, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/terminal-finite-limit.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
