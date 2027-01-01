# Unbounded finite individual domains by compactness [cofinite priorities]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.

## Definition

For each positive integer $m$ let $M_m$ be the model with exactly $m$ individuals described below. The factors are these models; in the version `free`, where $M_m$ depends also on a finite set of sentences, there is one for each $m$ and each such set. $U$ is an ultrafilter that contains, for each index, the set of the indices with at least as large an $m$ (and, in the version `free`, at least as large a set of sentences). Regard each factor as a many-sorted first-order structure, with sorts for the arrows and for each type, composition, transport, application, the logical constants, the constants of Σ, and a predicate on the sort of $t$ for truth at the evaluation point. By Łoś's theorem a first-order sentence holds in the ultraproduct of the factors over $U$ iff it holds in $U$-many factors. The conditions on a model of C (closure under each fixed term among them) and the truth of each fixed sentence of the object language are such sentences, one at a time, so the ultraproduct is a Henkin model of C, and a sentence of the object language is true in it iff it is true in $U$-many factors (see the write-ups). It is not full: its domains consist of the internal entities, hyperfinite where the factors are finite. The model is the ultraproduct $M$ of the factors over $U$ itself, its evaluation point being the class of the factors' evaluation points.

The interpretation of Σ is that of the factors.

So every sentence true in all the factors from some index on is true in the model; these include every instance of the Infinity Schema at $e$. Nothing else about the ultraproduct is used, and any Henkin model of these sentences, obtained by compactness, would do as well.

$M_m$ is the priority model with full extensions of [[ordinal-priority-cofinite-full]], with $m$ individuals, all fixed. A relational entity is a table with an actual extension and an entry at each letter $(a,n)$, where $a$ is a countable ordinal and $n$ a natural number, repeating the actual extension at all sufficiently large $a$; tables agreeing in all but finitely many columns $n$ at each $a$ are identified.

*A member of the group Ultraproducts and hyperfinite models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Infinity Schema (type e). Fails Potential Infinity (type e).

In each factor the numeral one greater than the bound counts no possible extension of individuals. Thus the same denial of Potential Infinity persists while each standard finite lower bound can be imposed at the source.

*Write-up: [finite-and-shrinking-limits](finite-and-shrinking-limits.html). Address: `terminal-finite-limit-factors-priorities#finite-bound`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Atomlessness.

Splitting the entries of a table at one priority, compared up to finitely many columns, needs no increase in the number of individuals and gives necessary Atomlessness.

*Write-up: [finite-and-shrinking-limits](finite-and-shrinking-limits.html). Address: `terminal-finite-limit-factors-priorities#priorities`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Grz, □Finite Weak Inextensibility, No Pure Contingency, Necessity of Second-Order Analysis, □Transversal, □Intensional Choice, Modal Well-Ordering. Fails .2, Countable Boolean Completeness (type t), Analytic Necessitism, Arithmetic Necessitism.

Each verdict holds in every factor $M_m$ (for $m\ge2$ where it matters), at the same instance, and so in the model obtained by compactness. The arguments given for [[ordinal-priority-cofinite-full]] do not depend on the number of individuals, provided the letters leave them alone. The least priority at which a proposition is true at infinitely many columns gives Grz. Given infinitely many tuples with a relation, a second relation that omits a different one of them at each column of a high priority holds necessarily of each, and is not entailed by the first; so weakly inextensible relations are finite. The domains are the same after every letter, so a pure sentence that is true is necessary, and with it any second-order analytical sentence true of the real number structures here. Every set of tuples is an extension, and one may repeat a well-ordering or a transversal at every letter, and choose separately at each. A proposition true at an infinite set of columns of the least priority whose complement is infinite, and false at the others, is settled one way or the other by a letter of that priority, against .2. The propositions true at just one of infinitely many disjoint infinite sets of these columns have no least upper bound. And there are real number structures and infinitely many numbers at type $t$, while every rigid relation is finite, so neither Analytic Necessitism nor Arithmetic Necessitism holds.

*Address: `terminal-finite-limit-factors-priorities#priority-tables`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite bounds by compactness and a shrink after infinity, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite retractions, a rectangular band, and an unbounded family, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/terminal-finite-limit.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
