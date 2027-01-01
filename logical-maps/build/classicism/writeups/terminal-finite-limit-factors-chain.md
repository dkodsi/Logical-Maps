# Unbounded finite individual domains by compactness [two-point chain]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Rigid Rigidity.** Necessarily, being rigid is a rigid property of relations, including propositions.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Self-Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.

## Definition

For each positive integer $m$ let $M_m$ be the model with exactly $m$ individuals described below. The factors are these models; in the version `free`, where $M_m$ depends also on a finite set of sentences, there is one for each $m$ and each such set. $U$ is an ultrafilter that contains, for each index, the set of the indices with at least as large an $m$ (and, in the version `free`, at least as large a set of sentences). Regard each factor as a many-sorted first-order structure, with sorts for the arrows and for each type, composition, transport, application, the logical constants, the constants of Σ, and a predicate on the sort of $t$ for truth at the evaluation point. By Łoś's theorem a first-order sentence holds in the ultraproduct of the factors over $U$ iff it holds in $U$-many factors. The conditions on a model of C (closure under each fixed term among them) and the truth of each fixed sentence of the object language are such sentences, one at a time, so the ultraproduct is a Henkin model of C, and a sentence of the object language is true in it iff it is true in $U$-many factors (see the write-ups). It is not full: its domains consist of the internal entities, hyperfinite where the factors are finite. The model is the ultraproduct $M$ of the factors over $U$ itself, its evaluation point being the class of the factors' evaluation points.

The interpretation of Σ is that of the factors.

So every sentence true in all the factors from some index on is true in the model; these include every instance of the Infinity Schema at $e$. Nothing else about the ultraproduct is used, and any Henkin model of these sentences, obtained by compactness, would do as well.

$M_m$ is the full action model on two objects $a<b$ with one arrow from $a$ to $b$. The same $m$ individuals are at both objects and the arrow fixes them; a relational entity at $a$ consists of an extension at $a$ and an extension at $b$, each arbitrary. Evaluation point: $a$.

*A member of the group Ultraproducts and hyperfinite models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Finitude, Infinity Schema (type e). Fails Infinity Schema (type t), B for pure sentences.

Each factor satisfies Finitude. There are four propositions at the source but two at its successor. This separates the pure theories and supplies a fixed finite upper bound at $t$.

*Write-up: [finite-actions-with-retractions](finite-actions-with-retractions.html). Address: `terminal-finite-limit-factors-chain#chain`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Vanishing Actuality, □Grz, □McKinsey, □.3, □BF, □Rigid Rigidity, Modal Well-Ordering, □Intensional Choice, □Self-Atomicity.

Each verdict holds in every factor $M_m$ (for $m\ge2$ where it matters), at the same instance, and so in the model obtained by compactness. The two objects are in a chain, so .3, Grz and McKinsey hold at both. Extensions at $a$ and at $b$ are chosen independently, so transport is onto, the proposition true at $a$ only is admitted and is lost for good at $b$, a well-ordering or a choice may be made at each object, and any relation that is not $\bot$ is entailed by one true of a single tuple at a single object. Such a relation is a self-atom: it is again true of one tuple, at the identity only, where it is true of something. As the model is full, the rigid relations are those whose extension at $b$ is the image of that at $a$ ([[full-rigid-comprehension]]). The property of being rigid has as its extension at $b$ the image of its extension at $a$, since every relation at $b$ is the image of a rigid one at $a$; so it is rigid.

*Address: `terminal-finite-limit-factors-chain#full-chain`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: In each model $M_m$ actual extensions are arbitrary and independent of the others, so the proposition true at the identity alone is admitted, and no arrow but an identity has a left inverse: one object of $M_m$ precedes the other, or the arrows form a free monoid. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Second-Order Analytic Necessitism, Analytic Necessitism, Necessity of Second-Order Analysis.

All three principles hold, vacuously. An instance of Analytic Necessitism or of its second-order form at a type $\sigma$ has as antecedent that there could be a real number structure at $\sigma$, which is false at the evaluation point. Each disjunct of an instance of the Necessity of Second-Order Analysis says that necessarily every real number structure at $\sigma$ verifies a given sentence, or its negation, and there are none at any reachable object.

*General argument `arguments/analysis-vacuous-without-real-number-structures`. It requires that At no object reachable from the evaluation point is there a real number structure at any type. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: In each $M_m$ every type is finite at every object, so for each type the sentence that necessarily there is no real number structure at that type is true in it; and the model verifies every sentence true in all the $M_m$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite bounds by compactness and a shrink after infinity, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite retractions, a rectangular band, and an unbounded family, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/terminal-finite-limit.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
