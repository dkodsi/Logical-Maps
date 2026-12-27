# Unbounded finite individual domains by compactness [free action]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Strong Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **□BF (relational types).** Necessarily, BF holds at every relational type.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

For each positive integer $m$ let $M_m$ be the model with exactly $m$ individuals described below. The factors are these models; in the version `free`, where $M_m$ depends also on a finite set of sentences, there is one for each $m$ and each such set. $U$ is an ultrafilter that contains, for each index, the set of the indices with at least as large an $m$ (and, in the version `free`, at least as large a set of sentences). Regard each factor as a many-sorted first-order structure, with sorts for the arrows and for each type, composition, transport, application, the logical constants, the constants of Σ, and a predicate on the sort of $t$ for truth at the evaluation point. By Łoś's theorem a first-order sentence holds in the ultraproduct of the factors over $U$ iff it holds in $U$-many factors. The conditions on a model of C (closure under each fixed term among them) and the truth of each fixed sentence of the object language are such sentences, one at a time, so the ultraproduct is a Henkin model of C, and a sentence of the object language is true in it iff it is true in $U$-many factors (see the write-ups). It is not full: its domains consist of the internal entities, hyperfinite where the factors are finite. The model is the ultraproduct $M$ of the factors over $U$ itself, its evaluation point being the class of the factors' evaluation points.

The interpretation of Σ is that of the factors.

So every sentence true in all the factors from some index on is true in the model; these include every instance of the Infinity Schema at $e$. Nothing else about the ultraproduct is used, and any Henkin model of these sentences, obtained by compactness, would do as well.

$M_m$ has one object, whose arrows are the finite words on an infinite set of letters, composed by concatenation. Each letter carries a transformation of the $m$ individuals, every transformation being carried by infinitely many letters. A relational entity is an arbitrary assignment of an extension to each word. The names are chosen, for a given finite set of sentences, so that a different letter witnesses each instance of Logical Necessity required.

*A member of the group Ultraproducts and hyperfinite models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Infinity Schema (type e). Fails Potential Infinity (type e).

In each factor the numeral one greater than the bound counts no possible extension of individuals. Thus the same denial of Potential Infinity persists while each standard finite lower bound can be imposed at the source.

*Write-up: [finite-and-shrinking-limits](finite-and-shrinking-limits.html). Address: `terminal-finite-limit-factors-free#finite-bound`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Logical Necessity.

Distinct first letters install the finitely many counterassignments needed for Logical Necessity.

*Write-up: [finite-and-shrinking-limits](finite-and-shrinking-limits.html). Address: `terminal-finite-limit-factors-free#free`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Strong Atomicity, □Vanishing Actuality, □Rigid Comprehension, □BF (relational types), Modal Well-Ordering, □Intensional Choice, Mathematical Possibilism, Second-Order Analytic Necessitism, Analytic Necessitism, Arithmetic Necessitism. Fails BF, Grz, McKinsey.

Each verdict holds in every factor $M_m$ (for $m\ge2$ where it matters), at the same instance, and so in the model obtained by compactness. Every intension is admitted, with one object, whose arrows are free words. So the relation true of one tuple at one word is admitted; after a letter it is again such a relation or is $\bot$, so it is a strong atom, and the proposition true at the empty word alone is lost for good at every other. Rigid Comprehension and the forms of choice hold as in every full model ([[full-rigid-comprehension]]). Different words after a given word are different words, so transport is onto at relational types, which gives BF there; at type $e$ it fails, since some letter carries a transformation that is not onto, and a property may hold of its values and of nothing else at that letter, and of everything at the other words. The proposition true at the words of even length is lost and regained without end, against Grz and McKinsey. There are $m$ individuals at every arrow and infinitely many propositions, so Mathematical Possibilism holds by [[forcing-possibilism-full-bounded-individuals]]. Colour a word by its last letter, the letters being numbered so that every colour can come next; no real number structure has type $e$, where there are finitely many entities. So both forms of Analytic Necessitism hold by [[analytic-necessitism-recurrent-colouring]]. And as every set of tuples is an extension at every arrow, the numbers are standard, and arithmetic is necessary by [[arithmetic-necessitism-extensionally-full]].

*Address: `terminal-finite-limit-factors-free#free-words`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: In each model $M_m$ actual extensions are arbitrary and independent of the others, so the proposition true at the identity alone is admitted, and no arrow but an identity has a left inverse: one object of $M_m$ precedes the other, or the arrows form a free monoid. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite bounds by compactness and a shrink after infinity, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite retractions, a rectangular band, and an unbounded family, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/terminal-finite-limit.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
