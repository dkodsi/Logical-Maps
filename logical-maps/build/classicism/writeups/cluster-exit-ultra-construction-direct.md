# Arithmetic exits with and without real structures at the source [Cohen classes]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.

## Definition

The model is evaluated at its *main object*. Some of the arrows from this object to itself, the *moves*, carry a *priority* $i$, taken from an ordered set, and a *column* $n\in\mathbb N$. A composite has the priority and the column of the first of its moves that has least priority. An entity of relational type has a table, which assigns to each arrow from the main object to itself a set of tuples of entities, its extension there; the set at the identity is the actual extension, and above some bound the priority and column make no difference. Two tables count as the same when they agree at the arrows that are not moves and, for each priority separately, in almost all columns, in a sense of "almost all" given below. So a single move acts on tables but not on entities, and this is not literally an [[action-model|action model]].

An *exit* is an arrow from the main object into another model. Where there is one, an entity has beside its table a component there, which the moves do not change.

One new object is added in front of a countable model $K$. $K$ satisfies No Pure Contingency, has infinitely many individuals and propositions and no real number structure at any type, all necessarily, and denies the consistency of its own arithmetical theory. Relations at the new object are priority tables as for the single group exit, together with an entity of $K$, except that an entry gives each tuple a value in a Boolean algebra. The algebra is that of the forcing of [[cohen-classes-on-priority-profiles]], which partitions countably many labels into classes and adds a Cohen real for each class; each table depends on countably many labels. A tuple is in an extension when its value belongs to a fixed generic filter. The individuals are the natural numbers. Evaluation point: the new object.

*A member of the group Least priority wins, with exits to other models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Axiom of Infinity (type t), Axiom of Infinity (type e), Finite Weak Inextensibility. Fails Necessity of Arithmetic.

Enumerate the consequences at counting type $t$ of the selected recursive theory. Its standard example certifies consistency, but second incompleteness gives an exit denying that very sentence. The added stages have natural individuals and indicators of the priorities among the propositions. Moving omissions along the columns of a higher priority exclude infinite weakly inextensible extensions at the source.

*Write-up: [return-series-arithmetic](return-series-arithmetic.html). Address: `cluster-exit-ultra-construction-direct#arithmetic`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Holds Second-Order Analytic Necessitism, □Finite Weak Inextensibility, □Atomlessness, □Axiom of Infinity (type e).

A fresh Cohen class splits whatever is nonzero at a priority and escapes any proposed coding of all reals. Absence of real structures, the finite omission bound and individual infinity also hold throughout the chosen exit.

*Write-up: [return-series-arithmetic](return-series-arithmetic.html). Address: `cluster-exit-ultra-construction-direct#cohen-exit`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Holds □.3, Independence (signature Σ).

A non-top exit coordinate prevents a box on every outer shift. With both coordinates top, compare the first defective priority. Where both are non-top use .3 at the exit. Finite avoidance interprets the signature independently.

*Write-up: [return-series-arithmetic](return-series-arithmetic.html). Address: `cluster-exit-ultra-construction-direct#single-projection`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Fails B for pure sentences.

The consistency statement that $K$ denies, as a pure sentence about the numbers at type $t$, is true at the evaluation object, and at every level before $K$, where the numbers are standard. It is false at $K$, and necessarily so, because $K$ satisfies No Pure Contingency. So it is true but not necessarily possible.

*Address: `cluster-exit-ultra-construction-direct#a-consistency-statement-lost`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Second-Order Analytic Necessitism, Analytic Necessitism, Necessity of Second-Order Analysis.

All three principles hold, vacuously. An instance of Analytic Necessitism or of its second-order form at a type $\sigma$ has as antecedent that there could be a real number structure at $\sigma$, which is false at the evaluation point. Each disjunct of an instance of the Necessity of Second-Order Analysis says that necessarily every real number structure at $\sigma$ verifies a given sentence, or its negation, and there are none at any reachable object.

*General argument `arguments/analysis-vacuous-without-real-number-structures`. It requires that At no object reachable from the evaluation point is there a real number structure at any type. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: The model $K$ has no real number structure at any type, necessarily, by the choice of $K$. At the other objects the write-up shows that there is none either: the Cohen reals of infinitely many classes cannot be told apart by a table that depends on countably many labels. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, Arithmetic exits with and without real structures at the source, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/cluster-exit-ultra.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
