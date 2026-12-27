# Small complete algebras with exits [several]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ □Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ □Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

The source is that of [[shifted-pair-stack]] at the lower point, with one individual: a relational entity is a class of tables giving an extension after each finite sequence of moves, two tables being identified when they agree on a broad tree of such sequences, and every set of tuples is an actual extension. As no single move need act on the classes, this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]].

Let $K$ be the version of [[cofinite-priority-growth]] in which a free ultrafilter replaces the cofinite filter in comparing the stages reached. It starts with one individual and can reach any larger finite number. Let $L$ be the product of the complete Boolean algebras, one from each isomorphism class, of cardinality less than a strong limit $\mu$. As in [[universal-boolean-retraction]], $L$ is the quotient of the power set of a set $I$ by an ideal $J$. A relational entity of the source has, beside its table, a function from $I$ to the entities of $K$, two functions being identified when they differ on a set in $J$. A proposition is necessary when its table is true on a broad tree and its value in $K$ is necessary outside a set in $J$. The propositions whose table is false and whose function takes values below a fixed atom of $K$ form a copy of $L$. Moves of the source leave the function alone. There are three further independent exits, with one unrestricted entity of each in every relational entity of the source: the root of Growing returns with a nested retraction; the root of a model whose returning worlds admit only relations with finite support under permutations of pairs of symbols, where choice fails; and a priority model with infinitely many individuals. Evaluation point: the source. $\Sigma$ is interpreted by the individual and by relations true of everything.

*A member of the group Moves that a matching return undoes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails .2.

Divide $I$ into two sets neither of which is in $J$. Let $p$ be the proposition that is false in the table and has the value $\top$ over the first set and $\bot$ over the second. After an exit over the first set $p$ is necessary, and after one over the second it is impossible, since nothing returns from an exit. So $\Diamond\Box p$ and $\Diamond\Box\neg p$ are both true, and .2 fails.

*Address: `small-algebra-growth-targets-several#two-families-of-exits`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

There is just one individual at the source. After an exit to $K$ and a move there to a larger stage there are more, and at every later stage there are at least as many. So the sentence that there is just one individual is true but not necessarily possible.

*Address: `small-algebra-growth-targets-several#one-individual-at-first`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Analytic Necessitism.

At the source there are at least as many propositions as sets of natural numbers, and every set of tuples is an extension, so there is a real number structure of type $t$. If Analytic Necessitism held there would be one given by rigid relations, whose numbers would be infinitely many. But at the source every weakly inextensible relation is finite, and rigid relations are weakly inextensible.

*Address: `small-algebra-growth-targets-several#no-infinite-rigid-relation`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Mathematical Possibilism, □Potential Infinity (type e). Fails Infinity Schema (type e), Truths are 5-necessary, 5-necessities are two-hat necessary, Two-hat necessities are ND-necessary.

The growing targets supply all finite sizes. The small complete algebras and the specified return maps control the available witnesses.

*Write-up: [small-algebras-with-growing-targets](small-algebras-with-growing-targets.html). Address: `small-algebra-growth-targets-several#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Finite Weak Inextensibility. Fails □Tame Rigidity, □Relational Choice, □Transversal, Intensional Choice.

At the source weakly inextensible relations are finite, by the argument of the first setting, since a relation may have any value at each exit. The root of Growing returns with a nested retraction leads to a world where Tame Rigidity fails. The second further exit leads to a world where relations have finite support under permutations that exchange the members of pairs of symbols, and there neither a transversal nor a choice function can be had for the pairs, against Transversal and Relational Choice. The third is a priority model in which some property of propositions is necessarily instantiated, though no property that entails it is necessarily instantiated just once. The property that has this one as its value at that exit, and holds of everything elsewhere, is a counterexample to Intensional Choice at the source.

*Write-up: [small-algebras-with-growing-targets](small-algebras-with-growing-targets.html). Address: `small-algebra-growth-targets-several#case-several`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Analytic Necessitism.

Let $\sigma$ be the type at which a real number structure is possible. The antecedent of Analytic Necessitism at $\sigma$ is true. Its consequent would give a real number structure whose property $N$ of being a number is rigid. By Finite Rigidity $N$ would be finite. But its successor relation is a bijection between $N$ and the property of being a number other than zero, and no finite property is in bijection with a subproperty that omits one of its instances ([[finite-subrelations-and-minimal-instances]], part 2). So the instance at $\sigma$ fails. This is the reasoning of [[finite-rigidity-excludes-a-necessary-real-structure]], used here in a model where a real number structure is known to be possible.

*General argument `arguments/analytic-necessitism-finite-rigidity`. It requires that Finite Rigidity holds in the model, and at some object reachable from the evaluation point there is a real number structure at some type: as when, at that object, there are a countably infinite set $A$ of entities of one type $\tau$ and, for each subset of $A$, an entity of type $\tau t$ with that subset as its actual extension, such that every set of tuples of these entities is an actual extension. For then the $\{a\}$ for $a\in A$ serve as numbers, in the order of some enumeration, and all the subsets as reals. What is true at that object is possible at the evaluation point. Here: The type is $t$. The propositions whose table is false, and whose value in $K$ is everywhere $\top$ or $\bot$, form the algebra $L$, a product of algebras one of which is that of all sets of natural numbers. Every set of tuples is an actual extension at the source. Finite Rigidity follows from [[finite-weak-inextensibility-r]], which is proved separately for this model. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds McKinsey.

Suppose $\Box\Diamond p$. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$.

*General argument `arguments/propositions-settle-mckinsey`. It requires that For each proposition of the evaluation object, some world seen from the evaluation point is one at which it is necessary or impossible. This is so if some world sees only itself. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Take an exit to $K$ and then a move to a later stage. The size of that stage lies in every set of the ultrafilter, so from then on a proposition has the truth value given by its germ, whatever arrows follow. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the root of the exit with moving terminal symbols, the proposition false at the root and true at the sites. From the root one goes to a site, where it is true, and from every site one returns to the root, where it is false. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Mathematical Possibilism with growing finite domains, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/small-algebra-growth.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
