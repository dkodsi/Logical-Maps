# Ultraproduct of finite trees of split maps

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.

## Definition

Take a finite tree in which every vertex above the leaves has four children. At each vertex put two objects, the sets $2=\{0,1\}$ and $3=\{0,1,2\}$, with all functions between and within them as arrows. At a vertex above the leaves add four further arrows out of its $2$, one to each child, two of them ending at the child's $2$ and two at its $3$. The arrows are the paths these generate, subject to no equation but composition of functions within a vertex. The exchange of $1$ and $2$ is the *symmetry* of each object $3$.

A proposition at an object is a set of arrows out of it which, with an arrow ending at a $3$, contains its composite with the symmetry there; the individuals are a second copy of the propositions. At other relational types the [[symmetry-constraint|same invariance]] is the only restriction. This is a finite [[action-model|action model]], evaluated at the $2$ of the root.

Any finite list of instances of Possibly Witnessed Possibility holds in a tall enough tree under a suitable interpretation of Σ, since the witnesses can be copied onto disjoint subtrees. The model is a Henkin ultraproduct of these trees, as the list and the height grow. Like any ultraproduct of action models, it is an action model.

*A member of the group Finite witness trees, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Finitude, Infinity Schema (type e), Possibly Witnessed Possibility. Fails Intensional Choice, Strong Actuality, Truths are 5-necessary, McKinsey, Irrecoverability.

Each finite factor counts every current field. Free edges allow disjoint placements of finitely many witness requirements. Increasing heights give both Infinity schemes. Constant maps, retractions and a fixed tag with swapped arguments give the uniform modal, rigidity and selection failures.

*Write-up: [return-series-trees](return-series-trees.html). Address: `split-map-trees#construction`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: Take a factor of height at least one, and $n=2^{22}+1$. At a leaf the arrows out of the $2$ fall into 9 classes under the symmetry at their targets (4 to the $2$, 5 to the $3$) and those out of the $3$ into 22 (8 and 14), so there are at most $2^{22}$ propositions there, and an arrow out of a leaf ends at the same leaf. The arrows out of the $2$ of the root that pass through one of the four further arrows already fall into more than 22 classes. As this is one sentence about a fixed $n$, true in every such factor, it holds in the ultraproduct. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, Finite trees of split maps, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/split-map-trees.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
