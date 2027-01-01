# Witness trees with involutions

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

The objects are the vertices of a finite perfect binary tree. An arrow from a vertex to a descendant, or to itself, is a pair of that descendant and an element of the group of order two; composition adds the group elements. So each vertex has a loop that is its own inverse, and two arrows to each descendant. There is one individual, and every intension of relational type is admitted, so this is a [[full-action-models|full action model]], evaluated at the root.

Any finite list of instances of Witnessed Possibility holds in a tall enough tree under a suitable interpretation of Σ, copying the witnesses onto disjoint subtrees. The model is a Henkin ultraproduct of these trees, as the list and the height grow. Like any ultraproduct of action models, it is an action model.

*A member of the group Finite witness trees, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Finitude, □BF, Witnessed Possibility. Fails McKinsey, Truths are ND-necessary.

Repeat a finite pattern of pure sentences at two heights. Disjoint subtrees realize the demanded witnesses while the additional arrows test the limits of lifting them.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `involutions-throughout-binary-trees#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: With $n=5$: a leaf has two arrows out of it, so four propositions, while a vertex above the leaves has at least six arrows out of it, so at least 64. This is one sentence, true in every factor. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: Every factor has one individual at every vertex, so the ultraproduct has too. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: Every factor has one individual at every vertex, so the ultraproduct has too. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Three variants of witnessing in trees, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/involutions-throughout-binary-trees.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
