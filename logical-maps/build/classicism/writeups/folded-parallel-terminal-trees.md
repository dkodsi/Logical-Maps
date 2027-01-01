# Binary trees with identifications below the leaves

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **¬ Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **¬ Atoms are strong atoms (type t).** Every atom is a strong atom.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

Start with finite perfect binary trees. A vertex has one arrow to each of its descendants, itself included. Below each leaf add two objects of its own, $Y$ and $Z$, with one arrow from the leaf to $Y$ and two parallel arrows from $Y$ to $Z$. Any vertex above has a single arrow to $Z$ through that leaf, since the two arrows from $Y$ agree after the arrow from the leaf. There is one individual throughout.

Every intension is admitted at every object, so each tree is a [[full-action-models|full action model]], evaluated at its root. Any finite list of instances of Witnessed Possibility holds in a tall enough tree under a suitable interpretation of Σ, copying the witnesses onto disjoint subtrees. The model is a Henkin ultraproduct of these trees, as the list and the height grow. Like any ultraproduct of action models, it is an action model.

*A member of the group Finite witness trees, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Vanishing Actuality, □Grz, Witnessed Possibility. Fails Possibly Witnessed Possibility.

A last occurrence gives Grz and an identity singleton gives Vanishing Actuality. Copy current witnesses onto disjoint branches. A terminal identification hides a possible witness, using a relational name for parallel exits and an individual name for the single exit.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `folded-parallel-terminal-trees#leaf-tests`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Atoms are self-atoms. Fails Atoms are strong atoms (type t).

Witnesses can be installed on disjoint subtrees. The two terminal arrows are indistinguishable from above, so possible witnesses can be hidden. A singleton at the common composite acquires two occurrences under transport.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `folded-parallel-terminal-trees#folded`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Finitude.

With finite individual domains all types are finite in each factor. The finiteness sentences pass to the limit.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `folded-parallel-terminal-trees#singleton`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: Every factor has one individual at every object, so the ultraproduct has too. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: Every factor has one individual at every object, so the ultraproduct has too. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Three variants of witnessing in trees, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Sharp signature boundary of the Barcan argument, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/folded-parallel-terminal-trees.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
