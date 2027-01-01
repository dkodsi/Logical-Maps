# Binary trees with identifications below the leaves [one last arrow, merging individuals]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **□Strong Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation.
- **□BF (relational types).** Necessarily, BF holds at every relational type.
- **¬ Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.

## Definition

Start with finite perfect binary trees. A vertex has one arrow to each of its descendants, itself included. Below each leaf add two objects of its own, $Y$ and $Z$, with one arrow from the leaf to $Y$ and one from $Y$ to $Z$. Any vertex above has a single arrow to $Z$ through that leaf. At the vertices of the tree the only individual is $a$. At $Y$ there are two more, $b$ and $c$, which the arrow to $Z$ sends to a single new individual, and $a$ is fixed by every arrow. Every individual constant denotes $a$.

Every intension is admitted at every object, so each tree is a [[full-action-models|full action model]], evaluated at its root. Any finite list of instances of Witnessed Possibility holds in a tall enough tree under a suitable interpretation of Σ, copying the witnesses onto disjoint subtrees. The model is a Henkin ultraproduct of these trees, as the list and the height grow. Like any ultraproduct of action models, it is an action model.

*A member of the group Finite witness trees, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Vanishing Actuality, □Grz, Witnessed Possibility. Fails Possibly Witnessed Possibility.

A last occurrence gives Grz and an identity singleton gives Vanishing Actuality. Copy current witnesses onto disjoint branches. A terminal identification hides a possible witness, using a relational name for parallel exits and an individual name for the single exit.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `folded-parallel-terminal-trees-construction-collision#leaf-tests`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Finitude.

With finite individual domains all types are finite in each factor. The finiteness sentences pass to the limit.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `folded-parallel-terminal-trees-construction-collision#singleton`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Strong Atomicity, □BF (relational types).

Restriction to a descendant can be reversed by filling unused rows. No two descendant rows are identified with one another, even though the individual map merges two values.

*Write-up: [finite-branch-individual-collision](finite-branch-individual-collision.html). Address: `folded-parallel-terminal-trees-construction-collision#collision`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Infinity Schema (type e).

At the root of every tree the only individual is $a$, so the sentence that there are at least two individuals is false there, and so in the ultraproduct.

*Address: `folded-parallel-terminal-trees-construction-collision#one-individual-above-the-leaves`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: At the vertices of the tree, and so at the root, the only individual is $a$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Three variants of witnessing in trees, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Sharp signature boundary of the Barcan argument, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/folded-parallel-terminal-trees.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
