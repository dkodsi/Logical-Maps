# Independent diagonal tails on trees of clusters [homogeneous Cantor tree]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **□Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Rigid Rigidity.** Necessarily, being rigid is a rigid property of relations, including propositions.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.

## Definition

The objects are the points of the *clusters* placed at the nodes of an infinite tree. Every cluster is a copy of Cantor space, and every node has $\kappa$ children. The model is evaluated at the all-zero point of the root's cluster.

Here $\kappa$ is infinite and at least the number of constants of Σ. There is exactly one arrow from each point of a cluster to each point of the same cluster and of each cluster below it. There is one individual.

A relational entity at an object has an extension at each point of its own cluster and of the clusters below it. It does not depend on which point of the cluster the object is, and transport is restriction to the smaller subtree. Two conditions are imposed. Within each cluster, the set of points at which a given tuple belongs to the extension is clopen. And there are numbers $b(u)$, one for each node $u$, such that the entity is unchanged when points of the cluster at $u$ are moved by any permutation that keeps the first $b(u)$ digits of every point and changes finitely many of the later digits by a rule which is the same whatever those first digits are ([[external-support]]). The numbers for different nodes are chosen independently.

The constants of Σ are relational and [[gluing|glued]]: each description that is to be possible has a child of the root to itself, with the part of the tree below it, and on that part the constants act as a chosen witness.

*A member of the group Infinite trees of Cantor clusters, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Vicinity, □Intensional Choice, □Rigid Rigidity.

The current cluster is a vicinity. Compactness gives a finite clopen choice partition in each cluster. Only finitely many ancestral partitions and their chosen objects constrain the support at any node. Rigid profiles are the direct images of supported extensions, so surjective restriction lifts every rigid profile and makes the rigidity predicate rigid throughout.

*Write-up: [independent-diagonal-witness-root](independent-diagonal-witness-root.html). Address: `independent-diagonal-witness-root-construction-homogeneous#cluster-laws`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Logical Necessity.

All cones are isomorphic and each pure sentence has a constant value on each cluster by density. A true universal sentence therefore holds everywhere. Each false one has a counterexample at the designated constants on its own child cone.

*Write-up: [independent-diagonal-witness-root](independent-diagonal-witness-root.html). Address: `independent-diagonal-witness-root-construction-homogeneous#homogeneous-cones`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Atomlessness, □Atoms are self-atoms, □Atoms are strong atoms, □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

An atom of a relational type at a reachable object would give, by existential projection, an atom of type $t$ there (as in the argument no-actuality-no-self-atoms), which the condition excludes; so no reachable object has an atom of any relational type, nor a self-atom, since a self-atom is an atom where it is instantiated. All four bridge principles therefore hold vacuously at every type and every reachable object, and Self-Atomicity (type t) fails at the evaluation point.

*General argument `arguments/no-atoms-no-self-atoms`. It requires that At every object reachable from the evaluation point, no proposition in the domain is an atom. Here: A proposition true at a point of some cluster is true throughout a clopen neighbourhood of it there. Restricting it to a smaller clopen set in that cluster, and making it false elsewhere, gives a stronger proposition that is not $\bot$; it is admitted, with a larger number $b(u)$ at that node. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also gives □Atomlessness, which the condition states: a reachable object with no atom of type $t$ satisfies Atomlessness. The bridge verdicts and the failure of Self-Atomicity are now also consequences of □Atomlessness by recorded results.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The proposition true, in every cluster that is a Cantor space, at the points whose first digit is 0, and at no single-point cluster. From any arrow one can go on to such a cluster below, and there to points of both kinds. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Transversal.

Apply the diagonal tail argument at type $t$. Beyond the support of a proposed selector flip a bit of $w$ to obtain $v$. The selected representative of evaluation at $v$ is fixed by uniqueness under the joint stabilizer of $w,v$ in that support group. Conjugating one such permutation by a deeper flip fixing the representative fixes $w$ and the representative but moves $v$, contrary to separation by the traces.

*Write-up: [supported-diagonal-tail-permutations](supported-diagonal-tail-permutations.html). General argument `arguments/transversal-diagonal-tails`. It requires that At the evaluation point let the finite binary prefix permutations act on the domains at $t,tt,(tt)t$. For each $n$ let $K_n$ apply the same finite prefix permutation of the tail after every prefix of length $n$. Each object at the last two types is fixed by some $K_n$. Propositions have equivariant traces in Cantor space separating its points. For some $w$ in that space, permutations fixing $w$ preserve the truth of $Y(p)$ and $\Phi(Y)$ on translating both arguments. For every single bit flip $g$, the propositions whose traces contain $g(w)$ form the current extension of an admitted property. Here: At the root use its single-coordinate action on the whole supported domains. The traces include all clopens and the shifted evaluation tables extend by empty rows at proper descendants. By GPT-6 Astra (OpenAI), prompted by Cian Dorr, checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Stated the argument for equivariant traces, allowing additional coordinates and larger domains.


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Independent diagonal tails on trees of clusters, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/independent-diagonal-witness-root.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
