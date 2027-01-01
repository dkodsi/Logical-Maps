# Binary trees with identifications below the leaves [natural numbers]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□Self-Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **¬ Atoms are strong atoms (type t).** Every atom is a strong atom.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.

## Definition

Start with finite perfect binary trees. A vertex has one arrow to each of its descendants, itself included. Below each leaf add two objects of its own, $Y$ and $Z$, with one arrow from the leaf to $Y$ and two parallel arrows from $Y$ to $Z$. Any vertex above has a single arrow to $Z$ through that leaf, since the two arrows from $Y$ agree after the arrow from the leaf. The individuals at every object are the natural numbers. The arrows from a vertex to its two children are the two projections of a bijection of the natural numbers with their pairs, and the arrows below the leaves are identity maps.

Every intension is admitted at every object, so each tree is a [[full-action-models|full action model]], evaluated at its root. Any finite list of instances of Witnessed Possibility holds in a tall enough tree under a suitable interpretation of Σ, copying the witnesses onto disjoint subtrees. The model is a Henkin ultraproduct of these trees, as the list and the height grow. Like any ultraproduct of action models, it is an action model.

*A member of the group Finite witness trees, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Vanishing Actuality, □Grz, Witnessed Possibility. Fails Possibly Witnessed Possibility.

A last occurrence gives Grz and an identity singleton gives Vanishing Actuality. Copy current witnesses onto disjoint branches. A terminal identification hides a possible witness, using a relational name for parallel exits and an individual name for the single exit.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `folded-parallel-terminal-trees-construction-naturals#leaf-tests`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Atoms are self-atoms. Fails Atoms are strong atoms (type t).

Witnesses can be installed on disjoint subtrees. The two terminal arrows are indistinguishable from above, so possible witnesses can be hidden. A singleton at the common composite acquires two occurrences under transport.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `folded-parallel-terminal-trees-construction-naturals#folded`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Axiom of Infinity (type e).

The two projections let individual names realize all branch assignments simultaneously. All individual domains are infinite.

*Write-up: [witnesses-on-independent-branches](witnesses-on-independent-branches.html). Address: `folded-parallel-terminal-trees-construction-naturals#naturals`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Atomicity, □Self-Atomicity, □Rigid Power, □Tame Rigidity, □Boolean Completeness, Modal Well-Ordering, □Well-Ordering, □Intensional Choice, Arithmetic Necessitism, Necessity of Arithmetic, Necessity of Second-Order Analysis. Fails Possible Infinity (type t), Potential Infinity (type t), Self-atoms are atoms (type t).

Each tree is a full action model, in which every intension is admitted, and what holds in all of them at a closed instance holds in the ultraproduct. In a full model any set of entities has a least upper bound, given by the union of the intensions, and Rigid Power and Tame Rigidity hold because the disjunction of the haecceities of any set of tuples is admitted ([[full-rigid-comprehension]]). A choice, or a well-ordering, may be put at each arrow separately, since every intension is admitted. The arrows form a partial order and no arrow but an identity fixes another when followed after it, so the singleton of a tuple at an arrow is a self-atom ([[full-self-atomicity-trivial-stabilisers]]). There are natural numbers at every object and every set of tuples is an extension, so arithmetic and second-order analysis are standard throughout ([[necessity-of-arithmetic-extensionally-full]], [[second-order-analysis-extensionally-full]]). On the other side, finitely many arrows lead out of each object of a tree, so there are finitely many propositions at every object, with a bound for the whole tree, and just two at the objects $Z$; so neither the necessity nor the truth of Potential Infinity (type $t$) holds in any tree, nor is it possible that there be infinitely many propositions. The proposition true at the arrows to two different objects $Z$ is a self-atom, since at each it is carried to the proposition true at the identity, but it is not an atom.

*Address: `folded-parallel-terminal-trees-construction-naturals#full-factors`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: The model is an ultraproduct of full action models. For $M_v$ take, at every object, the ultrapower of the universe: every set of tuples in it is an actual extension, and the group is trivial. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Three variants of witnessing in trees, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Sharp signature boundary of the Barcan argument, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/folded-parallel-terminal-trees.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
