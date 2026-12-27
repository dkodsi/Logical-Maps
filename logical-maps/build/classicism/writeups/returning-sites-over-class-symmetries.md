# Entrances and returns over the maps of a divided set

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; description and conditions by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr; checked by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 27 December 2026: Boolean Completeness, Finite Inextensibility and the failure of Transversal, at the root, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, an independent second reading of all the verdicts, 27 December 2026.</p>

## Package

- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.

## Definition

There are a [[roots-and-entrances|root]] $R$ and *sites* at levels $0,1,2,\ldots$. The arrows from $R$ to itself act on a countable set of points divided into infinitely many infinite classes; they are all the surjections of this set onto itself. For each finite word $w$ of positive integers there is an entrance $h_w$ from $R$ to the site at level $|w|$. A relational entity at $R$ has an extension at each surjection and an extension at each entrance after each surjection. The whole must be [[pinning|pinned down]] by finitely many points of the root. The extensions at the surjections, but not those at the entrances, must also be [[symmetry-constraint|symmetric]] under the permutations that carry classes to classes. At the sites one can *rise*, extending the word by further letters. A relational entity at a site consists of a tree, which gives an extension after each further rise, and of what it becomes on going back one level. Two trees are identified if they agree at the start and, from each word at which they still agree, at almost all the next letters, in the sense of a fixed nonprincipal ultrafilter. From a site of level $l+1$ one goes back to level $l$, where the entity is just what it was before the rise. From level $0$ one goes back to the [[reduced-returns|ultrapower]] of $R$ by the same ultrafilter. Since trees are compared only at almost all letters, a single rise is not an operation on the entities of a site, and this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]. An ordinary entrance remembers the entire root entity in the return coordinate, by a constant [[reduced-returns|germ]] or a constant value. There is one individual at every stage. Individual constants denote it, and relational constants the top element of their type. Evaluate at $R$.

*A member of the group Principal entrances with reduced returns, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Boolean Completeness, □Finite Inextensibility.

*Boolean Completeness.* Let $F$ be a property with a finite pin $N$. The least upper bound of its instances has at each arrow the union of their extensions at all arrows of the same kind whose surjection agrees with the given one on $N$. It is least because a symmetry fixing $N$ can move the pin of an instance off any given finite set, outside $N$, and any finite prescription extends to a surjection. *Finite Inextensibility.* Suppose that an inextensible relation at the root holds of infinitely many distinct tuples $x_1,x_2,\ldots$. At level $0$ it holds only of tuples that come from the root. For each $n$ let $Z_n$ hold at the root of everything except that, at a surjection that is one-to-one on the first $n$ points and on a pin of $x_n$, it does not hold of the image of $x_n$. A given tuple of the root necessarily has $Z_n$ for all large enough $n$. So the relation at level $0$ that on going back is given by the sequence of the $Z_n$, and otherwise holds of everything, holds necessarily of every tuple that comes from the root; but the given relation does not entail it. At the sites, a relation that omits a different tuple after each single rise serves in the same way.

*Write-up: [class-symmetries](class-symmetries.html). Address: `returning-sites-over-class-symmetries#maps-and-returns`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Transversal.

Suppose a property $F$ of type $(\sigma t)t$ holds of exactly one entity for each extension, $\sigma t$ being the type of the condition. Let the set $P$ pin $F$ down, let $E$ be the extension that the condition gives for $P$, and let $Y$ be the entity with extension $E$ of which $F$ holds. Let $S\supseteq P$ pin $Y$ down, and take $g$, $g'$ and $f$ for $S$. As $g$ fixes $P$ pointwise, $g\cdot F=F$, so $F$ holds of $g\cdot Y$, whose extension is $g\cdot E=E$. By uniqueness $g\cdot Y=Y$. Hence $g[S]$, which pins down $g\cdot Y$, also pins down $Y$. Now the extension of $Y$ at $f$ is $E$, since $f$ agrees with the identity on $S$. So its extension at $g'\circ f$ is $g'\cdot E$, by symmetry. But $g'\circ f$ agrees with $f$ on $g[S]$, so the extension of $Y$ at $g'\circ f$ is the same as at $f$, namely $E$. So $g'\cdot E=E$, against the condition.

*General argument `arguments/transversal-exchangeable-classes`. It requires that The entities of relational type at the evaluation object $W$ are [[symmetry-constraint|symmetric]] under a group of arrows $W\to W$ and [[pinning|pinned down]] by certain sets of points, any two of which are included in a third. For some type $\sigma t$ and every pinning set $P$, some entity of the type has an extension $E$ such that for every pinning set $S\supseteq P$ there are symmetries $g$ and $g'$ and an arrow $f:W\to W$ with: $g$ fixes $P$ pointwise and $g\cdot E=E$; $f$ agrees with the identity on $S$; $g'\circ f$ agrees with $f$ on $g[S]$; and $g'\cdot E\ne E$. (Agreement on a set includes agreement about which of its points are lost, and in any labels the arrows carry; the symmetries carry the trivial label. Where entities are tables compared by a filter or on a tree, $g$, $f$ and $g'\circ f$ must be arrows at which an entity's extension does not depend on the table chosen for it.) Here: As for Permutations of a divided set, with an exit for the signature, with the same type and extensions: $p_a$ is true at the surjections that send $a$ and $b$ to the same class, and false after every entrance. The arrows $f$, $g$ and $g'$ given there are permutations, so surjections, and at a surjection extensions are compared exactly. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Class symmetries, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/returning-sites-over-class-symmetries.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
