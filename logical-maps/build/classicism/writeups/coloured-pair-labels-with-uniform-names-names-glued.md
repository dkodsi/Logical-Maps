# Shrinking colours on pair labels [Logical Necessity]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Rigid Rigidity.** Necessarily, being rigid is a rigid property of relations, including propositions.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ □Weakly Rigid Weak Rigidity.** Necessarily, being weakly rigid is a weakly rigid property of relations, including propositions.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.

## Definition

In the version with No Contingency this is a [[symmetry-constraint|symmetric ideally-full]] model with finite pinning sets: the relational domains hold exactly the symmetric entities [[pinning|pinned down]] by finitely many points. The version with Logical Necessity is obtained from models of this kind by compactness.

There is one object, a countable set of points in which each pair of distinct points $x,y$ has a positive integer $d(x,y)=d(y,x)$ as its *label*, and each point has a nonempty finite set of natural numbers as its *colours*. Having an even label (or being identical) is an equivalence relation. The labels and colours are otherwise unrestricted, and the structure is generic: every way of adding one new point to a finite set, consistent with the condition on even labels, is realized. The arrows are the surjections $h$ with $d(hx,hy)\le d(x,y)$ for which every colour of $hx$ is a colour of $x$. The symmetries are the permutations that preserve all labels and colours. Evaluation is at the identity.

The individuals are the points, and the arrows act on them as functions.

The interpretation of Σ is what distinguishes the two versions of this record; it is given next.

The constants are interpreted so as to give Logical Necessity (signature Σ). For any finitely many instances of it, distinct colours of an extra individual are used to tell apart arrows after which the constants have the required denotations; these interpretations are then combined ([[gluing|glued constants]]). An interpretation that serves for all instances at once is obtained by compactness, so this model has the same true pure sentences as the action model just described, but is not that model itself.

*A member of the group Labels and colours on the points, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Analytic Necessitism, Logical Necessity, □Rigid Rigidity, □Boolean Completeness. Fails □Weakly Rigid Weak Rigidity.

The construction verifies Analytic Necessitism, Logical Necessity, □Rigid Rigidity, □Boolean Completeness. It refutes □Weakly Rigid Weak Rigidity.

*Write-up: [coloured-pair-labels-with-uniform-names](coloured-pair-labels-with-uniform-names.html). Address: `coloured-pair-labels-with-uniform-names-names-glued#case-glued`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Grz, □Atomlessness, □Axiom of Infinity (type e), Second-Order Analytic Necessitism. Fails Intensional Choice, Transversal, Rigid Power.

This model has the same true pure sentences as the version in which the constants denote universal relations and one individual, its complete pure theory being retained when the constants are interpreted by compactness. Each of these principles is pure, or a schema all of whose instances are pure, and is settled in that version by the conditions it meets and by its own arguments: Grz by the bounded rank on finite sets, Atomlessness by the absence of atoms, the Axiom of Infinity by the infinitely many individuals, Second-Order Analytic Necessitism by the constant relations, and the failures of Intensional Choice, Transversal and Rigid Power by the moved instances, the classes of the relation "identical or with an even label", and the merged parameters.

*Write-up: [coloured-pair-labels-with-uniform-names](coloured-pair-labels-with-uniform-names.html). Address: `coloured-pair-labels-with-uniform-names-names-glued#same-pure-sentences`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Intensional Choice.

At the type of the condition's $F$. Suppose $G$ entails $F$ and is necessarily uniquely instantiated. Let $h$ be the world that the condition gives for $G$, and let $\{y\}$ be the extension of $G$ at $h$. Then $y$ is in the extension of $F$ at $h$, since $G$ entails $F$. By the condition a permutation moves $y$ and preserves the extension of $G$ at $h$; so that extension also contains something other than $y$, a contradiction. $F$ is necessarily instantiated, so Intensional Choice fails for it. In the usual case let the set $N$ pin $G$ down and take $h$ and $g$ as described there. Since $g\circ h$ agrees with $h$ on $N$, the extension of $G$ at $g\circ h$ is the same as at $h$; by symmetry it is also the image of that extension under $g$. So $g$ preserves the extension of $G$ at $h$. The condition collapse-onto-point describes the case in which $h(N)$ is a single point outside the extension of $F$ at $h$.

*General argument `arguments/intensional-choice-moved-instances`. It requires that There is a necessarily instantiated entity $F$ of some type $\sigma t$ at the evaluation object such that, for every entity $G$ of that type there, some world $h$ that counts for necessity there has every member of $F$'s extension at $h$ sent to something else by a permutation of the domain that preserves $G$'s extension at $h$. (The usual case: entities are [[symmetry-constraint|symmetric]] and [[pinning|pinned down]] by small sets of points, and for every pinning set $N$ there is an arrow $h$ (where tables are compared by a filter, one in every large set of the arrows compared) such that each member of $F$'s extension at $h$ is moved by a symmetry $g$ of $h$'s target that fixes $h(N)$ pointwise, with $g\circ h$ again an arrow. If the model is obtained by compactness from models with the same true pure sentences, this is required of those.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "some world that counts" may be read as some arrow in each large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: Fix an individual $a$ and let $F$ be the property of having an even label to $a$, which excludes $a$ itself. We may suppose that $a$ is in $N$. Some arrow $h$ sends the members of $N$ to different individuals with label $1$ to one another and with the same colours, so that no other member of $N$ goes into the class of $h(a)$. An instance $y$ of $F$ at $h$ is in that class and is not in $h[N]$, and another individual has the same colours and the same labels to $h[N]$; a symmetry fixing $h[N]$ carries $y$ to it. (When the names are glued the model has the same true pure sentences as this one.) By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Stated for permutations that preserve the extension of $G$, with symmetry and pinning as the usual case, so that it no longer requires symmetric-domains and covers infinite pinning sets, sinks and symmetries that are not arrows.

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: Let the finite set $N$ pin $S$ down. As the structure is generic, there are individuals $a,b$ outside $N$ with the same colours and the same labels to the members of $N$, and a symmetry that fixes $N$ and exchanges them. (When the names are glued the model has the same true pure sentences as this one.) By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Transversal.

Suppose a property $F$ of type $(\sigma t)t$ holds of exactly one entity for each extension, $\sigma t$ being the type of the condition. Let the set $P$ pin $F$ down, let $E$ be the extension that the condition gives for $P$, and let $Y$ be the entity with extension $E$ of which $F$ holds. Let $S\supseteq P$ pin $Y$ down, and take $g$, $g'$ and $f$ for $S$. As $g$ fixes $P$ pointwise, $g\cdot F=F$, so $F$ holds of $g\cdot Y$, whose extension is $g\cdot E=E$. By uniqueness $g\cdot Y=Y$. Hence $g[S]$, which pins down $g\cdot Y$, also pins down $Y$. Now the extension of $Y$ at $f$ is $E$, since $f$ agrees with the identity on $S$. So its extension at $g'\circ f$ is $g'\cdot E$, by symmetry. But $g'\circ f$ agrees with $f$ on $g[S]$, so the extension of $Y$ at $g'\circ f$ is the same as at $f$, namely $E$. So $g'\cdot E=E$, against the condition.

*General argument `arguments/transversal-exchangeable-classes`. It requires that The entities of relational type at the evaluation object $W$ are [[symmetry-constraint|symmetric]] under a group of arrows $W\to W$ and [[pinning|pinned down]] by certain sets of points, any two of which are included in a third. For some type $\sigma t$ and every pinning set $P$, some entity of the type has an extension $E$ such that for every pinning set $S\supseteq P$ there are symmetries $g$ and $g'$ and an arrow $f:W\to W$ with: $g$ fixes $P$ pointwise and $g\cdot E=E$; $f$ agrees with the identity on $S$; $g'\circ f$ agrees with $f$ on $g[S]$; and $g'\cdot E\ne E$. (Agreement on a set includes agreement about which of its points are lost, and in any labels the arrows carry; the symmetries carry the trivial label. Where entities are tables compared by a filter or on a tree, $g$, $f$ and $g'\circ f$ must be arrows at which an entity's extension does not depend on the table chosen for it.) Here: $E$ is a class $K$ of the relation of having an even label, disjoint from $P$. $g$ moves the members of $S$ outside $P$ out of $S$ within their classes; $f$ is the identity on $S$ and sends the members of $g[S]$ outside $P$ to individuals outside $K$ with label $1$ to one another and to all members of $S$, which is allowed since labels may fall; $g'$ fixes $P$ and these images and sends some member of $K$ to an individual of another class with the same colours and the same labels to them. All these exist because the structure is generic. (When the names are glued the model has the same true pure sentences as this one.) By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Rigidity under shrinking colours and branching entrances, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/coloured-pair-labels-with-uniform-names.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
