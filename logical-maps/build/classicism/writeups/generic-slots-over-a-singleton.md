# A root with generic slots

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Persistent Comprehension.** Every relation, including a proposition, is coextensive with a persistent one.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.

## Definition

There is a root in front of the model $K$ of [[coalesced-definable-root-signature]], which has Possibility+ (signature Σ) at its evaluation object $w$. The root has countably many slots for each relational type. For every object $u$ reachable from $w$, every function from the root's individuals to those of $u$ and every assignment to the slots of entities of their types at $u$, there is an entrance to $u$, acting on individuals by that function. Following it by an arrow of $K$ gives the entrance with the transported function and assignment. There are no arrows back to the root.

A root entity of relational type has an arbitrary extension at the identity, and at each entrance to $u$ an entity of $K$ at $u$, its transport there. These transports must commute with the arrows of $K$, and must depend on the values of only finitely many slots. Σ consists of one propositional constant. At every entrance its transport is its denotation in $K$; its truth value at the root is arbitrary. The model is evaluated at the root.

The root has a single individual, so such a function just picks an individual of $u$.

*A member of the group Roots with a free choice of parameters, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds BF (relational types), Possibility+ (signature Σ). Fails Infinity Schema (type e).

The construction verifies BF (relational types), Possibility+ (signature Σ). It refutes Infinity Schema (type e).

*Write-up: [singleton-entrance-to-infinite-individuals](singleton-entrance-to-infinite-individuals.html). Address: `generic-slots-over-a-singleton#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Vanishing Actuality, Inextensible Comprehension.

There are no arrows back to the root, and an entity at the root has an arbitrary extension at the identity and, independently, any admitted transports along the entrances. So the proposition true at the identity and $\bot$ along every entrance is admitted; it entails every truth, and is impossible after every entrance, which gives Vanishing Actuality. Given any relation, the entity with its actual extension, and $\bot$ along every entrance, is coextensive with it and is inextensible, since nothing has it after any entrance. At the variant this holds in each of the models of which the model is an ultraproduct, and so in it.

*Address: `generic-slots-over-a-singleton#isolated-root`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Well-Ordering.

An entity at the root may have any set of tuples as its actual extension, with $\bot$ along every entrance. Take a well-ordering of the domain of the type in question as the actual extension. At the variant this holds in each of the models of which the model is an ultraproduct, and so in it.

*Address: `generic-slots-over-a-singleton#well-orders-at-the-root`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: A root entity (in the ultraproduct, one in each factor) has an arbitrary extension at the identity, whatever its transports. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Possibility+ (signature Σ).

Let $P$ be a formula of the language of Σ, consistent with C(Σ), and let $\bar x$ be distinct individuals at the evaluation point, all distinct from the individuals denoted by constants in $P$. The individuals to which they are carried are again distinct from one another and from those the constants of $P$ denote there. So by Possibility+ (signature Σ) at that point $P$ is possible of them there, and hence of $\bar x$ at the evaluation point. The empty list is included.

*General argument `arguments/entrance-to-possibility-plus`. It requires that Some arrow, or some exit to another model, leads from the evaluation object to a point at which Possibility+ (signature Σ) holds when each constant of Σ is interpreted by the entity to which its denotation is carried. It carries distinct individuals to distinct individuals, and whatever is possible there of the entities carried there is possible of the original entities at the evaluation point. Here: Some entrance leads to the evaluation object of [[coalesced-definable-root-signature]], where Possibility+ (signature Σ) holds and the propositional constant is carried to its denotation. There is a single individual at the root, so distinct individuals go to distinct ones. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails ND (type t), Plenitude.

Let $h$ be an arrow other than the identity, and $p$ the proposition true at the identity only. Then $p\ne\bot$, but $h$ carries both to $\bot$. So Distinctness is Necessary (type t) fails. Plenitude fails for the relation $U$, of type $ttt$, whose actual extension relates $p$ to $\top$ and every other proposition to $\bot$; the condition provides it, and it is functional. An operation $X$ of type $tt$ with $Xp=\top$ and $X\bot=\bot$ would give, applying its transport along $h$ to $\bot$, both $\top$ and $\bot$, which are distinct at the target of $h$.

*General argument `arguments/isolated-free-root-nonidentity`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: There are no arrows back to the root, whose only loop is its identity. An entity at the root has an arbitrary actual extension; the bottom element at every entrance commutes with the arrows of $K$ and depends on no slot. It requires that Some arrow out of the evaluation object is not its identity. Here: There is an arrow to another object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, Vanishing Actuality, Truths are ND-necessary, Inextensible Comprehension, Persistent Comprehension, Transversal.

By the first part of the condition, the transport of $E^\circ$ along any arrow $h$ other than the identity has an empty extension at every arrow, so it is the bottom element; for the extension of $h\cdot E^\circ$ at $k$ is that of $E^\circ$ at $k\circ h$, which is not the identity. Let $p$ be the proposition true at the identity only.

*Strong Actuality, Vanishing Actuality.* $p$ is true, and it entails every truth. After any other arrow it is bottom, so there it entails everything, and $\Diamond p\to p$ holds. So necessarily $p$ entails every proposition or its negation, and necessarily it is true if possible.

*Truths are ND-necessary.* If $q$ is true, then $\Box(\Diamond p\to q)$, since $\Diamond p$ is true at the identity only; and $p$ is true.

*Inextensible and Persistent Comprehension.* Let $X$ have actual extension $E$. $E^\circ$ is coextensive with $X$. It is inextensible: if $Y$ is necessarily true of each member of $E$, then $E^\circ\le Y$, since the extension of $E^\circ$ is empty except at the identity; and after any other arrow $E^\circ$ is bottom. The complement of $D^\circ$, where $D$ is the complement of $E$, is also coextensive with $X$; it is true of everything after every other arrow, so it is persistent.

*Transversal.* Let $\mathcal F$ be the set of all $E^\circ$ for $E$ a set of entities of type $\sigma$. By the condition some property, $\mathcal F^\circ$, has $\mathcal F$ as its actual extension. Any property with actual extension $E$ is coextensive with $E^\circ$ and with no other member of $\mathcal F$.

*General argument `arguments/isolated-free-root`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: There are no arrows back to the root, whose only loop is its identity. An entity at the root has an arbitrary actual extension; the bottom element at every entrance commutes with the arrows of $K$ and depends on no slot. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite entrances and individual infinity, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/generic-slots-over-a-singleton.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
