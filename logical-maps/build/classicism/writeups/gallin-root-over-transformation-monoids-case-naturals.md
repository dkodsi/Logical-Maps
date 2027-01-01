# A split root over full transformation monoids [fixed natural numbers]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; checked by Two other OpenAI Codex researchers independently checked Gallin coextensions and the ordinary-only self-atom at the accessible site..</p>

## Package

- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **5.** Every possible proposition is necessarily possible.
- **Weak Rigid Comprehension.** Every relation, including a proposition, is coextensive with a weakly rigid one, that is, with one that is weakly persistent and weakly inextensible.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **ND.** Distinct things of any type are necessarily distinct.
- **Actuality.** There is a true proposition that entails every true proposition.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **¬ □Self-atoms are atoms (type t).** Necessarily, every self-atom is an atom.
- **¬ □Self-atoms are strong atoms (type t).** Necessarily, every self-atom is a strong atom.
- **¬ □Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

A [[roots-and-entrances|root]] $r$ has an [[roots-and-entrances|entrance]] $h_b$ to each [[core-and-stages|stage]] $b$ and a [[loops-and-returns|split return]] $j_b$ from it, with $j_bh_b=1_r$. Every ordinary arrow $m$ from $b$ to $c$ satisfies $mh_b=h_c$. Ordinary transport preserves the return coordinates. With one return this says $j_cm=j_b$. A path passing through $r$ reduces to an entrance, a return, an identity at the root or a reset $h_cj_b$, keeping track of which return was taken. There are countably many stages, whose ordinary arrows are the monoid of all maps on the natural numbers, with the permutations as symmetries. Profiles are equivariant, with no pin required. Relational names denote top. There are no partial-injection coefficients. Every stage has exactly one return. Individuals are the natural numbers. All maps on them are identities. Interpret individual names by zero. At each relational type a root relation has an unrestricted [[tagged-tuples|actual extension]] and an independent extension at each stage, invariant under the stage's designated symmetries. A stage relation has an ordinary profile, as described for the stages, and one independent [[roots-and-entrances|whole]] root entity for each of the stage's returns. Ordinary arrows shift the profile and preserve the return coordinates, the returns are their projections, and the entrance sends a root entity to the profile whose extension at each ordinary arrow ending at a stage $c$ is the entity's extension at $c$, with that entity at each return. Evaluate at the root.

The split construction of [[functional-choice-over-supported-stages]] with full transformation monoids as its stages.

*A member of the group Split-return roots over stages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails □Self-atoms are atoms (type t), □Self-atoms are strong atoms (type t), □Strong Actuality.

At a site take the inverse image of the permutation orbit under right multiplication by the successor injection, with bottom return. Every instantiated transport is a single ordinary orbit with bottom return, but the original profile splits into two nonempty invariant pieces. The true site atom has this nonatomic transport and hence fails to be strong.

*Write-up: [gallin-root-over-transformation-monoids](gallin-root-over-transformation-monoids.html). Address: `gallin-root-over-transformation-monoids-case-naturals#split-self-atom`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Axiom of Infinity (type e).

Every finite count of individuals is realized at every object, and all current extensions are available, including the property of being one of the standard numerals.

*Write-up: [gallin-root-over-transformation-monoids](gallin-root-over-transformation-monoids.html). Address: `gallin-root-over-transformation-monoids-case-naturals#fixed-individuals`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Functional Choice, Well-Ordering, Boolean Completeness, Atomicity, 5.

Choose literal outputs $d(x)$ for a serial relation at the root. In the actual row use the current extension of $d(x)$ at input $x$. At $b$ use its $b$-extension at $h_bx$, empty off the entrance image. These instructions are unambiguous since $j_bh_b=1$, and invariant since the inputs in that image are fixed pointwise and every output row is invariant. Application recovers all coordinates of $d(x)$. An external well-order is admitted as a current extension. Unions are taken coordinatewise, and any occupied coordinate contains an atom, a single current tuple or a single stage orbit confined to that coordinate. Finally any possibility at the root is still possible after each entrance by returning, which proves 5.

*From the group *Split-return roots over stages*, shared argument `atomic-partial-injection-and-multiset-returns#choices-and-unions`. It requires that Evaluate at the root with unrestricted current extensions and independent invariant entrance rows. Here: The evaluation point is the root. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Weak Rigid Comprehension.

For a current extension $E$ take the relation $H_E$ with rows $E$ and $h_b[E]$. All members persist from the root. Every tester necessarily accepting each of them includes all these rows, so $H_E$ is weakly rigid. This argument uses only the tests from the root itself.

*From the group *Split-return roots over stages*, shared argument `atomic-partial-injection-and-multiset-returns#exact-entrance-images`. It requires that Evaluate at the root with unrestricted current extensions and independent invariant entrance rows. Here: The evaluation point is the root. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Gallin Extensional Comprehension.

Take $E$ and the inverse images $j_b^{-1}[E]$. The return ignores stage symmetries, so these rows are invariant. For every tuple, including a new tuple at a stage, membership is unchanged along ordinary arrows by $j_cm=j_b$, at returns by definition and at entrances by $j_bh_b=1$. This gives persistence for both signs. In the paired model with large-set tests the equalities hold on every tag.

*From the group *Split-return roots over stages*, shared argument `atomic-partial-injection-and-multiset-returns#return-preimages`. It requires that Evaluate at the root with unrestricted current extensions and independent invariant entrance rows. Here: The evaluation point is the root. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Rigid Comprehension, Tame Rigidity, Rigid Power, Weakly Rigid Power.

Here every further box tests individual arrows and every target tuple. Along each arrow after an entrance the current members of $H_E$ map onto its next extension, by the composition identities. Thus the weak argument for exact images applies at every such point, proving rigidity. Two weakly rigid coextensions are equal, by testing each with the other. This gives Tame Rigidity at the root. For either power of $H_E$, every member at an entrance has extension $h_b[D]$ for some $D\subseteq E$, since $h_b$ is injective. It is weakly rigid there and hence identical to the transport of $H_D$. Conversely every such $H_D$ transports into both powers. Their rows are therefore exactly the images of the root family of the $H_D$, which proves rigidity of the powers. This step would require additional justification with a large-set test in place of separate arrows.

*From the group *Split-return roots over stages*, shared argument `atomic-partial-injection-and-multiset-returns#pointwise-entrance-powers`. It requires that Evaluate at the root with unrestricted current extensions and independent invariant entrance rows. Here: The evaluation point is the root. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds ND, Actuality, Transversal. Fails Truths are ND-necessary.

Different entities of the root are never sent to the same one, since every entrance can be undone by a return. The proposition true at the root and false at every entrance is a true atom. Of the relations at the root with a given actual extension just one has an empty extension at every entrance, and the property of having empty extensions at every entrance is itself the actual extension of some property, every actual extension at the root being admitted: this gives Transversal. Finally the true proposition just mentioned is false after an entrance, although every truth of the root is still possible there, by returning; so it is not ND-necessary.

*Write-up: [functional-choice-over-supported-stages](functional-choice-over-supported-stages.html). From the group *Split-return roots over stages*, shared argument `atomic-partial-injection-and-multiset-returns#ordinary-source`. It requires that Evaluate at the root with unrestricted current extensions and independent invariant entrance rows. Here: The evaluation point is the root. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Strong Actuality.

Take the proposition true at the root and false at every entrance. It entails every proposition of the root or its negation. After an entrance its ordinary extensions are empty and its return coordinate is the original proposition, so it is true only after a return, where it again entails every proposition or its negation. As each stage has only one return, it does so at the stage too.

*Write-up: [functional-choice-over-supported-stages](functional-choice-over-supported-stages.html). From the group *Split-return roots over stages*, shared argument `atomic-partial-injection-and-multiset-returns#source-strong-actuality`. It requires that Evaluate at the root with unrestricted current extensions and independent invariant entrance rows. Here: The evaluation point is the root. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Truths are two-hat necessary.

Let $q$ be the proposition true at the root and false at every entrance. It is enough that $q$ is not ND-possible after any entrance $h_b$: then $q$ is a truth such that necessarily, if it is ND-possible, every truth of the root holds. After $h_b$ the proposition $q$ is false at every ordinary arrow and true only when the root is reached again. Let $s$ be the proposition of the stage true at every ordinary arrow out of it, with the impossible proposition as its coordinate at every return. It is admitted, being constant, and it is true. Once the root is reached $s$ is impossible. So wherever $q$ is true, the truth $s$ is no longer possible, which is to say that $q$ is not ND-possible at the stage. This holds also when several returns lead to the root.

*Write-up: [class-embeddings-and-two-hat-necessity-at-return-sites](class-embeddings-and-two-hat-necessity-at-return-sites.html). From the group *Split-return roots over stages*, shared argument `atomic-partial-injection-and-multiset-returns#source-two-hat-guard`. It requires that Evaluate at the root with unrestricted current extensions and independent invariant entrance rows. Here: The evaluation point is the root. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: The actual extension at the root is arbitrary. At a stage there are no pins, and distinct symmetries are distinct arrows, and a symmetry after an arrow that is not a permutation is again not one: given a set $E$ of tuples, take $\pi\cdot E$ at each symmetry $\pi$ and the empty set elsewhere. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Every ordinary arrow $m$ from $b$ to $c$ satisfies $j_cm=j_b$, and $j_bh_b=1_r$, so any two arrows out of an object can be followed by arrows that make them equal. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Actuality, □Truths are two-hat necessary.

At any object in question, a true proposition entailing every truth is what Actuality asks for. Let $p$ be true, and let $a$ be the proposition of the condition; $a$ is true and entails $p$. We show that $a$ is not ND-possible at any arrow $h$ at which it is false. Some proposition $v$ true at $h$ is impossible at every later arrow at which $a$ is true. So at $h$ it is necessary that if $v$ is possible, $a$ is false: $v$ witnesses that $\neg a$ is ND-necessary at $h$. So necessarily, if $a$ is ND-possible then $a$, and hence $p$, is true. Thus $a$ is a truth whose ND-possibility necessitates $p$, which is what it is for $p$ to be two-hat necessary. All this holds at the target of every arrow out of the evaluation object, so both principles are necessary.

*General argument `arguments/regained-at-a-loss-everywhere`. It requires that At the evaluation object, and at the target $V$ of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there; and for every arrow $h$ out of $V$ at which $a$ is false, some true proposition in the domain at the target of $h$ is impossible at every later arrow at which $a$ is true again. In a model that is not literally an action model, “arrow” means “world seen”, and sets of worlds that necessity disregards are left out. Here: At $r$ take $a$ true at the identity alone: the actual extension is unrestricted. At an entrance $h_c$ let $v$ be the proposition true at every ordinary arrow and empty in the return coordinate. It is true and has the stage's symmetries, and the only later arrow at which $a$ is true is the return, where $v$ has become empty. At a stage let $a$ be true at the ordinary arrows that are permutations. It is equivariant, and a truth is true at all permutations, by equivariance, so $a$ entails it. If $a$ is false at an arrow but true at a later one, both are ordinary, the first is injective and not onto, and the arrow between them is not injective. The proposition, true at the first, that is true at just the permutations is then impossible at the later one. After a return $a$ is empty. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 27 November 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Fixed individuals over transformation monoids, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/gallin-root-over-transformation-monoids.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, intensional action models.
