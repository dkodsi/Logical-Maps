# Recurrent arithmetic with labelled partitions [symmetric at the negative world only]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The basic construction, which each member uses or modifies as described below, is this. There are two kinds of world, positive and negative, and each can see the other. $A$ is a set universe; $B$ is another, a set structure in $A$, which denies an arithmetical sentence true in $A$; and $T$ is an elementary copy of $A$, a set structure in $B$ that $B$ regards as countably saturated. The individuals are the natural numbers of $A$ at a positive world and those of $B$ at a negative one, except where another domain is specified. A relation at a negative world consists of an extension there, from $B$, and an entire relation of $T$, its *return part*. The arrow back to a positive world identifies $T$ with $A$ and reads the return part. A relation at a positive world consists of an extension there and enough information to compute its extension at the negative worlds, coded by reals of $B$; its return part there is its own image in $T$. So going to a negative world and back acts as an elementary map of $A$, and saturation makes the interpretation of every term denote. Names are interpreted by zero and by relations true of everything at every world.

Take the three universes of the basic model, with the return folded onto the positive universe. At a world, a *condition* consists of a partition of finitely many numbers, called labels, into classes, and finitely many bits for each class; a stronger condition decides more. A generic filter of conditions, chosen at each world, gives a partition of all the labels and a real for each class. Truth values are first taken in the complete Boolean algebra $C$ of regular open sets of conditions of the world's universe; a tuple is in the extension of a relation if its value is in the filter.

At each world a relation is given by a function to $C$ and, at the negative world, a return part, as in the basic model. The finite permutations of the labels act on $C$ and on the entities, and provide arrows from the world to itself. Each relation must be unaffected by all the permutations that leave alone a certain finite set of labels, its *support*. Only the negative world is treated so. A positive relation has an arbitrary extension at the positive world, and its extension at the negative world must be unaffected by every permutation of the labels. Permutations do not act on the return parts. The individuals are the numbers of the world's universe, on which the permutations do nothing. Relational constants denote the relations true of everything, and individual constants zero. Evaluation point: positive.

*A member of the group Recurrent worlds with changing arithmetic, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds B for sentences of Σ. Fails Necessity of Arithmetic.

At each world the individuals are the numbers of a set universe, and satisfy induction for the properties in the domain. So arithmetic at type $e$ is that of $A$ at the positive world and that of $B$ at the negative one, and these disagree. From either world one can go back to that very world, and the constants denote the same as before.

*Write-up: [recurrent-labelled-partitions](recurrent-labelled-partitions.html). Address: `recurrent-labelled-partitions-construction-negative-labelled#arithmetic`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Gallin Extensional Comprehension, Necessity of Second-Order Analysis.

Given an extension at the positive world, let a relation have it there, and hold at the negative world of the tuples whose return parts are in its image. This is unaffected by permutations, which do nothing to return parts, and both it and its negation are persistent. Real number structures exist only at the positive world. Any two there are isomorphic, and so agree on every second-order sentence.

*Write-up: [recurrent-labelled-partitions](recurrent-labelled-partitions.html). Address: `recurrent-labelled-partitions-construction-negative-labelled#fixed-entrance`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: At the positive world every set of tuples of entities, in the sense of $A$, is an extension; the value at the negative world may be $\bot$ throughout. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type e).

At a reachable object let $R$ be the relation given by the condition, a one-to-one function from a set of individuals into that set less its member $a$. The properties $F:=\lambda x\, .\,\exists y\, .\,Rxy$ and $F':=\lambda y\, .\,\exists x\, .\,Rxy$ are in the domain, $F'$ is a subproperty of $F$ that $a$ lacks, and $R$ is a bijection between them. No finite property is in bijection with a subproperty that omits one of its instances, and every subproperty of a finite property is finite, both by theorems of C ([[finite-subrelations-and-minimal-instances]], parts 2 and 1). So $F$ is not finite in the sense of the object language, and therefore neither is the property of being an individual: the Axiom of Infinity at type $e$ is true at this object. As this holds at every reachable object, the Axiom is necessary. The argument uses only what the model itself says about finiteness, so it covers models whose numbers are nonstandard, where a property with infinitely many instances may be finite in the model's sense.

*General argument `arguments/necessary-axiom-of-infinity-dedekind-infinite-individuals`. It requires that At every object reachable from the evaluation point identity at type $e$ is literal, and some binary relation between individuals in the domain has as its actual extension a one-to-one function from a set of individuals into that set less one of its members. (The set need not contain every individual, and it may be infinite only from inside the model, as when the individuals are the natural numbers of a nonstandard universe and the function is successor.) A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: The individuals are the natural numbers of $A$ or of $B$. Successor on them is the extension of a relation whose values are only top and bottom, and which is unaffected by every permutation. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the universal relation of its type, which is the top element. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Recurrent arithmetic with labelled partitions, 26 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, local Peano comparison and real traces in recurrent arithmetic without real number structures, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/recurrent-labelled-partitions.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
