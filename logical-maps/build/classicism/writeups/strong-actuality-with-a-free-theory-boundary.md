# Strong actuality with a free theory boundary

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Actuality.** There is a true proposition that entails every true proposition.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.

## Definition

There are two objects, $A$ with one individual and $B$ with two, an arrow $f$ from $A$ to $B$ and an arrow $g$ back with $g\circ f=1_A$. The remaining objects are complete consistent theories $U$ extending Classicism, in a language with many extra constants, in which every true existential claim has a witness. The entities of $U$ are the closed terms of the language, two being the same if $U$ says so, and its arrows to other theories are the substitutions of closed terms for the extra constants that preserve the identities of $U$. From $A$ and from $B$ there is an exit to $U$ for each way of assigning entities of $U$ to the extra constants. Going first from $A$ to $B$ or back makes no difference to the exit, and no arrow returns.

A relational entity at $A$ or $B$ consists of an arbitrary extension at each arrow to $A$ or $B$ and a closed term, two terms being the same if Classicism proves them so. The term gives the transports along the exits, by substitution. All individuals are carried to the value of one fixed extra constant. The model is evaluated at $A$. Each constant of Σ has every tuple in its extension at the arrows to $A$ and $B$, and an extra constant of its own as its term.

*A member of the group Every consistent description made possible, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Maximalism (signature Σ), Strong Actuality, Inextensible Comprehension. Fails Two-hat necessities are ND-necessary.

A proper retract with a unique return supports a strong actual atom and separates both narrower necessity comparisons, while the boundary supplies signature Maximalism.

*Write-up: [complete-symmetric-paired-sites](complete-symmetric-paired-sites.html). Address: `strong-actuality-with-a-free-theory-boundary#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Possibility+ (signature Σ).

There is one individual at $A$, and Σ has no individual constants. So only two sorts of instance need checking: $P$ is closed, or has one free individual variable $x$. Suppose $P$ is consistent with C(Σ). Replace each constant of Σ in it by the extra constant that is its term, and $x$ by the extra constant $b$ to whose value every exit carries the individual of $A$. The result is still consistent with Classicism, since the extra constants are arbitrary and distinct, so it belongs to one of the theories $U$. The exit from $A$ to $U$ that assigns each extra constant its own value makes $P$ true of the individual. So Possibility+ (signature Σ) holds at $A$.

*Address: `strong-actuality-with-a-free-theory-boundary#exit-to-a-witness`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Well-Ordering. Fails Infinity Schema (type e).

An entity at $A$ may have any set of tuples as its extension at the identity, whatever its term. Take as extension a well-ordering of the domain of the type in question. And there is just one individual at $A$.

*Address: `strong-actuality-with-a-free-theory-boundary#well-orders`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: The extensions at the arrows to $A$ and $B$ are arbitrary, whatever the attached term. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Actuality, Truths are two-hat necessary.

A true proposition entailing every truth is what Actuality asks for. Let $p$ be true, and let $a$ be the proposition of the condition; $a$ is true and entails $p$. We show that $a$ is not ND-possible at any arrow $h$ at which it is false. Some proposition $v$ true at $h$ is impossible at every later arrow at which $a$ is true. So at $h$ it is necessary that if $v$ is possible, $a$ is false: $v$ witnesses that $\neg a$ is ND-necessary at $h$. So necessarily, if $a$ is ND-possible then $a$, and hence $p$, is true. Thus $a$ is a truth whose ND-possibility necessitates $p$, which is what it is for $p$ to be two-hat necessary.

*General argument `arguments/regained-at-a-loss`. It requires that At the evaluation object some proposition $a$ in the domain is true and entails every truth; and for every arrow $h$ at which $a$ is false, some true proposition in the domain at the target of $h$ is impossible at every later arrow at which $a$ is true again. In a model that is not literally an action model, “arrow” means “world seen”, and sets of worlds that necessity disregards are left out. Here: At $A$ let $a$ be true at the identity and at no other arrow to $A$ or $B$, with a term for the contradictory proposition; extensions are arbitrary and independent of the term. After $f$ let $v$ be the like proposition at $B$, true at the identity of $B$ alone. The proposition $a$ is true again only after $g$, and $v$ is impossible there, since $f\circ g\neq1_B$. After an exit to a theory $a$ is false for good. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite supports, free theory boundaries and narrower necessities, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/strong-actuality-with-a-free-theory-boundary.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
