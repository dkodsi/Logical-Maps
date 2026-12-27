# Principal return with a separate branch

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi.</p>

## Package

- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Actuality.** There is a true proposition that entails every true proposition.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **¬ Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.

## Definition

There are a [[roots-and-entrances|root]] $R$, an *ordinary site* $S$, the target of one principal [[roots-and-entrances|entrance]] from the root, and an old model on a separate branch, whose domain at type $\tau$ is $K_\tau$. At a relational type, an entity of the root is a triple $(P,Q,a)$: any extension $P$ at $R$, any extension $Q$ at $S$, and any $a$ in $K_\tau$. The branch sends $(P,Q,a)$ to $a$. An entity of $S$ is a pair $(Q,[x])$: an extension at $S$, and as its bottom return coordinate a class in the [[reduced-returns|ultrapower]] of the root's domain by a free ultrafilter on the natural numbers. The return from $S$ reads the second place, and so leads into the ultrapower of the whole construction, from which the same steps can be repeated. An ordinary entrance remembers the entire root entity in the return coordinate, by a constant [[reduced-returns|germ]] or a constant value. Thus the entrance sends $(P,Q,a)$ to $(Q,[(P,Q,a)])$, with a constant sequence in the second place. Work in the universe of sets, iterate along finite histories, and evaluate at the initial root $R$.

The separate branch leads to the evaluation point of [[coalesced-definable-root-signature]]. The individuals at $R$ are those of that point, and constants have an arbitrary extension at $R$ and the values they have there on the branch.

*A member of the group Principal entrances with reduced returns, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibility+ (signature Σ), Strong Actuality. Fails Inextensible Comprehension.

The root atom decides each return by the ultrafilter. A moving omission on the return rules out inextensible copies of the infinite scalar field.

*Write-up: [maximalist-entrances-and-returns](maximalist-entrances-and-returns.html). Address: `principal-return-with-a-separate-branch#signature`. By GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 2026-12-26.*

### Holds Finite Inextensibility.

Let $F$ be inextensible at $R$, with extension $E$. The extension of $F$ at $S$ is included in the image of $E$ under the entrance, since the relation with that image as its extension at $S$, and full otherwise, necessarily holds of each member of $E$. Suppose $E$ is infinite, and let $x_1,x_2,\dots$ be different members. At $S$ take the relation that has every tuple in its extension and whose return is given at index $i$ by the relation of $R$ that leaves out just $x_i$ from its actual extension. Every member of $F$ at $S$ is the image of a fixed member of $E$, which is left out at one index at most, so it necessarily has this relation. But after the return $F$ holds of the class of the sequence $x_1,x_2,\dots$, and this relation does not. So $F$ is not weakly inextensible at $S$, against the assumption. Nothing here depends on the separate branch.

*Write-up: [maximalist-entrances-and-returns](maximalist-entrances-and-returns.html). Address: `principal-return-with-a-separate-branch#omission-at-the-return`. By GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: In the triple $(P,Q,a)$ the extension $P$ at the root is any set of tuples. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Possibility+ (signature Σ).

Let $P$ be a formula of the language of Σ, consistent with C(Σ), and let $\bar x$ be distinct individuals at the evaluation point, all distinct from the individuals denoted by constants in $P$. The individuals to which they are carried are again distinct from one another and from those the constants of $P$ denote there. So by Possibility+ (signature Σ) at that point $P$ is possible of them there, and hence of $\bar x$ at the evaluation point. The empty list is included.

*General argument `arguments/entrance-to-possibility-plus`. It requires that Some arrow, or some exit to another model, leads from the evaluation object to a point at which Possibility+ (signature Σ) holds when each constant of Σ is interpreted by the entity to which its denotation is carried. It carries distinct individuals to distinct individuals, and whatever is possible there of the entities carried there is possible of the original entities at the evaluation point. Here: The branch leads to the evaluation point of [[coalesced-definable-root-signature]], where Possibility+ (signature Σ) holds; the individuals at $R$ are those of that point, and the constants are carried to what they denote there. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Actuality, Truths are two-hat necessary.

A true proposition entailing every truth is what Actuality asks for. Let $p$ be true, and let $a$ be the proposition of the condition; $a$ is true and entails $p$. We show that $a$ is not ND-possible at any arrow $h$ at which it is false. Some proposition $v$ true at $h$ is impossible at every later arrow at which $a$ is true. So at $h$ it is necessary that if $v$ is possible, $a$ is false: $v$ witnesses that $\neg a$ is ND-necessary at $h$. So necessarily, if $a$ is ND-possible then $a$, and hence $p$, is true. Thus $a$ is a truth whose ND-possibility necessitates $p$, which is what it is for $p$ to be two-hat necessary.

*General argument `arguments/regained-at-a-loss`. It requires that At the evaluation object some proposition $a$ in the domain is true and entails every truth; and for every arrow $h$ at which $a$ is false, some true proposition in the domain at the target of $h$ is impossible at every later arrow at which $a$ is true again. In a model that is not literally an action model, “arrow” means “world seen”, and sets of worlds that necessity disregards are left out. Here: At $R$ let $a$ be the triple with $P$ true, $Q$ false and the entity of the old model empty. After the entrance to $S$ let $v$ be true at $S$ with the class of the empty root entity; the return makes it empty, and that is the only way in which $a$ becomes true again. After the branch $a$ is false for good. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **New R-to-T via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, Finite entrances and returns, Possibility+ with restricted rigidity and comprehension, and Rigidity under returns, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/principal-return-with-a-separate-branch.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
