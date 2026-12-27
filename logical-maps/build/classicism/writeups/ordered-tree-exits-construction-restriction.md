# A line with Cantor marks [one arrow to each later time]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the labelled tree presentation, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent checks of the Cantor extension, transfer to labelled moves, common modal comparison and inextensible copies, 26 December 2026.</p>

## Package

- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ □Two-hat necessities are ND-necessary.** Necessarily, whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat. In C this is the identity $\hat{\hat\Box}=\Box_{\ne}$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

In every open interval of the real line take a Cantor set, the sets being disjoint; there are countably many. Take also a countable dense set of *cuts* outside them. A *marked time* is a point of one of the Cantor sets that this set approaches from both sides. An *ordinary time* is a real number that is neither a cut nor in a Cantor set. The individuals are the same countably infinite set at every object, and every arrow fixes them.

$G$ is the group of the increasing symmetries of the line that take cuts to cuts, and each Cantor set to a finite union of clopen parts of Cantor sets, in both directions. It fixes the individuals. The support points are the cuts and the Cantor sets, a Cantor set being fixed as a whole and not point by point; supports are finite.

The objects are all the ordinary and marked times, with one arrow from each to itself and to every later time. Consider the tables that assign to each time an extension on the entities at that time, and that are supported by a finite set. An entity of relational type at a time $s$ is the part of such a table that concerns $s$ and later times, two tables giving the same entity if they agree there. The model is evaluated at an ordinary time. The relational constants of Σ denote the top elements of their types, and its individual constants a single individual.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □.3, □BF, □Axiom of Infinity (type e), Two-hat necessities are ND-necessary. Fails 5-necessities are two-hat necessary, □Two-hat necessities are ND-necessary.

Any two arrows are comparable, which gives .3. Every arrow maps the entities of its source onto those of its target, which gives the Barcan Formula. For the rest, let $Y$ hold of a proposition if it has a support that does not contain the Cantor set of the present time. At an ordinary time every proposition has $Y$, but at a marked time some proposition lacks it. Each $z$ has a support that the times keep clear of for a while after the ordinary time $W$, so it is ND-necessary, and hence 5-necessary, that $Yz$; by the Barcan Formula for 5-necessity, it is 5-necessary that everything has $Y$. A truth $q$ at $W$ is likewise ND-possible throughout an interval around $W$, so any witness to two-hat necessity gives a witness to ND-necessity; and as every such interval contains a marked time, no $q$ witnesses the two-hat necessity of everything's having $Y$. At a marked time the proposition true except at ordinary times is two-hat necessary, since after an ordinary time there is a gap before the next point of the same Cantor set; but it is not ND-necessary.

*Write-up: [ordered-tree-exits](ordered-tree-exits.html). Address: `ordered-tree-exits-construction-restriction#ordered-returns`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Inextensible Comprehension, □Atomlessness.

A proposition that is true at some later time is true again soon after, since a symmetry that fixes its support can move a slightly later time to the given one. A cut between the two times divides the proposition, so none is an atom. For *Inextensible Comprehension* let $E$ be a relation at a time $t$. Take an interval about $t$ that avoids the support of $E$, except perhaps the Cantor set of $t$, and let $F$ hold, at a time in the interval, of the tuples that $E$ has held of at every earlier time of the interval of the same kind as $t$. Then $F$ has at $t$ only instances of $E$, and each is inherited from before, so $F$ is inextensible. It has all of them, because the support of an instance of $E$ at $t$ can be moved into the past without changing the instance.

*Write-up: [ordered-tree-exits](ordered-tree-exits.html). Address: `ordered-tree-exits-construction-restriction#moving-support`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: With one arrow to each later time this is plain. Where the arrows are symmetries, of two arrows $g$ to $B$ and $h$ to $C$ with $g^{-1}B\le h^{-1}C$ the second is $hg^{-1}$ after the first; and the arrow to $o$ follows every other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Dense exits and their marks, 24 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A line with Cantor marks, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/ordered-tree-exits.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
