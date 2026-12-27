# A dense order of grades and cuts [two objects at each grade]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Self-atoms are strong atoms.** At each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ □Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

Divide the rational numbers into two dense sets, the *grades* and the *cuts*. One or two objects are placed at each grade, and a root below them all. Each object has one arrow to itself and one to every strictly higher object. There is a single individual.

$G$ consists of the permutations of the objects induced by the order-preserving permutations of the rationals that take grades to grades and cuts to cuts, together with the exchanges of objects at the same grade if there are two. At an object other than the root the support points are the cuts and the objects at grades, and an entity's whole table must have a finite support. At the root an entity's extension at the root itself is arbitrary, and its extensions elsewhere must together be supported by finitely many cuts; an object at a grade may not be used.

There are two objects at each grade, neither of which leads to the other. The model is evaluated at the root. The constants of Σ denote the individual and the top elements.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Vanishing Actuality.

At each object the proposition true there and nowhere else is admitted. It is true, it entails every truth, and it is false for good after any move to another object.

*Write-up: [dense-grades](dense-grades.html). Address: `dense-grades-sites-twins#vanishing`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Grz, Self-atoms are strong atoms. Fails □Self-atoms are atoms.

*Grz.* The points of a support divide the order into finitely many intervals, on each of which a given proposition is always true or always false. So a true proposition is true at a later object of the last interval, or at the last single object, where it is true; from there on, once false it stays false. *Self-atoms are strong atoms* at the root: if a relation of the root is instantiated at some higher object, it is so again at a strictly higher one, by a symmetry that fixes its support. So at the first of these it is not an atom, being divided by the proposition true there only. Hence a self-atom has just one instance, at the root, and is impossible after any move. *At a higher object* the proposition true at just the two objects of one later grade is admitted. Where it is true it is an atom, but as a proposition of the earlier object it is divided by the proposition true at one of the two.

*Write-up: [dense-grades](dense-grades.html). Address: `dense-grades-sites-twins#twins`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: At the root the extension of an entity at the root itself is arbitrary. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Distinct tables differ at some arrow, so identity is literal. The property that has the entities with finite extensions as its instances at the object concerned, and no instances later, is supported by that object. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: For each of the infinitely many higher cuts, the proposition true at the objects below it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual, by definition. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual, by definition. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □McKinsey.

Let $p$ be a proposition of any object that can be reached, and suppose $\Box\Diamond p$ there. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$. Hence McKinsey holds at every world, and is necessary.

*General argument `arguments/propositions-settle-necessary-mckinsey`. It requires that For each object that can be reached, the evaluation object included, and each proposition there, some world seen from that object is one at which the proposition is necessary or impossible. This is so if every world sees some world that sees only itself (at an [[terminals|extensionalist sink]], for instance), the same or different ones. A sink with loops is not enough. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Above all the points of a finite support a proposition is true at every object or at none, since symmetries that fix the support take any such object to any other. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A dense order with separate grades and cuts, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/dense-grades.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
