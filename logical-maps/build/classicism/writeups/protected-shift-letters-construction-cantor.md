# An exact shift before the generic returns [Cantor group]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Besides the moves described next, every move carries an element of the group $\{0,1\}^{\mathbb N}$, these being added when moves are composed, and for each element $g$ of the group there is a move $z_g$ which no further move changes and which a move carrying $k$ turns, when made first, into $z_{k+g}$. An entity is admitted when there is a finite set of coordinates such that its extensions depend only on those coordinates of the group element. Relational constants denote top.

There is one individual. The moves are words in a [[loops-and-returns|return]] $j$, a *shift* $h$ and [[roots-and-entrances|entrances]] $0,1,2,\dots$, written in the order in which they are made, with two cancellations: $h$ followed by $j$ is no move at all, and an entrance followed by $j$ is the same as $j$ followed by $h$. So a return from an entrance does not lead back to the original entity, but to what became of it after $j$ and then $h$; the shift can be undone exactly. A relational entity assigns an extension, a set of tuples of entities, to every reduced word, and its actual extension is the one at the empty word. Two tables are identified when they agree at every word that does not begin with some returns followed by an entrance and, for each $a$, for almost all $n$ (in the sense of a fixed free ultrafilter), at every word beginning with $a$ returns and the entrance $n$. A proposition is necessary when its table is identified with the one that is true everywhere. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]].

*A member of the group Reduced-power stacks, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Inextensibility, □Axiom of Infinity (type t), Modal Well-Ordering, Necessity of Second-Order Analysis. Fails Tame Rigidity, Finite Weak Rigidity, BF (type t), Possible Infinity (type e), Analytic Necessitism, Functional Choice.

The first return tests a projection of the original input. The shift makes every input available to that projection, which allows the finite bound after shifting without imposing it on weak rigidity at the source.

*Write-up: [protected-shift](protected-shift.html). Address: `protected-shift-letters-construction-cantor#common`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds No Contingency (signature Σ), □McKinsey, □Atomlessness.

A further clopen split divides every occupied piece. The absorbing points test McKinsey.

*Write-up: [protected-shift](protected-shift.html). Address: `protected-shift-letters-construction-cantor#cantor`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: Let $p_k$ be true exactly at the words consisting of an entrance $n$ followed by $k$ shifts $h$, whatever group element the move carries. Let $z$ be entailed by every $p_k$. For each $n$ let $k(n)$ be the greatest $k\le n$ such that, beyond the entrance numbered $n$, $z$ is true wherever $p_0,\dots,p_k$ are, as the model compares tables (if there is none, let $r$ be false there); $k(n)$ exceeds any given number for almost all $n$. Let $r$ be true, beyond the entrance numbered $n$, exactly where $p_{k(n)}$ is. Then $r$ is compatible with $z$, being true after almost every entrance only where $z$ is, and incompatible with each $p_k$, since $k(n)\ne k$ for almost all $n$. Any set of tuples may be the actual extension of an admitted entity here, so the property and the pairing with numerals are in the domain. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The propositions $\Box p$ and $\Box\neg p$, for the following proposition $p$. The proposition true at the moves $z_g$ for which the first coordinate of $g$ is 0, and false elsewhere: nothing can change after a move $z_g$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual, and only one stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual, and only one stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/protected-shift-letters.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
