# Reset columns with independent marker entrances

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

There is one [[core-and-stages|stage]] and one individual. Fix a free ultrafilter on the natural numbers and a set of letters called *markers*. The moves are the finite words of markers, each of them possibly followed by one *column* $z_n$, for a natural number $n$. When moves are composed a marker erases a column just before it, and a column just after another column has no effect: $z_nj=j$ and $z_nz_m=z_n$. A relational entity assigns an extension, a set of tuples of entities, to every move; two tables are identified when they agree at every word $w$ of markers and, for each $w$, at $wz_n$ for almost all $n$. All such entities are admitted, and the actual extension is the one at the empty word. A proposition is necessary when it is true after every word $w$ of markers and, for each $w$, after $wz_n$ for almost all $n$. There is one marker for each way of substituting constants of Σ for the variables of a formula without constants, and the constants are [[gluing|glued]]: after that marker they denote entities of which the formula is false, if there are any. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]].

*A member of the group Repeated ultrapowers, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Vanishing Actuality.

Let $a$ be the proposition true at the empty word only. It is true and it is an atom. No word other than the empty one reduces to it, so $a$ is false after every move other than the empty one, and cannot become true again. So whenever $a$ is possible nothing has changed, and every truth holds. This argument can be repeated after any word.

*Address: `reset-columns-with-independent-marker-entrances#the-present-is-lost-for-good`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Atomicity.

A nonzero relation has a tuple in its extension at some word $w$ of markers, or after $wz_n$ for a set of $n$ that belongs to the ultrafilter. In the first case take the relation that holds of that tuple at $w$ and of nothing elsewhere. In the second choose one such tuple at each of these $n$, and take the relation that holds of the chosen tuple at $wz_n$ and of nothing elsewhere. Since the filter is an ultrafilter, each has only itself and zero below it. This holds after every word.

*Address: `reset-columns-with-independent-marker-entrances#one-tuple-in-one-place`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Atoms are self-atoms (type t), Self-atoms are atoms (type t).

The proposition true after $z_n$ for almost all $n$, and at no other words, is an atom, because the filter is an ultrafilter. After $z_n$ it is true at the empty word and after every column, a column that follows a column having no effect. There it can be divided into the proposition true at the empty word only and the proposition true after the columns only. So it is not a self-atom. Next let $m_1$ and $m_2$ be two markers, and take the proposition true at the words $m_1$ and $m_2$ only. It is not an atom. But after either of these words it is true at the empty word only, and so an atom. So it is a self-atom that is not an atom.

*Address: `reset-columns-with-independent-marker-entrances#columns-and-markers-as-self-atoms`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Arithmetic Necessitism.

Count individuals in [[iterated-ultrafilter-fronts]], and propositions in the other models, which have a single individual but infinitely many propositions: for instance, those true exactly at the paths of a given length, or at a given word of letters. In every case every finite number counts some property at the starting point, and the set of these numerals is the extension of an entity, so the numbers there are exactly the standard ones $\mathbf 0,\mathbf 1,\dots$. Consider the property that holds of everything, except that after the first branching step, if it leads to child $i$ (or after the first column, if it is $z_i$), it does not hold of $\mathbf i$. Each numeral necessarily has it, since a single child or column is negligible. By the theorem of Łoś, in the ultrapower to which a first branching leads the class of the sequence $\mathbf 0,\mathbf 1,\dots$ is a number, and it does not have the property. In [[reset-columns-with-independent-marker-entrances]], where there is no ultrapower, the property fails of some number after every first column. So it is not necessary that every number has a property which every number necessarily has.

*Write-up: [iterated-ultrafilter-fronts](iterated-ultrafilter-fronts.html). From the group *Repeated ultrapowers*, shared argument `ultrafilters-on-well-founded-fronts#numerical-diagonal`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 26 November 2026, with the applications to the other models by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Holds Logical Necessity, Boolean Completeness (type t), □Atomicity.

*Logical Necessity.* The words that begin with a given letter form a copy of the set of all words, and the copies for different letters are disjoint. So after its own letter each condition on the constants can be given values that satisfy it, if there are any. *Boolean Completeness.* A proposition is given by one truth value for each word $w$ of letters and, since the filter is an ultrafilter, one more for the columns after $w$. These are independent, so the propositions form the algebra of all subsets of a set. *Atomicity.* If a relation has a tuple in its extension at $w$, the relation that holds of that tuple at $w$ and of nothing elsewhere is an atom that entails it. If it has one at $wz_n$ for almost all $n$, choose one for each of these $n$, and take the relation that holds at $wz_n$ of just the one chosen. The same argument applies at every world.

*Write-up: [ultrafilter-trees-with-grafting](ultrafilter-trees-with-grafting.html). From the group *Repeated ultrapowers*, shared argument `ultrafilters-on-well-founded-fronts#column-tests`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: All tables are admitted, so there is a proposition true at the empty word alone. After a marker, or a word of them, no further moves lead back to the empty word. After a column $z_n$ the entry read is that at $z_n$, a further column changes nothing, and a marker leads to a nonempty word; so the proposition stays false. There is one stage. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: All assignments of extensions to moves are admitted, and the actual extension is the one at the empty word. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

Let $R$ be the entity that the condition gives for the type. At every world that counts for necessity its extension is a transitive, antisymmetric and total relation on the domain there, and the extension of any property there has a least element if it is not empty. This is what $\operatorname{WO}(R)$ says at that world, so $\Box\operatorname{WO}(R)$ is true at the evaluation object. Only one entity's extensions are inspected, and "every world that counts for necessity" is whatever $\Box$ means in the model: every arrow in an action model, almost every arrow where tables are compared by a filter. In a Boolean-valued model $\operatorname{WO}(R)$ has value one at every such world. In an ultraproduct the principle holds because it holds in each factor.

*General argument `arguments/modal-well-ordering-uniform-well-orders`. It requires that For each type there is an entity $R$ at the evaluation object whose extension, at every world that counts for necessity there, is a well-order of the domain of that type at the world: every nonempty extension that a property has there contains a least element. (In a Boolean-valued model, all this has value one.) If the model is an ultraproduct or is obtained by compactness, this is required of each factor. The usual case: a table is admitted that has at every arrow one well-order, chosen outside the model, of the domain at the arrow's target. The model need not be an action model. The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: For each type, the constant table: at every arrow, one fixed well-order of the domain at the arrow's target. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one stage, with one individual. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one stage, with one individual. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: Fix a marker $m$. Take the proposition true at a word when $m$ occurs in it an even number of times, a final column making no difference. After a word $w$ it is true at $w$ or at $wm$ and false at the other; after a word ending in a column $z_n$, following it by $m$ erases the column, and the same applies. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Ultrafilter columns and the canonical numbers, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/reset-columns-with-independent-marker-entrances.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
