# Free-word loops with stationary ultrapower germs

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.

## Definition

There is one individual. The loops of each object are the words of a free monoid with infinitely many letters. At a relational type an entity assigns to each word an extension and a [[reduced-returns|germ]]: the class of a sequence of extensions modulo a free ultrafilter on the natural numbers. The extension of the entity is its entry at the empty word, and the loop for a word $w$ replaces the entry at $v$ by the entry at $wv$. After each word $w$ there is also an arrow into the ultrapower of the whole construction. It takes the germ at $w$, reads it as an extension there, and gives every word that same extension and that same germ. The constants are given values satisfying the required conditions after different first letters. Evaluate at the empty word.

Put differently, there are letters $a$ and columns $z_n$, and an entity assigns an extension to every word, subject to $z_nz_m=z_m$ and $z_na=z_n$: a letter after a column has no effect, and only the last column counts. The germ at $w$ is that of the extensions at $wz_0,wz_1,\dots$. In [[reset-columns-with-independent-marker-entrances]] the equations are $z_nz_m=z_n$ and $z_na=a$, and the tables of the entities at the starting point are the same.

*A member of the group Repeated ultrapowers, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Logical Necessity, □Countable Boolean Completeness (type t), □Atomicity.

Words beginning with different letters are independent, so all the witnesses that Logical Necessity requires can be put after different letters. A proposition is given by independent truth values at the words and at their germs, which gives the completeness and atomicity of the algebras of propositions.

*Write-up: [a-compressed-terminal-ultrapower](a-compressed-terminal-ultrapower.html). Address: `free-word-loops-with-stationary-ultrapower-germs#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Boolean Completeness (type t).

A proposition consists of a truth value and a germ of truth values for each word. Since germs are compared by an ultrafilter, each of them amounts to one more truth value. So the propositions form the algebra of all subsets of two copies of the set of words, in the sense of the object at which one is. Every family that is the extension of a property of propositions belongs to that object's universe of sets, and so has a least upper bound.

*Write-up: [a-compressed-terminal-ultrapower](a-compressed-terminal-ultrapower.html). Address: `free-word-loops-with-stationary-ultrapower-germs#independent-truth-values-at-words`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Arithmetic Necessitism.

Count individuals in [[iterated-ultrafilter-fronts]], and propositions in the other models, which have a single individual but infinitely many propositions: for instance, those true exactly at the paths of a given length, or at a given word of letters. In every case every finite number counts some property at the starting point, and the set of these numerals is the extension of an entity, so the numbers there are exactly the standard ones $\mathbf 0,\mathbf 1,\dots$. Consider the property that holds of everything, except that after the first branching step, if it leads to child $i$ (or after the first column, if it is $z_i$), it does not hold of $\mathbf i$. Each numeral necessarily has it, since a single child or column is negligible. By the theorem of Łoś, in the ultrapower to which a first branching leads the class of the sequence $\mathbf 0,\mathbf 1,\dots$ is a number, and it does not have the property. In [[reset-columns-with-independent-marker-entrances]], where there is no ultrapower, the property fails of some number after every first column. So it is not necessary that every number has a property which every number necessarily has.

*Write-up: [iterated-ultrafilter-fronts](iterated-ultrafilter-fronts.html). From the group *Repeated ultrapowers*, shared argument `ultrafilters-on-well-founded-fronts#numerical-diagonal`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 26 November 2026, with the applications to the other models by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Holds Logical Necessity, Boolean Completeness (type t), □Atomicity.

*Logical Necessity.* The words that begin with a given letter form a copy of the set of all words, and the copies for different letters are disjoint. So after its own letter each condition on the constants can be given values that satisfy it, if there are any. *Boolean Completeness.* A proposition is given by one truth value for each word $w$ of letters and, since the filter is an ultrafilter, one more for the columns after $w$. These are independent, so the propositions form the algebra of all subsets of a set. *Atomicity.* If a relation has a tuple in its extension at $w$, the relation that holds of that tuple at $w$ and of nothing elsewhere is an atom that entails it. If it has one at $wz_n$ for almost all $n$, choose one for each of these $n$, and take the relation that holds at $wz_n$ of just the one chosen. The same argument applies at every world.

*Write-up: [ultrafilter-trees-with-grafting](ultrafilter-trees-with-grafting.html). From the group *Repeated ultrapowers*, shared argument `ultrafilters-on-well-founded-fronts#column-tests`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.*

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: At every object take the proposition with extension true at the empty word alone and with every germ empty. After a nonempty word it is false for good, and at an arrow into the ultrapower it becomes empty. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: The entries at the words are arbitrary sets of tuples, in the sense of the universe reached. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

Let $R$ be the entity that the condition gives for the type. At every world that counts for necessity its extension is a transitive, antisymmetric and total relation on the domain there, and the extension of any property there has a least element if it is not empty. This is what $\operatorname{WO}(R)$ says at that world, so $\Box\operatorname{WO}(R)$ is true at the evaluation object. Only one entity's extensions are inspected, and "every world that counts for necessity" is whatever $\Box$ means in the model: every arrow in an action model, almost every arrow where tables are compared by a filter. In a Boolean-valued model $\operatorname{WO}(R)$ has value one at every such world. In an ultraproduct the principle holds because it holds in each factor.

*General argument `arguments/modal-well-ordering-uniform-well-orders`. It requires that For each type there is an entity $R$ at the evaluation object whose extension, at every world that counts for necessity there, is a well-order of the domain of that type at the world: every nonempty extension that a property has there contains a least element. (In a Boolean-valued model, all this has value one.) If the model is an ultraproduct or is obtained by compactness, this is required of each factor. The usual case: a table is admitted that has at every arrow one well-order, chosen outside the model, of the domain at the arrow's target. The model need not be an action model. The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: For each type, the constant table: at every arrow, one fixed well-order of the domain at the arrow's target. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □McKinsey.

Let $p$ be a proposition of any object that can be reached, and suppose $\Box\Diamond p$ there. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$. Hence McKinsey holds at every world, and is necessary.

*General argument `arguments/propositions-settle-necessary-mckinsey`. It requires that For each object that can be reached, the evaluation object included, and each proposition there, some world seen from that object is one at which the proposition is necessary or impossible. This is so if every world sees some world that sees only itself (at an [[terminals|extensionalist sink]], for instance), the same or different ones. A sink with loops is not enough. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: After an arrow into the ultrapower a proposition has the same extension and the same germ at every word, and that germ gives the same truth value again at almost every index. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Take the proposition true at the words of even length and false after every arrow into the ultrapower. One more letter makes it false and makes the truth that there had been no more letters than there were impossible; another makes it true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails BF (type t).

Let $F$ be the property. Then $\Box Fx$ is true for every proposition $x$ of the evaluation object, but at some world seen $\forall x\,Fx$ is false. So $\forall x\,\Box Fx\land\neg\Box\forall x\,Fx$, against the Barcan Formula for propositions. The arguments barcan-t-transport and full-nonepic-barcan are cases of this.

*General argument `arguments/untransported-proposition-barcan`. It requires that Some property of propositions at the evaluation object holds, at every world seen, of the images there of all the propositions of the evaluation object; and at some world seen it does not hold of every proposition of the object there. (The model need not be an action model.) Here: After the arrow into the ultrapower at the empty word, the property of having the same truth value after every word. The transport of a proposition always has it; a proposition with different values at two words lacks it. Extensions are arbitrary, so the property is in the domain, holding of everything at the other worlds. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Ultrapower countermodels for Arithmetic Necessitism, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/free-word-loops-with-stationary-ultrapower-germs.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
