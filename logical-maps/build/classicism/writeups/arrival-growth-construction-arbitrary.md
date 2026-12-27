# Free arrival at growing domains [arbitrary signature]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.

## Definition

Each stage has a universe of sets and a size $k$, a positive integer of that universe. All sets mentioned are sets of that universe.

The domains at the stages are defined by recursion on type, for every positive size $y$ at once. An extension at $y$ is any set of tuples from the argument domains at $y$. At size $k$ a relational entity consists of a table, giving an extension at $k$ for each loop of the stage, and one or more [[reduced-returns|germs]] $[f]$, where $f(y)$ is an extension at size $y$. Two functions have the same germ when they agree on a large set of sizes. The extension of an entity is the entry of its table at the identity.

An arrow to a stage of larger size $l$ evaluates the germ at $l$: the image of the entity has the extension $f(l)$ at every loop and keeps the same germ throughout. The size $l$ belongs to every earlier large set, so the choice of $f$ does not matter. Conversely, if two germs differ, some next stage reveals it. A term is evaluated at each loop on the shifted parameters, and its germ at size $y$ is found by evaluating it on the images the parameters would have at size $y$.

The stages just described come after a further object, the *root*. The root has one individual. Its loops are the words of a free monoid. After each word there is an entrance into the growing model [[growing-ordered-stages]], in the version whose individuals are the segments $0,\dots,k-1$ and whose first size is nonstandard. An entity of the root gives, independently for each word, an extension and an entity of that model; a loop shifts these by prefixing a word. For any finitely many conditions to be shown possible at the root, the constants are given witnessing values after different first letters. The model for all conditions at once is obtained by compactness, and so is not itself a structure of this explicit form. Evaluate at the root.

*A member of the group Stages of growing finite size, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Witnessed Possibility, □Potential Infinity (type e). Fails Infinity Schema (type e).

For each finite list of demands, use distinct first letters for the root assignments, assigning all relational names in each tuple on the corresponding branch. The singleton at the root handles all individual names. Apply compactness.

*Write-up: [arrival-growth](arrival-growth.html). Address: `arrival-growth-construction-arbitrary#root-witnesses`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: At the root an entity gives an extension and an entity of the growing model independently for each word. So there is a proposition true at the empty word alone, with every part in the growing model empty; a nonempty word cannot be continued to the empty one, and nothing returns from the growing model. In that model, whose loops compose by maximum, the proposition true at loop $0$ alone with empty germ is false for good after any move. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: The root gives an arbitrary extension at each word, and the growing model has all sets of tuples of its universe as extensions. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: The root has one individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

Let $R$ be the entity that the condition gives for the type. At every world that counts for necessity its extension is a transitive, antisymmetric and total relation on the domain there, and the extension of any property there has a least element if it is not empty. This is what $\operatorname{WO}(R)$ says at that world, so $\Box\operatorname{WO}(R)$ is true at the evaluation object. Only one entity's extensions are inspected, and "every world that counts for necessity" is whatever $\Box$ means in the model: every arrow in an action model, almost every arrow where tables are compared by a filter. In a Boolean-valued model $\operatorname{WO}(R)$ has value one at every such world. In an ultraproduct the principle holds because it holds in each factor.

*General argument `arguments/modal-well-ordering-uniform-well-orders`. It requires that For each type there is an entity $R$ at the evaluation object whose extension, at every world that counts for necessity there, is a well-order of the domain of that type at the world: every nonempty extension that a property has there contains a least element. (In a Boolean-valued model, all this has value one.) If the model is an ultraproduct or is obtained by compactness, this is required of each factor. The usual case: a table is admitted that has at every arrow one well-order, chosen outside the model, of the domain at the arrow's target. The model need not be an action model. The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: For each type, the constant table: at every arrow, one fixed well-order of the domain at the arrow's target. The entity of the growing model is the one with a well-order of the domain at every size. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Arithmetic Necessitism.

The property of being a number is defined by a closed term, so it is the same property at every object. At $V$ every present number necessarily has the property $X$ given by the condition. But after a further move something is a number and lacks $X$, so being a number does not entail $X$ at $V$, and is not weakly inextensible there. A rigid property is weakly inextensible at every object that can be reached. So the numbers of type $\sigma$ do not form a rigid property, although the hypothesis of Arithmetic Necessitism holds for $\sigma$.

In the models to which this applies, the property is found by omission. After a move with index $n$ (an entrance, or an increase to size $n$) it holds of everything except the number $n$. Any number present at $V$ is then omitted at one index at most, and so necessarily has the property. But the move that is given by the ultrafilter leads to a number that is not the image of any number at $V$, the class of the sequence $0,1,2,\dots$, and this is omitted.

*General argument `arguments/new-numbers-arithmetic-necessitism`. It requires that For some type $\sigma$ it is necessary that zero is not a successor and that successor is injective on the numbers of type $\sigma$. At some object $V$ that can be reached from the evaluation object some property necessarily holds of every number of that type at $V$, but after some further move there is a number of which it does not hold. Here: $V$ is the first stage of the growing model that the root enters. Take individuals to be counted. The size $k$ of a stage counts all its individuals, every number of a stage counts a property at the next one, and different numbers stay different at almost all sizes, so the condition on zero and successor is necessary. Let $X$ have a full table at the present size and, at each size $y$, omit the number $y$. A number present at $V$ is smaller than the size of the next stage, so it is never omitted; but the size of the next stage is a number there and is omitted. At the root, and after its loops, every set is an extension, so the numbers are the ordinary numerals. They are different there because they are different at the stages, so the condition on zero and successor holds at the root too. The version for an arbitrary signature is obtained by compactness, which preserves closed formulas without constants. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Atomicity.

An order of the first kind is atomic: if $y$ belongs to a member $X$ of the family, the least set $A$ of the family containing $y$ is included in $X$, and a nonempty member $Z\subset A$ would leave either $Z$ or $A\setminus Z$ as a smaller set of the family containing $y$. Being atomic is a first-order condition on an order with a least element, so ultraproducts of atomic orders are atomic. A product of atomic orders with least elements is atomic: below an element that is not the least, take an atom below one of its coordinates and the least element in all the others. So the domain of each relational type at every reachable object is atomic.

*General argument `arguments/powerset-coordinates-atomic-everywhere`. It requires that At every reachable object the domain of each relational type, ordered by entailment, is a product of orders of the following kinds, or is isomorphic to one: a family of sets, ordered by inclusion and closed under differences, each member of whose members belongs to a least set of the family (as with all subsets of a set, or those invariant under a group); and an ultraproduct of such orders. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: At the root a relational entity gives to each word, independently, an arbitrary extension and an entity of the growing model. An entity there is an arbitrary extension, in the universe of its stage, for each loop, with a germ of such extensions. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □McKinsey.

Let $p$ be a proposition of any object that can be reached, and suppose $\Box\Diamond p$ there. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$. Hence McKinsey holds at every world, and is necessary.

*General argument `arguments/propositions-settle-necessary-mckinsey`. It requires that For each object that can be reached, the evaluation object included, and each proposition there, some world seen from that object is one at which the proposition is necessary or impossible. This is so if every world sees some world that sees only itself (at an [[terminals|extensionalist sink]], for instance), the same or different ones. A sink with loops is not enough. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: From every world one can enter the growing model and move to a later stage there. After that a proposition has the same truth value, that of its germ, whatever the loop and the stage. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: There is exactly one individual; in the growing model there are always more. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Take the proposition true at the words of even length at the root and false in the growing model. One more letter makes it false and makes the truth that there had been no more letters than there were impossible; another makes it true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails BF (type t).

Let $F$ be the property. Then $\Box Fx$ is true for every proposition $x$ of the evaluation object, but at some world seen $\forall x\,Fx$ is false. So $\forall x\,\Box Fx\land\neg\Box\forall x\,Fx$, against the Barcan Formula for propositions. The arguments barcan-t-transport and full-nonepic-barcan are cases of this.

*General argument `arguments/untransported-proposition-barcan`. It requires that Some property of propositions at the evaluation object holds, at every world seen, of the images there of all the propositions of the evaluation object; and at some world seen it does not hold of every proposition of the object there. (The model need not be an action model.) Here: After entering the growing model at the empty word and moving to a later stage, the property of having the same truth value at every loop. The transport of a proposition always has it; a proposition with different values at two loops lacks it. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A free arrival at growing domains, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/arrival-growth.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
