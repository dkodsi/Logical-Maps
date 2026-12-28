# Recurrent Boolean profiles with alternating collapses [changing analysis with signature B]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, review of the original singleton version, 25 December 2026.</p>

## Package

- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **BF (relational types).** The Barcan Formula at every relational type, that is, at every type other than e.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Rigid Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a rigid one.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.

## Definition

The tree and the forcings are those of the previous setting. Every name is interpreted by the relation that has value zero everywhere (or its copy at type $e$), so its interpretation is the same on every cone. The ultrafilter used for evaluation decides finite lists of closed sentences of the whole signature on incomparable cones, which gives Signature B in place of Possibly Witnessed Possibility.

*A member of the group A ground and its forcing extension, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Boolean Completeness, □Countable Boolean Completeness, BF (relational types), BF, □Rigid Comprehension. Fails Non-contingency of the Continuum Hypothesis.

Complete embeddings and onto restrictions give joins, Barcan and rigid direct images on every cone. Both base sorts have enough distinct profiles for real structures. Opposite CH verdicts occur beyond every node.

*Write-up: [recurrent-boolean-profiles-with-constant-analytical-theory](recurrent-boolean-profiles-with-constant-analytical-theory.html). Address: `recurrent-boolean-profiles-with-constant-analytical-theory-construction-fixed-names#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, combining two GPT-6.3 Astra constructions, 2026-12-25.*

### Fails Necessity of Analysis.

After each collapse a single real $x$ codes the entire finite generic, so every real belongs to $L[x]$. At the intervening Cohen stages a fresh coordinate escapes any proposed code.

*Write-up: [recurrent-boolean-profiles-with-constant-analytical-theory](recurrent-boolean-profiles-with-constant-analytical-theory.html). Address: `recurrent-boolean-profiles-with-constant-analytical-theory-construction-fixed-names#single-real`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds B for sentences of Σ.

Zero profiles are preserved by restriction. The finite decisions for B therefore apply to lists of closed signature sentences.

*Write-up: [recurrent-boolean-profiles-with-constant-analytical-theory](recurrent-boolean-profiles-with-constant-analytical-theory.html). Address: `recurrent-boolean-profiles-with-constant-analytical-theory-construction-fixed-names#zero-profiles`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Axiom of Infinity (type e), □Axiom of Infinity (type t), □Well-Ordering.

At a node $v$ consider the entities of a type in the extension by the forcing of $v$, two of them being the same if their identity has a value in the generic filter. Every relation on them in that extension is given by a function to $\mathbb B_v$, which with the value zero at later nodes is admitted. So there is a relation well-ordering them, and one holding of just the properties with finite extension; and there are infinitely many propositions, and individuals, at every node, since those with value one at just one of the stationary children are pairwise distinct. All this has value one at every node, so is necessary.

*Address: `recurrent-boolean-profiles-with-constant-analytical-theory-construction-fixed-names#every-relation-of-the-extension`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: A proposition assigns an element of the algebra to each node, independently. At a node take the one with value $1$ there and $0$ at every node above. It entails every truth, in the Boolean sense, and once false it stays false, since nothing leads down the tree. The principle therefore has value $1$ at every node, whatever ultrafilter is used for evaluation. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: At each node every function from tuples of entities to $\mathbb B_v$ that respects identity is an extension, so the extensions are the sets of tuples of the Boolean-valued universe at $v$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The propositions $\Box p$ and $\Box\neg p$, for the following proposition $p$. The ultrafilter is concentrated on incomparable nodes; above each of these let the proposition have the value one if the first step was to a stationary node, and zero if it was to an advancing one. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Take $p$ to have the value one at the nodes an even number of steps up the tree and zero at the others, or the opposite, whichever is true. The proposition with the value one at a node, and zero above it, is lost for good at the next node, where $p$ has the value zero, and one more step makes $p$ true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Recurrent Boolean profiles with constant analytical theory, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A recurrent forcing tree with witnessed possibilities, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Reusing the analysis models, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/recurrent-boolean-profiles-with-constant-analytical-theory.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
