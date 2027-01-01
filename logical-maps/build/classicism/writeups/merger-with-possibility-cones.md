# Cantor entrances to possibility cones

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the stated verdicts, 25 December 2026.</p>

## Package

- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **Atoms are self-atoms.** At each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **¬ Atoms are strong atoms (type t).** Every atom is a strong atom.
- **¬ Strong Atomicity (type t).** Every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.

## Definition

Start from the finite diagram $U\to L\rightrightarrows V$, with an arrow $d$ from $U$ to $L$ and two arrows $a,b$ from $L$ to $V$ such that $ad=bd$. There are infinitely many individuals at $U$ and one at each of $L$ and $V$, and the extensions of an entity at the arrows of this diagram are unrestricted. For each instance of Possibility+ that has to be made true, by a formula and individuals of $U$, take a tree of Henkin models built from closed terms, whose first world makes the formula true of those individuals. The object $U$ has an entrance to a copy of each tree for every point of Cantor space, and the transports of an entity at $U$ along the entrances to copies of the same tree must be a locally constant function on Cantor space. At $U$ distinct individual constants denote distinct individuals; a relational constant is universal at the arrows of the diagram and has its Henkin interpretation in each tree. Evaluate at $U$.

*A member of the group Locally constant families, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibility+ (signature Σ).

Choose a cone realizing each consistent instance with the requested individual assignment. The cone sections are locally constant on Cantor space and the additional factors have no atoms.

*Write-up: [mergers-and-cantor-entrances](mergers-and-cantor-entrances.html). Address: `merger-with-possibility-cones#common`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Holds Atoms are self-atoms. Fails Atoms are strong atoms (type t).

The cones realize all the required possibilities without adding atoms. Singletons on finite arrows satisfy selfhood, but one scalar singleton splits along the merger.

*Write-up: [mergers-and-cantor-entrances](mergers-and-cantor-entrances.html). Address: `merger-with-possibility-cones#merger`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Fails Atoms are strong atoms (type t), Strong Atomicity (type t).

Let $p$, $h$, $j$, $j'$ be as given, and let $q$ be the proposition at the target of $h$ that contains $j$ and not $j'$. After $h$ the transport of $p$ is true at $j$ and at $j'$, so it entails neither $q$ nor $\neg q$. A strong atom necessarily entails every proposition or its negation. So the atom $p$ is not a strong atom. Nothing but $p$ itself and the bottom proposition entails $p$, so no strong atom entails it.

*General argument `arguments/atom-divided-after-an-arrow`. It requires that At the evaluation object some atom $p$ among the propositions has the following property. For some arrow $h$ and arrows $j,j'$ out of the target of $h$, both $j\circ h$ and $j'\circ h$ are in $p$, while some proposition at the target of $h$ contains $j$ and not $j'$. (So it is when an arrow $k=j\circ h=j'\circ h$, with $j\ne j'$, makes up a proposition by itself.) Here: The arrow $k=ad=bd$ through the merger makes up a proposition by itself at $U$, where the model is evaluated, and at $L$ some proposition contains $a$ and not $b$. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: The extensions of an entity at the arrows of the diagram, the identity of $U$ among them, are unrestricted. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: Fix one of the trees. Let $p_n$ become the top proposition along the entrances to copies of this tree whose sequence begins with exactly $2n$ zeros, and be false elsewhere. If $z$ is entailed by every $p_n$, its transports along these entrances depend on finitely many digits, say the first $m$, so $z$ becomes top along all of them whose sequence begins with $m$ zeros. Let $r$ become top along those whose sequence begins with exactly $2m+1$ zeros, and be false elsewhere. Any set of tuples may be the actual extension of an admitted entity here, so the property and the pairing with numerals are in the domain. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: The arrow from $U$ to the sink $V$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: True beyond the entrances with index in a clopen set; the same with its complement. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Truths are ND-necessary, Vanishing Actuality.

Let $a$ be the proposition of the condition. It is true and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: $\{1_U\}$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr; clause for Vanishing Actuality, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Clause for Vanishing Actuality added, and the proof stated so as to give both. The Lean proof covers only the first clause.


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Self-atoms without strength under maximalism and persistent comprehension, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/merger-with-possibility-cones.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
