# An exit that cannot distinguish the members of a pair [one exchange]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Persistent Comprehension.** Every relation, including a proposition, is coextensive with a persistent one.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Atoms are self-atoms.** At each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **¬ Atoms are strong atoms.** At each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.

## Definition

Add an isolated [[roots-and-entrances|root]] $R$ with two exits. The first leads to the evaluation point of [[coalesced-pinned-interpretations-root]]; the individuals at $R$ are those of that model and are carried to themselves. The second leads to an [[terminals|extensionalist sink]] with three individuals $\ast,a,b$ and full domains over them; every individual at $R$ is sent to $\ast$.

An entity of relational type at $R$ consists of an arbitrary extension at the identity, an arbitrary entity of the type at the first exit, and an entity of the type at the sink that is unchanged when $a$ and $b$ are exchanged.

The evaluation point is the identity arrow of $R$. At the first exit the constants of Σ have the denotations they have in that model, and individual constants are interpreted accordingly at $R$. The extension of each relational constant at the identity and at the sink is the universal one.

*A member of the group Later objects seen only up to symmetry, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails Atoms are self-atoms, Atoms are strong atoms.

The only occupied row contains a pair. Every admissible part has a symmetry interchanging the pair and fixing the row. At the exit the row can be split.

*Write-up: [indistinguishable-pairs-at-an-exit](indistinguishable-pairs-at-an-exit.html). Address: `indistinguishable-pairs-at-an-exit-construction-exchange#pair`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds BF (type t), Possibility+ (signature Σ).

Every scalar lifts. At the unrestricted exit the individual assignments and all name interpretations still witness each required possibility.

*Write-up: [indistinguishable-pairs-at-an-exit](indistinguishable-pairs-at-an-exit.html). Address: `indistinguishable-pairs-at-an-exit-construction-exchange#exchange`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails □Potential Infinity (type e).

Let $v$ and $n$ be as the condition says. By the argument boundedly-many-individuals, with $v$ in place of the evaluation object, Potential Infinity (type $e$) fails at the identity arrow of $v$: the numeral $\operatorname{Suc}^{n+1}_e\mathbf 0_e$ is a finite cardinality there and holds of no property at the identity arrow of any object reachable from $v$. A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which Potential Infinity fails, and its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-individuals-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ individuals. Here: The sink has three individuals and sees only itself. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The sink sees only itself, so it has two propositions. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: An entity at $R$ has an arbitrary extension at the identity. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The proposition that one is at the sink, and the proposition that one is at the first exit or somewhere reached from it. Each is constant at the sink, so unchanged by the exchange there. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: The arrow to the sink. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The proposition that one is at the sink, and the proposition that one is at the first exit or somewhere reached from it. Each is constant at the sink, so unchanged by the exchange there. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □Axiom of Infinity (type e).

At the identity arrow of a reachable object $v$ with $n$ individuals there are not $n+1$ individuals any two of which are distinct, distinctness implying literal distinctness, identity being reflexive. So the Infinity schema at type $e$ fails there, and with it the Axiom of Infinity at type $e$, which implies it in C (axiom-of-infinity-e-implies-infinity-e). A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which the Axiom fails, and its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-individuals-somewhere`. It requires that Some object reachable from the evaluation point has finitely many individuals. Here: The sink has three individuals and sees only itself. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: The sink sees only itself, so it has two propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails ND (type t), Plenitude.

Let $h$ be an arrow other than the identity, and $p$ the proposition true at the identity only. Then $p\ne\bot$, but $h$ carries both to $\bot$. So Distinctness is Necessary (type t) fails. Plenitude fails for the relation $U$, of type $ttt$, whose actual extension relates $p$ to $\top$ and every other proposition to $\bot$; the condition provides it, and it is functional. An operation $X$ of type $tt$ with $Xp=\top$ and $X\bot=\bot$ would give, applying its transport along $h$ to $\bot$, both $\top$ and $\bot$, which are distinct at the target of $h$.

*General argument `arguments/isolated-free-root-nonidentity`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: There are no arrows back to the root, whose only loop is its identity. An entity at $R$ is an arbitrary extension together with entities at the exits, on which there are at most conditions of symmetry, which the bottom element satisfies. It requires that Some arrow out of the evaluation object is not its identity. Here: There is an arrow to another object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, Vanishing Actuality, Truths are ND-necessary, Inextensible Comprehension, Persistent Comprehension, Transversal.

By the first part of the condition, the transport of $E^\circ$ along any arrow $h$ other than the identity has an empty extension at every arrow, so it is the bottom element; for the extension of $h\cdot E^\circ$ at $k$ is that of $E^\circ$ at $k\circ h$, which is not the identity. Let $p$ be the proposition true at the identity only.

*Strong Actuality, Vanishing Actuality.* $p$ is true, and it entails every truth. After any other arrow it is bottom, so there it entails everything, and $\Diamond p\to p$ holds. So necessarily $p$ entails every proposition or its negation, and necessarily it is true if possible.

*Truths are ND-necessary.* If $q$ is true, then $\Box(\Diamond p\to q)$, since $\Diamond p$ is true at the identity only; and $p$ is true.

*Inextensible and Persistent Comprehension.* Let $X$ have actual extension $E$. $E^\circ$ is coextensive with $X$. It is inextensible: if $Y$ is necessarily true of each member of $E$, then $E^\circ\le Y$, since the extension of $E^\circ$ is empty except at the identity; and after any other arrow $E^\circ$ is bottom. The complement of $D^\circ$, where $D$ is the complement of $E$, is also coextensive with $X$; it is true of everything after every other arrow, so it is persistent.

*Transversal.* Let $\mathcal F$ be the set of all $E^\circ$ for $E$ a set of entities of type $\sigma$. By the condition some property, $\mathcal F^\circ$, has $\mathcal F$ as its actual extension. Any property with actual extension $E$ is coextensive with $E^\circ$ and with no other member of $\mathcal F$.

*General argument `arguments/isolated-free-root`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: There are no arrows back to the root, whose only loop is its identity. An entity at $R$ is an arbitrary extension together with entities at the exits, on which there are at most conditions of symmetry, which the bottom element satisfies. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Truths are ND-necessary, Vanishing Actuality.

Let $a$ be the proposition of the condition. It is true and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: The proposition true only at the identity arrow of $R$ is in the domain, and no arrow leads back to $R$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr; clause for Vanishing Actuality, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Clause for Vanishing Actuality added, and the proof stated so as to give both. The Lean proof covers only the first clause.


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Indistinguishable pairs at an exit, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/indistinguishable-pairs-at-an-exit.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
