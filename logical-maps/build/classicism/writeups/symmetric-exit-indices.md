# A fan with symmetric exit indices

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Self-atoms are strong atoms (type t).** Every self-atom is a strong atom.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.

## Definition

Each object has one individual. The object $T$ is an [[terminals|extensionalist sink]] with the full hierarchy over it; the object $S$ has a family of arrows to $T$; the root $R$ has entrances to $S$. An entity of relational type is given by an extension at each arrow out, and transport is precomposition. At $S$ the actual extension is arbitrary, and the extensions at the arrows to $T$ are the same for all but finitely many arrows. Evaluate at $R$.

The arrows $S\to T$ are $t_n$, $n\in\mathbb N$, there is one entrance $i:R\to S$, and the only loops are identities. An entity at $R$ is an actual extension together with a whole value at $S$. Permutations of $\mathbb N$ act on it by permuting the arrows $t_n$, and hence the tuples in its extensions. It is admitted when it is fixed by every permutation that fixes pointwise some finite set, its [[pins-and-supports|support]]. So, unlike at $S$, not every actual extension is available at $R$. Relational constants of Σ denote top, individual constants the one individual.

*A member of the group Fans with a limit arrow, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Strong Atomicity (type t), Rigid Comprehension. Fails □Countable Boolean Completeness (type t).

The construction verifies □Strong Atomicity (type t), Rigid Comprehension. It refutes □Countable Boolean Completeness (type t).

*Write-up: [ordered-erasures-over-a-fan](ordered-erasures-over-a-fan.html). Address: `symmetric-exit-indices#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Axiom of Infinity (type t).

Work at $R$. The numerals $\mathbf 0_t,\operatorname{Suc}_t\mathbf 0_t,\ldots$ are denoted by closed pure terms, so every permutation of the indices fixes them. So there is an entity in the domain that holds, at the identity, of exactly these numerals, and of nothing at other arrows. It holds of $\mathbf 0_t$ and is closed under successor, so every finite cardinality at $R$ is one of them. By induction the $n$th holds only of properties with exactly $n$ instances. But there are infinitely many propositions at $R$, one true just at $t_n\circ i$ for each $n$. So no finite cardinality holds of the universal property of propositions.

*Address: `symmetric-exit-indices#standard-numerals`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Analytic Necessitism.

The instance at type $tt$ fails. At $S$ there are infinitely many propositions, and every set of them is the actual extension of a property of propositions, so the sets of natural numbers inject into the entities of type $tt$ there. Every actual extension is available at $S$, so there is a real number structure at type $tt$ at $S$. It is therefore possible at $R$ that there is one. But at $T$ the type $tt$ has finitely many entities, while a real number structure has infinitely many numbers. So nothing at $R$ is necessarily a real number structure at this type.

*Address: `symmetric-exit-indices#finite-sink-analysis`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: At each object take the proposition true at the identity alone. At $R$ it is fixed by every permutation of the indices. The only loops are identities, and nothing leads back. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The object $T$ has two propositions and sees only itself. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails □Countable Boolean Completeness (type t).

At the object given by the condition, Countable Boolean Completeness fails at type $t$, so it is not necessary there or at the evaluation point. Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join-somewhere`. It requires that At some object reachable from the evaluation point there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. In a model that compares tables along a filter or trees, a reachable object is the target of some entrance in every set of entrances belonging to the filter. Here: At $S$ let $p_n$ be true only at the arrow to $T$ numbered $2n$. An admitted entity there has the same extension at all but finitely many arrows to $T$, so a proposition entailed by every $p_n$ is true at the arrow numbered $2m+1$ for some $m$; let $r$ be true there only. At $S$ the actual extension is arbitrary. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The propositions true just at $t_0\circ i$ and just at $t_1\circ i$; nothing but the arrow itself comes after either. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: Every object has an arrow to $T$, whose only loop is its identity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □McKinsey, McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary, and in particular true.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: Every object has an arrow to $T$, whose only loop is its identity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds Rigid Comprehension.

Given a relation with actual extension $E$, let $Y$ be the relation whose extension at each arrow $k$ is $k\cdot E$. The two are coextensive. For any arrow $h$, the transport $h\cdot Y$ has extension $h\cdot E$ at the identity and $k\cdot(h\cdot E)$ at $k$. So whatever $h\cdot Y$ holds of it holds of necessarily; and a relation that necessarily holds of the members of $h\cdot E$ has all of $k\cdot(h\cdot E)$ in its extension at each $k$, and so is entailed by $h\cdot Y$. So $h\cdot Y$ is weakly rigid for every $h$, and $Y$ is rigid.

*General argument `arguments/direct-images`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). For every relation in the domain at the evaluation object, with actual extension $E$, the intension whose extension at each arrow $k$ is $k\cdot E$, the set of transports along $k$ of the members of $E$, is in the domain. Here: Let the actual extension $E$ of a relation at $R$ have support $A$. The intension whose extensions are the transports of $E$ has support $A$ too. Its part at $S$ is admitted there: any two indices $m,n\notin A$ are exchanged by a permutation that fixes $A$ pointwise and so preserves $E$, and this carries the transports of $E$ along $t_m\circ i$ to those along $t_n\circ i$. Since entities at $T$ are not moved by permutations, the two sets are the same. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The propositions true just at $t_0\circ i$ and just at $t_1\circ i$; nothing but the arrow itself comes after either. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At $S$, the propositions true just at one arrow to $T$, for two such arrows of finite index. Nothing but the arrow itself comes after an arrow to $T$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Tame Rigidity.

Let $F$ be weakly rigid with actual extension $E$. By weak persistence $h\cdot E$ is included in the extension of $F$ at $h$, for every arrow $h$ out of the object. If that extension had a further member $\bar y$, the relation given by the condition would necessarily hold of every member of $E$ without being entailed by $F$, against weak inextensibility. So the extension of $F$ at every $h$ is exactly $h\cdot E$. Now take any arrow $h$. The extension of the transport $h\cdot F$ at an arrow $k$ is the extension of $F$ at $k\circ h$, which is $k\cdot(h\cdot E)$, the set of transports along $k$ of the members of the extension of $h\cdot F$ at the identity. So whatever $h\cdot F$ holds of at the identity it holds of necessarily; and a relation that necessarily holds of all the members of $h\cdot E$ has all of $k\cdot(h\cdot E)$ in its extension at $k$, and so is entailed by $h\cdot F$. Thus $h\cdot F$ is weakly rigid for every $h$, which is to say that $F$ is [[rigidity-predicates|rigid]]. The condition holds at every object reachable from the evaluation point, so Tame Rigidity holds at each of them, and is necessary.

*General argument `arguments/exact-image-tests-everywhere`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). At every object reachable from the evaluation point: for every relation $F$ in the domain there, with actual extension $E$, every arrow $h$ out of that object and every tuple $\bar y$ at the target of $h$ that is not in $h\cdot E$, some relation in the domain has every member of $k\cdot E$ in its extension at each arrow $k$ and does not have $\bar y$ in its extension at $h$. Here $k\cdot E$ is the set of transports along $k$ of the members of $E$. Here: At $R$ let $A$ be a finite support of $F$, and so of $E$. At the identity or at $i$, leave out the images of $\bar y$ under all permutations that fix $A$ pointwise: none of them is in the transport of $E$, which these permutations preserve, and what is left has support $A$. At $t_j\circ i$ leave out just $\bar y$; this has support $\{j\}$. At $S$ a single tuple can be left out at a single arrow, only finitely many of the $t_n$ being affected. At $T$ the only arrow is the identity and every extension is allowed. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: $R$ has at least three propositions, and $T$, which sees only itself, has two. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: The object $T$ has only its identity as a loop, so it has two propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Actuality.

At the evaluation object, and at the target $V$ of any arrow out of it, the proposition $\{1_V\}$ is in the domain. It is true, and every proposition true at $1_V$ contains $1_V$, so it entails every truth. So Actuality holds at every such object, and is necessary.

*General argument `arguments/identity-singletons-actuality`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: The proposition true just at the identity is admitted at each object: it is false at all the other arrows, and permuting indices does not affect it. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Self-atoms are atoms (type t), Self-atoms are strong atoms (type t).

Let $p$ be true at exactly $k$ and $k'$. It is a possible proposition. At $k$ it becomes the proposition true at the arrows $m$ with $m\circ k\in\{k,k'\}$, that is, at the identity alone; this is an atom there. Likewise at $k'$. So wherever $p$ is true it is an atom, and $p$ is a self-atom. But $\{k\}$ entails $p$, is not the bottom proposition and is not entailed by $p$. So $p$ is not an atom, and so not a strong atom, since it entails neither $\{k\}$ nor its negation.

*General argument `arguments/isolated-incomparable-arrows`. It requires that Out of the evaluation object there are two distinct arrows $k$ and $k'$, neither of the form $m\circ k'$ or $m\circ k$ respectively, such that $m\circ k=k$ and $m\circ k'=k'$ each hold only when $m$ is the identity; $\{k\}$ and $\{k'\}$ are in the domain of propositions. So it is when there are exits to two extensionalist [[terminals|sinks]] at which extensions may be chosen separately. In a model that compares tables along a filter or trees, $k$ and $k'$ are arrows that act on entities, and the condition is that at the target of each the proposition true at exactly $k$ and $k'$ becomes the proposition true at the identity alone. Here: Take the arrows $t_0\circ i$ and $t_1\circ i$ to the sink $T$; a proposition true at one of them only is supported by one or two indices. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Grz.

Let $p$ be a proposition true at the evaluation point, and $x$ a maximal member of the set of worlds where $p$ holds. If a world $y$ after $x$ had $\neg p$ and a world $z$ after $y$ had $p$, then $z$ would be after $x$ and in the set, so $z=x$ by maximality; then $x$ and $y$ are each after the other, so $y=x$ by antisymmetry, against $\neg p$ at $y$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$, and Grz holds. Grz is valid on such a frame, so no fullness is needed: it holds whatever propositions the domain contains. Maximal members are taken outright, so no choice is used.

*General argument `arguments/maximal-partial-order-grz`. It requires that The arrows out of the evaluation object, each seeing its later arrows $m\circ h$, form a partial order in which every nonempty set of arrows has a maximal member: no two distinct arrows are each later than the other, and every nonempty set contains an arrow after which no other member of the set comes. Here: There are no loops but identities and no arrow back to an earlier object, and at most three arrows, each properly later than the one before, follow one another. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Grz.

The argument maximal-partial-order-grz at the identity of every reachable object gives Grz there, so Grz is necessary.

*General argument `arguments/maximal-partial-order-necessary-grz`. It requires that At every object reachable from the evaluation point, the arrows out of it form a partial order in which every nonempty set has a maximal member, as in maximal-partial-order. Here: There are no loops but identities and no arrow back to an earlier object, and at most three arrows, each properly later than the one before, follow one another. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Holds □BF (type t).

Let $h:U\to V$ be an arrow between objects that can be reached, and let $R$ be a property at $U$ of entities of the type in question such that $\Box Rx$ is true at $U$ for every $x$. Given an entity $y$ of $V$, choose $x$ with $h\cdot x=y$. As $\Box Rx$ is true, $y$ is in the extension of $R$ at $h$. So $\forall y\,Ry$ is true at $h$. As $h$ was arbitrary, $\Box\forall y\,Ry$. So the Barcan Formula holds for propositions at every object that can be reached, and is necessary.

*General argument `arguments/onto-propositional-transports-barcan`. It requires that The model is an action model, its domains perhaps restricted, and for every arrow $h:U\to V$ between objects that can be reached, every proposition of $V$ is $h\cdot p$ for some proposition $p$ of $U$. Here: At $S$ a proposition has an arbitrary truth value there and the same value at all but finitely many $t_n$, so together with any truth value at $R$ it has a finite support. At $T$ the two propositions are values of such propositions. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Relational Choice.

Suppose $S$ is a functional subrelation of $U$ at the evaluation object. Take the $x$ that the condition gives for $S$. Since $S$ is functional, it relates $x$ to exactly one $y$, and $U$ relates $x$ to $y$, as $S$ is a subrelation of $U$. Let $\pi$ be the permutation given for this $y$. It preserves the extension of $S$ and fixes $x$, so $S$ also relates $x$ to $\pi y$, and $\pi y\ne y$. So $S$ is not functional. But $U$ is serial, so Relational Choice fails at the evaluation object for $U$. In the first usual case, $U$ is $\lambda Xy\, .\,Xy\lor\neg\exists z\, .\,Xz$, a closed term, and $x$ is defined from $a$ and $b$, so both are in the domains of any model; $\pi$ comes from a symmetry of the model and exchanges $a$ and $b$, and so fixes $x$.

*General argument `arguments/relational-choice-movable-outputs`. It requires that There is an entity $U$ of some type $\sigma\tau t$ at the evaluation object that relates everything there to something, such that for every entity $S$ of that type some $x$ of type $\sigma$ has the following property: each $y$ to which $U$ relates $x$ is sent to something else by some permutation $\pi$ of the domains that fixes $x$ and preserves the extension of $S$ there. (Two usual cases. If two distinct entities $a$ and $b$ of one type are exchanged by a symmetry of the model (an arrow, or a member of an external group) that preserves the extension of $S$, let $U$ relate a property $X$ to its instances, or to everything if it has none, and let $x$ be $\lambda z(z=a\lor z=b)$, which such a symmetry fixes because it is defined from $a$ and $b$ symmetrically. And if $S$ is always fixed by the symmetries that fix some small set, it is enough that some $\pi$ among these fixes $x$ and moves $y$.) Here: Let the finite set of indices support $S$ and exchange two indices $m,n$ outside it: this moves the proposition true only at $t_m\circ i$ to the one true only at $t_n\circ i$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, after Cian Dorr’s observation that a choice over the individuals cannot be finitely pinned down; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: The proposition true just at the identity is admitted at each object: it is false at all the other arrows, and permuting indices does not affect it. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: Only an identity arrow has a left inverse: nothing returns to an earlier object, and the only loops besides identities are free words. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails Rigid Power.

Let $P$ be the property of being a rigid relation that entails $F$. By the condition $Z$ necessarily holds of everything $P$ holds of. But at $h$ the property $P$ holds of $G$, which is rigid and entails $h\cdot F$, while $Z$ does not. So $P$ does not entail $Z$, and is not even weakly inextensible. Since $F$ is rigid, Rigid Power fails.

*General argument `arguments/unlifted-rigid-subrelation`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). There are a rigid relation $F$ at the evaluation object, an arrow $h$ out of it, a rigid relation $G$ at the target of $h$ that entails $h\cdot F$, and a property $Z$ in the domain at the evaluation object such that $Z$ holds of $k\cdot X$ at $k$, for every arrow $k$ out of the evaluation object and every rigid $X$ there that entails $F$, but does not hold of $G$ at $h$. Here: For a set $B$ of at most two numbers let $q_B$ be the proposition at $R$ true just at the arrows $t_n\circ i$ with $n\in B$. The set of the $q_B$ is fixed by every permutation, so it is an actual extension; let $F$ have as its extensions the transports of the $q_B$, which is admitted by [[direct-images]] and rigid. Take $h=i$. Let the extensions of $G$, at $S$, be the transports of $\bot$ and of the propositions $i\cdot q_B$ with $B=\{2n,2n+1\}$. At every $t_m$ they are $\{\top,\bot\}$, so $G$ is admitted; it is rigid and entails $i\cdot F$. Suppose $X$ at $R$ were rigid, entailed $F$ and had $i\cdot X=G$. By the reasoning of [[exact-image-tests-everywhere]] the extension of $X$ at $i$ consists of the transports of its actual members. These are among the $q_B$, on which transport along $i$ is one-to-one. So they are $q_\varnothing$ and the $q_B$ with $B=\{2n,2n+1\}$; but no finite set supports the set of these. The same holds of the images of $G$ under permutations, which come from the other ways of dividing the numbers into pairs. So $Z$ can be the property at $R$ that holds of everything at every arrow, except that at $i$ it does not hold of $G$ or of its images under permutations. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Separating Boolean completeness across sites and types, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-exit-indices.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
