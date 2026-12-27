# Fan with an ultrafilter limit [internal middle]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the single and paired settings. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the four extensions, finite support and the finite middle. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the additive clock. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the quotient on individuals.; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the single and paired cases, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the original signs of the additive clock, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the quotient setting, 25 December 2026.</p>

## Package

- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Strong Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation.
- **Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ □Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **¬ □Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ □Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The objects are $W$, $V$ and $T$, with an arrow $h:W\to V$, *numbered* arrows $t_n:V\to T$ for $n\ge1$ and a *limit* arrow $t_\infty:V\to T$, together with their composites with $h$ and with any loops at $T$. Different numbers and different loops give different composites, except where $t_\infty$ is said below to absorb the loops. No arrow returns to an earlier object. (Where the numbered arrows are said below to start directly at $W$, only the limit arrow passes through $V$.) An entity of relational type is given by an extension at each arrow out, and transport is precomposition. At $T$ and at $V$ every profile is admitted, except that a value at an arrow absorbing the loops at $T$ must be fixed by them. At $W$ the actual extension and the extension at $h$ are arbitrary; the whole values at the numbered arrows and the limit are tied together in a way stated below. Unless otherwise stated below there is one individual at each object. Relational constants denote top, and individual constants one fixed individual (zero, where the individuals are numbers).

Start with the fan with an ultrafilter limit, add an object $A$ with an arrow to $W$ at which every actual extension is allowed, and take the [[reduced-returns|ultrapower]] of the resulting structure by a free ultrafilter. Evaluate at a new root $R$ with one entrance to the ultrapower of $A$. At $R$ the actual extension is arbitrary, and the whole value at the ultrapower of $A$ is any entity there whose transport to the ultrapower of $W$ is the image, under the diagonal embedding, of an entity of $W$.

*A member of the group Fans with a limit arrow, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Modal Well-Ordering.

At each type, choose a well-order of the domain at each of the objects $A$, $W$, $V$ and $T$. Let $Y$ be the relation at $A$ whose extension at every arrow is the chosen order of the domain at its target. It is admitted, the values at the numbered arrows and at the limit being the same, and it is necessarily a well-order. Its class in the ultrapower, the class of the constant sequence, is an entity at the ultrapower of $A$ whose transport to the ultrapower of $W$ is the image under the diagonal embedding of the transport of $Y$ to $W$. So the relation at $R$ that has a well-order of the domain at $R$ as its actual extension and this class as its whole value is admitted. By Łoś's theorem, that the class of $Y$ is necessarily a well-order holds at the ultrapower of $A$. So the relation is necessarily a well-order at $R$.

*Address: `limit-fan-limit-diagonal#internal-middle-order`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Axiom of Infinity (type t).

At $R$ every actual extension is available, so some property holds there of exactly the numerals $\mathbf 0_t,\operatorname{Suc}_t\mathbf 0_t,\ldots$. It holds of $\mathbf 0_t$ and is closed under successor, so every finite cardinality at $R$ is a numeral, and holds only of properties with finite extension. But $R$ has infinitely many propositions: the images under the diagonal embedding of the propositions of the fan true at one numbered arrow. So no finite cardinality holds of the universal property of propositions.

*Address: `limit-fan-limit-diagonal#internal-middle-infinity`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Potential Infinity (type e).

There is one individual at every object, so at every arrow out no property has exactly two individuals in its extension: it is impossible for the number two to apply to a property of individuals.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-diagonal#singleton-domain`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails □Tame Rigidity, □Rigid Power, □Weakly Rigid Power.

With homogeneous entrances the original fan, with all its entities, is reached from the new root. With an internal middle an ultrapower of it is reached, where by Łoś's theorem the same sentences are true. By the argument under "ultrafilter limit", Tame Rigidity, Rigid Power and Weakly Rigid Power are false at the object $W$ of the fan, so they are not necessary at the new root.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-diagonal#restricted-entrance`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Strong Atomicity, Weakly Rigid Power, Rigid Power.

□Strong Atomicity: a relation at $R$ other than $\bot$ holds of something at the identity, or at the entrance, or has a value other than $\bot$ at the ultrapower of $W$. Correspondingly there is below it a relation holding of one tuple at just the identity, or one holding of one tuple at just the entrance, or one whose value is the image of a strong atom of $W$; each is a strong atom. The other objects are treated by Łoś's theorem. For the power principles let $F$ be weakly rigid at $R$. Its extension at the entrance consists of just the transports of the actual members, since a property that omits one tuple there is admitted. Let $L$ be the set of the transports of these on to the ultrapower of $W$. It is an internal set (the class of a sequence of sets), as the extension at the entrance is, and all its members are images under the diagonal embedding. Such a set is finite: if it contained the images of distinct $b_1,b_2,\ldots$, take in the $i$th factor the $b_j$ with the largest $j\le i$ that is in the $i$th set; the class of this sequence is in $L$ and is not in the image of the embedding. So the property of being one of the members of $L$ is the image of an entity of $W$, and there is a property at $R$ that holds of everything at $R$ and at the entrance and has this value at the ultrapower of $W$. Every member of $F$ necessarily has it; so the value of $F$ there is just the property of being one of these finitely many entities, and $F$ is rigid. The same holds of every weakly rigid relation included in the transport of $F$ along the entrance, whose value further on is that of being one of finitely many members of $L$, and which is therefore the transport of a rigid relation included in $F$. It follows, by [[internally-finite-rigid-power]] at the ultrapower of $W$, that the property of being a rigid relation included in $F$ is itself rigid. See §5 of the write-up.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-diagonal#finite-diagonal`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Vanishing Actuality, □Truths are ND-necessary.

At each object in question let $a$ be the proposition of the condition. It is true there and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true there, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary. As this is so at the evaluation object and at the target of every arrow out of it, both principles are necessary.

*General argument `arguments/actual-world-isolated-everywhere`. It requires that At the evaluation object, and at the target of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there, and no world outside $a$ sees a world in $a$: once false, $a$ is false for good. (So it is when the proposition true at the identity alone is in the domain and no arrow but the identity has a left inverse.) In a model that is not literally an action model, the last clause says that, necessarily, $a$ is impossible if false; in a Boolean-valued model, that these claims have value one. Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principles concerned. Here: At every object the proposition true at the identity alone is admitted, since the actual extension is unrestricted and independent of the others, and no arrow leads back to an earlier object. In these settings $T$ has no loop but its identity. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, and GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Analytic Necessitism.

Let $V$ be the object of the condition, with finitely many entities of every type, and let a real number structure exist at the evaluation point. It is possible, so the antecedent of Analytic Necessitism holds. Any structure that is necessarily a real number structure would be one at the worlds into $V$, where every type is finite, but a real number structure has infinitely many numbers. So the consequent fails.

*General argument `arguments/analytic-necessitism-finite-object`. It requires that Some object reachable from the evaluation point has finitely many entities of every type, and there is a real number structure at the evaluation point. Here: The sink has one individual, only its identity as a loop and the full hierarchy, so every type is finite there; the ultrapower of a finite type is the type itself. At the evaluation object every actual extension is available and there is a proposition for each set of indices (of copies, with homogeneous entrances; the image under the diagonal embedding, with an internal middle), so there is a real number structure of propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Fails Analytic Necessitism.

The instance at type $t$ fails. Its antecedent holds by the second condition. Suppose $\mathfrak R$ were a rigid real number structure of propositions at the evaluation object. Its zero and iterated successors are infinitely many pairwise distinct numbers, and a rigid structure's numbers are necessarily distinct, so the arrow $h$ of the first condition would send them to pairwise distinct propositions; but it sends the propositions at the evaluation object to finitely many. So no rigid real number structure of propositions exists there, and the consequent fails. Only persistence of distinctness is used, not inextensibility: this is the correct form of the withdrawn analytic-necessitism-unretracted-arrow, whose hypothesis, an arrow without a retraction, is not enough (the monoid of surjections of an infinite set and the chain $\omega$ have such arrows and satisfy Analytic Necessitism). No choice is used.

*Write-up: [analytic-necessitism-instance-by-instance](analytic-necessitism-instance-by-instance.html). General argument `arguments/analytic-necessitism-propositions-collapsed-after-an-arrow`. It requires that Some arrow $h$ out of the evaluation object sends the propositions at the evaluation object to only finitely many propositions: as when only finitely many arrows $i\circ h$ come after $h$ (a proposition's transport along $h$ being determined by which of them it contains), or when the target of $h$ has finitely many propositions. Here: An arrow to a sink with two propositions; with a finite middle, the limit arrow, after which only itself comes. It requires that At some object reachable from the evaluation point there is a real number structure at type $t$ (Background, Analysis): as when the model is extensionally full there and the sets of natural numbers inject into the propositions at that object. Here: At an object where every actual extension is available there is a proposition for each set of natural numbers. That object is $W$ or the new root $R$, with a proposition for each set of indices or of copies; $T$ with a finite middle, where every set of integers is a proposition; and $V$ with finite support or a Stone catalogue, where every profile is admitted. By Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, who asked for a correct failure argument at type $t$ in place of the withdrawn analytic-necessitism-unretracted-arrow, 2026-12-12.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: $T$ has only its identity and the full hierarchy over one individual, so every type is finite there, or, after the ultrapower, at an object isomorphic to it. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The sink (with an internal middle, its ultrapower) has two propositions and sees only itself. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The propositions true just at the arrows to a sink with index 1, with any loops after them, and the same with index 2. (With homogeneous entrances: the propositions true just at the arrows to a sink in the first copy, and in the second. With an internal middle: the images of the two propositions under the diagonal embedding.) No other arrow comes after these. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: An arrow to a sink whose only loop is its identity. With a finite middle, the limit arrow: it absorbs the loops at $T$, so only itself comes after it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □McKinsey, McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary, and in particular true.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: Every object has an arrow to a sink whose only loop is its identity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The propositions true just at the arrows to a sink with index 1, with any loops after them, and the same with index 2. (With homogeneous entrances: the propositions true just at the arrows to a sink in the first copy, and in the second. With an internal middle: the images of the two propositions under the diagonal embedding.) No other arrow comes after these. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: The sink sees only itself and has two propositions; the evaluation object has infinitely many. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails □Axiom of Infinity (type t).

As for individuals (finitely-many-individuals-somewhere), at type $t$: at the identity arrow of a reachable object with $n$ propositions the Infinity schema at type $t$ fails, and so does the Axiom of Infinity at type $t$, which implies it in C (axiom-of-infinity-t-implies-infinity-t); so its necessitation fails at the evaluation point.

*General argument `arguments/finitely-many-propositions-somewhere`. It requires that Some object reachable from the evaluation point has finitely many propositions. Here: The sink (with an internal middle, its ultrapower) has only its identity as a loop, so it has two propositions. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Actuality.

At the evaluation object, and at the target $V$ of any arrow out of it, the proposition $\{1_V\}$ is in the domain. It is true, and every proposition true at $1_V$ contains $1_V$, so it entails every truth. So Actuality holds at every such object, and is necessary.

*General argument `arguments/identity-singletons-actuality`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: The proposition true just at the identity is admitted at each object: at all the numbered arrows and at the limit it is false. At $T^*$, with an additive clock or a quotient on individuals, it is the class of the sequence of such propositions at $T$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: At $V$ and $T$ every profile is admitted. In the setting with a support condition at $W$, the group at $W$ is that of the permutations of the indices, with the subgroups fixing finitely many of them, and a supported set of tuples is the actual extension of the entity that is empty at the other arrows; $M_v$ is the universe. In the other, actual extensions at $W$, $A$ and $R$ are unrestricted and the group is trivial; $M_v$ is the universe at $R$ and its ultrapower, which has the same analytical truths, at the other objects. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Grz.

Let $p$ be a proposition true at the evaluation point, and $x$ a maximal member of the set of worlds where $p$ holds. If a world $y$ after $x$ had $\neg p$ and a world $z$ after $y$ had $p$, then $z$ would be after $x$ and in the set, so $z=x$ by maximality; then $x$ and $y$ are each after the other, so $y=x$ by antisymmetry, against $\neg p$ at $y$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$, and Grz holds. Grz is valid on such a frame, so no fullness is needed: it holds whatever propositions the domain contains. Maximal members are taken outright, so no choice is used.

*General argument `arguments/maximal-partial-order-grz`. It requires that The arrows out of the evaluation object, each seeing its later arrows $m\circ h$, form a partial order in which every nonempty set of arrows has a maximal member: no two distinct arrows are each later than the other, and every nonempty set contains an arrow after which no other member of the set comes. Here: There are no loops but identities and no arrow back to an earlier object, and at most five arrows, each properly later than the one before, follow one another. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds □Grz.

The argument maximal-partial-order-grz at the identity of every reachable object gives Grz there, so Grz is necessary.

*General argument `arguments/maximal-partial-order-necessary-grz`. It requires that At every object reachable from the evaluation point, the arrows out of it form a partial order in which every nonempty set has a maximal member, as in maximal-partial-order. Here: There are no loops but identities and no arrow back to an earlier object, and at most five arrows, each properly later than the one before, follow one another. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: The proposition true just at the identity is admitted at each object: at all the numbered arrows and at the limit it is false. At $T^*$, with an additive clock or a quotient on individuals, it is the class of the sequence of such propositions at $T$. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: Nothing returns to an earlier object, and the loops at each object form a group or are just the identity; so an arrow has a left inverse only if it is a loop, and then just one. (With an additive clock the loops at $T$ and $T^*$ are natural numbers, or elements of their ultrapower, under addition, of which only the identity has a left inverse.) By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails Analytic Necessitism.

The instance of Analytic Necessitism at type $t$ fails wherever McKinsey holds. Its antecedent is true by the condition. Suppose its consequent were true. Then there are propositions $p_1,p_2,p_3$, for instance three of the numbers of the structure, that are necessarily pairwise distinct. Call a proposition *settled* when it is necessary or its negation is. Two of three settled propositions are both necessary or both impossible, and so identical by Intensionality; hence, necessarily, at least one of $p_1,p_2,p_3$ is not settled. Let $r$ be the proposition that the first of them that is not settled is true, that is, the disjunction of: $p_1$ is not settled and is true; $p_1$ is settled, and $p_2$ is not settled and is true; $p_1$ and $p_2$ are settled, and $p_3$ is not settled and is true. By the S4 principle what is settled is necessarily settled, so the position of the first unsettled one never goes down along the accessibility relation; it is at most $3$, so from every possibility a further one is possible after which it can no longer change. There let $p_i$ be the first unsettled one. Then $p_i$ and $\neg p_i$ are both possible, and in either case $p_i$ is still the first, so that $r$ is true in the one case and false in the other. So $\Box\Diamond r$ and $\Box\Diamond\neg r$. By McKinsey the first gives $\Diamond\Box r$, which contradicts the second. This is reasoning in C, from the unnecessitated principle, and holds in every model of C.

*General argument `arguments/analytic-necessitism-mckinsey`. It requires that At some object reachable from the evaluation point there is a real number structure at type $t$ (Background, Analysis): as when the model is extensionally full there and the sets of natural numbers inject into the propositions at that object. Here: At an object where every actual extension is available there is a proposition for each set of natural numbers. That object is $W$ or the new root $R$, with a proposition for each set of indices or of copies; $T$ with a finite middle, where every set of integers is a proposition; and $V$ with finite support or a Stone catalogue, where every profile is admitted. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A fan with an extra terminal observation, 24 December 2026.
- **New R-to-T via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Three rigidity separations, §§1, 3, 4 and 6, 25 December 2026.
- **Astra via Kodsi, 26 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, Three-object chain into a diagonal ultrapower and Stone terminals with infinite individuals, 26 November 2026.
- **New R-to-T via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Supported entrance to a full fan, 25 December 2026.
- **New R-to-T via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A finite layer before an infinite terminal, 25 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Limit fans with ultrapowers, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Common power obstruction for limit fans, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, An ultrapower limit behind an intermediate site, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two ultrapower constructions separating arithmetic necessitism, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/limit-fan.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
