# Fan with an ultrafilter limit [quotient on individuals]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the single and paired settings. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the four extensions, finite support and the finite middle. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the additive clock. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the quotient on individuals.; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the single and paired cases, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the original signs of the additive clock, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the quotient setting, 25 December 2026.</p>

## Package

- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **Weak Rigid Comprehension.** Every relation, including a proposition, is coextensive with a weakly rigid one, that is, with one that is weakly persistent and weakly inextensible.
- **□Rigid Rigidity.** Necessarily, being rigid is a rigid property of relations, including propositions.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Strong Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The objects are $W$, $V$ and $T$, with an arrow $h:W\to V$, *numbered* arrows $t_n:V\to T$ for $n\ge1$ and a *limit* arrow $t_\infty:V\to T$, together with their composites with $h$ and with any loops at $T$. Different numbers and different loops give different composites, except where $t_\infty$ is said below to absorb the loops. No arrow returns to an earlier object. (Where the numbered arrows are said below to start directly at $W$, only the limit arrow passes through $V$.) An entity of relational type is given by an extension at each arrow out, and transport is precomposition. At $T$ and at $V$ every profile is admitted, except that a value at an arrow absorbing the loops at $T$ must be fixed by them. At $W$ the actual extension and the extension at $h$ are arbitrary; the whole values at the numbered arrows and the limit are tied together in a way stated below. Unless otherwise stated below there is one individual at each object. Relational constants denote top, and individual constants one fixed individual (zero, where the individuals are numbers).

The numbered arrows start directly at $W$. The object $T$ has only its identity, with the full hierarchy over the natural numbers. The limit arrow leads from $V$ to $T^*$, the [[reduced-returns|ultrapower]] of $T$ by a free ultrafilter. The individuals of $W$ are the sequences of natural numbers, and those of $V$ and $T^*$ their classes in the ultrapower; the $n$th numbered arrow takes a sequence to its $n$th term, $h$ takes it to its class, and the arrow from $V$ to $T^*$ fixes individuals. At $W$ the whole value at the limit is the class of the sequence of values at the numbered arrows. Individual constants denote the constant sequence of zeros. Evaluate at $W$.

*A member of the group Fans with a limit arrow, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Strong Atomicity, Axiom of Infinity (type t).

Strong Atomicity: a relation at $W$ other than $\bot$ holds of some tuple at the identity, at $h$, or at a numbered arrow followed perhaps by a loop, since what holds at the limit holds at almost all the numbered arrows. The relation that holds of just that tuple at just that arrow is admitted, its value at the limit being empty, and each of its transports is $\bot$ or again holds of one tuple at one arrow; so it is a strong atom. The Axiom of Infinity holds at type $t$ because every actual extension is available and there are infinitely many propositions: for each $n$, the proposition true just at the $n$th numbered arrow and what comes after it.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-quotient#free-numbered-entrances`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Holds □BF, Grz, Weak Rigid Comprehension. Fails Arithmetic Necessitism.

The limit constraint gives weak rigid comprehension and a complete root Boolean algebra without preventing a new inextensibility test at the intermediate site; all transports are onto and the frame has finite height. Arithmetic Necessitism fails in the instance at type $e$.

*Write-up: [an-ultrapower-limit-behind-an-intermediate-site](an-ultrapower-limit-behind-an-intermediate-site.html). Address: `limit-fan-limit-quotient#quotient`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the single and paired settings. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the four extensions, finite support and the finite middle. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the additive clock. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the quotient on individuals., 2026-12-24.*

### Holds □Rigid Rigidity.

The independent root coordinates give Boolean Completeness. For Rigid Rigidity, lift a rigid relation at the intermediate site by realizing the tuples of which it actually holds and their representatives simultaneously. Changing one coordinate leaves the quotient unchanged, giving exact images at the ends of the numbered arrows too.

*Write-up: [an-ultrapower-limit-behind-an-intermediate-site](an-ultrapower-limit-behind-an-intermediate-site.html). Address: `limit-fan-limit-quotient#rigid-lifts`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the single and paired settings. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the four extensions, finite support and the finite middle. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the additive clock. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the quotient on individuals., 2026-12-24.*

### Holds Modal Well-Ordering.

At each type, choose a well-order of the domain at each of $W$, $V$ and $T$. Take the relation at $W$ whose extension is the chosen order at the identity, at $h$ and at every numbered arrow. Its value at the limit is then the class of the constant sequence of the order at $T$. By Łoś's theorem it satisfies at $T^*$ the condition for being a well-order, the properties considered there being the internal ones. So the relation is necessarily a well-order.

*Address: `limit-fan-limit-quotient#order-in-the-ultrapower`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Boolean Completeness, □Axiom of Infinity (type e).

Boolean Completeness: given a set of relations at $W$, take at the identity, at $h$ and at each numbered arrow, with any loops after it, the union of their extensions, and at the limit the class that these determine. This is an admitted relation. It includes the given ones and is included in every relation that includes them, since inclusion at all the numbered arrows gives inclusion at the limit, by Łoś's theorem. The Axiom of Infinity at type $e$ holds at $W$, $V$ and $T$, where the individuals are infinite in number and every actual extension is available, and it holds at the ultrapower of $T$ by Łoś's theorem.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-quotient#internal-limit`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Fails Analytic Necessitism.

The instance at type $t$ fails. Its antecedent holds by the second condition. Suppose $\mathfrak R$ were a rigid real number structure of propositions at the evaluation object. Its zero and iterated successors are infinitely many pairwise distinct numbers, and a rigid structure's numbers are necessarily distinct, so the arrow $h$ of the first condition would send them to pairwise distinct propositions; but it sends the propositions at the evaluation object to finitely many. So no rigid real number structure of propositions exists there, and the consequent fails. Only persistence of distinctness is used, not inextensibility: this is the correct form of the withdrawn analytic-necessitism-unretracted-arrow, whose hypothesis, an arrow without a retraction, is not enough (the monoid of surjections of an infinite set and the chain $\omega$ have such arrows and satisfy Analytic Necessitism). No choice is used.

*Write-up: [analytic-necessitism-instance-by-instance](analytic-necessitism-instance-by-instance.html). General argument `arguments/analytic-necessitism-propositions-collapsed-after-an-arrow`. It requires that Some arrow $h$ out of the evaluation object sends the propositions at the evaluation object to only finitely many propositions: as when only finitely many arrows $i\circ h$ come after $h$ (a proposition's transport along $h$ being determined by which of them it contains), or when the target of $h$ has finitely many propositions. Here: An arrow to a sink with two propositions; with a finite middle, the limit arrow, after which only itself comes. It requires that At some object reachable from the evaluation point there is a real number structure at type $t$ (Background, Analysis): as when the model is extensionally full there and the sets of natural numbers inject into the propositions at that object. Here: At an object where every actual extension is available there is a proposition for each set of natural numbers. That object is $W$ or the new root $R$, with a proposition for each set of indices or of copies; $T$ with a finite middle, where every set of integers is a proposition; and $V$ with finite support or a Stone catalogue, where every profile is admitted. By Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, who asked for a correct failure argument at type $t$ in place of the withdrawn analytic-necessitism-unretracted-arrow, 2026-12-12.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The sink (with an internal middle, its ultrapower) has two propositions and sees only itself. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The propositions true just at the arrows to a sink with index 1, with any loops after them, and the same with index 2. (With homogeneous entrances: the propositions true just at the arrows to a sink in the first copy, and in the second. With an internal middle: the images of the two propositions under the diagonal embedding.) No other arrow comes after these. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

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

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Strong Atomicity.

Let $X$ hold of a single tuple at the single arrow $h$. After an arrow $k$, the transport of $X$ holds of something only at arrows $m$ with $m\circ k=h$. By the condition there is at most one of these, and there $X$ holds of just that one tuple. So any relation $Y$ at the target of $k$ either has that tuple at that arrow, and is entailed by the transport of $X$, or lacks it, and then its negation is entailed. So $X$, which is not $\bot$, is a [[strong-atoms|strong atom]]. By the condition every relation other than $\bot$ is entailed by one. The condition holds at every object reachable from the evaluation point, so Strong Atomicity is necessary.

*General argument `arguments/single-occurrences-everywhere`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). At every object reachable from the evaluation point: every relation in the domain, other than $\bot$, is entailed by one in the domain that holds of a single tuple at a single arrow $h$, and of nothing elsewhere, where for each arrow $k$ out of that object there is at most one arrow $m$ with $m\circ k=h$. Here: At $W$ a relation that holds of something at the limit holds of something at almost all numbered arrows, since its value there is the class of the sequence of values at the numbered arrows. A relation holding of one tuple at one numbered arrow, or at the identity or $h$, and of nothing elsewhere is admitted, its value at the limit being empty. At $V$, $T$ and $T^*$ every such relation is admitted. There are no loops, and no arrow is reached from another in two ways. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: The proposition true just at the identity is admitted at each object: at all the numbered arrows and at the limit it is false. At $T^*$, with an additive clock or a quotient on individuals, it is the class of the sequence of such propositions at $T$. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: Nothing returns to an earlier object, and the loops at each object form a group or are just the identity; so an arrow has a left inverse only if it is a loop, and then just one. (With an additive clock the loops at $T$ and $T^*$ are natural numbers, or elements of their ultrapower, under addition, of which only the identity has a left inverse.) By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*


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
