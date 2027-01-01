# Fan with an ultrafilter limit [additive clock]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the single and paired settings. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the four extensions, finite support and the finite middle. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the additive clock. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the quotient on individuals.; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the single and paired cases, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the original signs of the additive clock, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the quotient setting, 25 December 2026.</p>

## Package

- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Strong Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Weakly Rigid Power.** If a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

The objects are $W$, $V$ and $T$, with an arrow $h:W\to V$, *numbered* arrows $t_n:V\to T$ for $n\ge1$ and a *limit* arrow $t_\infty:V\to T$, together with their composites with $h$ and with any loops at $T$. Different numbers and different loops give different composites, except where $t_\infty$ is said below to absorb the loops. No arrow returns to an earlier object. (Where the numbered arrows are said below to start directly at $W$, only the limit arrow passes through $V$.) An entity of relational type is given by an extension at each arrow out, and transport is precomposition. At $T$ and at $V$ every profile is admitted, except that a value at an arrow absorbing the loops at $T$ must be fixed by them. At $W$ the actual extension and the extension at $h$ are arbitrary; the whole values at the numbered arrows and the limit are tied together in a way stated below. Unless otherwise stated below there is one individual at each object. Relational constants denote top, and individual constants one fixed individual (zero, where the individuals are numbers).

The individuals are the natural numbers, and the loops at $T$ are the natural numbers under addition, fixing the individuals; every profile is admitted there. The limit arrow leads instead to a separate object $T^*$, the [[reduced-returns|ultrapower]] of $T$ by a free ultrafilter, whose individuals, loops and entities are the classes of sequences of those of $T$. Individuals are sent to $T^*$ by the diagonal embedding. At $W$ the whole value at the limit is the class of the sequence of whole values at the numbered arrows. Evaluate at $W$.

*A member of the group Fans with a limit arrow, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Axiom of Infinity (type t). Fails BF (type t), .2.

For each $n$ there is the proposition at $W$ true at the $n$th numbered arrow and everything after it, and false elsewhere. So $W$ has infinitely many propositions; and every set of propositions is an actual extension there, so the Axiom of Infinity holds. .2 fails: the first of these propositions is necessary after the first numbered arrow and impossible after the second. BF fails at type $t$: let $p$ be the proposition at $V$ true at the limit arrow and everything after it, and false elsewhere. No proposition at $W$ becomes $p$ along $h$, since what is true at the limit is true at almost all the numbered arrows. So every proposition at $W$ necessarily has the property that holds of everything at every arrow except that at $h$ it does not hold of $p$; but at $h$ not every proposition has it.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-clock#numbered-exits`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Strong Atomicity.

At $W$, a relation other than $\bot$ holds of some tuple at an arrow other than the limit arrows, because what holds at the limit holds at almost all the numbered arrows. The relation that holds of just that tuple at just that arrow is admitted, its value at the limit being empty. Different arrows out of a later object remain different when composed with an arrow into it, so each transport of this relation is $\bot$ or again holds of one tuple at one arrow. So it is a strong atom. At the other objects every profile is admitted, or is so in the structure of which the object is an ultrapower, and the same argument applies.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-clock#case-single`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Tame Rigidity, Rigid Power, Weakly Rigid Power.

For each $n\ge1$ let $e_n$ be the proposition at $W$ true at the $n$th numbered arrow and everything after it, and false elsewhere; its value at the limit is $\bot$. Let $A$ be the property that holds at the identity of just the $e_n$, at $h$ and at the numbered arrows of just their transports, and at the limit of what these values determine. After a numbered arrow the $e_n$ have become $\bot$ and $\top$, so at the limit $A$ holds of both. (In the Stone setting let $A$ hold of just $\bot$ at the other sinks.) $A$ is weakly rigid: the $e_n$ necessarily have it, and a property which they all necessarily have holds of $\bot$ and $\top$ at every numbered arrow, hence at the limit too, and so includes $A$. But at $h$ it is not weakly inextensible: at $V$ the $e_n$ are all false at the limit arrow, and the property that holds of everything except $\top$ at the limit is admitted there, holds necessarily of the members of $A$ and does not include it. So $A$ is not rigid, and Tame Rigidity fails. For the two power principles let $F$ hold at each arrow of just the transports of the $e_n$ and $\top$. It is admitted and rigid. At $V$ the property $G$ that holds at each arrow of just the transports of the $e_n$ is rigid and included in $F$. A weakly rigid property at $W$ whose transport along $h$ is $G$ would have just the $e_n$ as actual members, since $h$ is one-to-one on the $e_n$ and $\top$; but then it would hold of $\top$ at almost all numbered arrows, hence at the limit, as $G$ does not. So the property of properties that holds of everything at every arrow, except that at $h$ it does not hold of $G$, holds necessarily of every rigid, or weakly rigid, property included in $F$, but at $h$ not of all of them. So neither the property of being a rigid property included in $F$ nor the weak version is weakly inextensible.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-clock#missing-lift`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Axiom of Infinity (type t), Modal Well-Ordering, □Truths are ND-necessary. Fails □Countable Boolean Completeness (type t).

At the limit an extension is read in the ultrapower. The write-up treats the arrows between the objects and the additive loops separately.

*Write-up: [ultrapower-clock-fan](ultrapower-clock-fan.html). Address: `limit-fan-limit-clock#clock-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the single and paired settings. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the four extensions, finite support and the finite middle. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the additive clock. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the quotient on individuals., 2026-12-24.*

### Fails Arithmetic Necessitism.

The instance at type $e$ fails. At every object there are infinitely many individuals, and the numbers satisfy the Peano conditions: at $W$, $V$ and $T$ because every actual extension is available, so that the numbers are exactly the numerals; and at $T^*$ by Łoś's theorem. So the antecedent holds. But the number property $\mathbb N_e$ is not rigid. At $V$ the numbers are the numerals $\bar n$. At $T^*$ the class $d$ of the sequence of numerals $\bar 1,\bar 2,\bar 3,\ldots$ at $T$ is also a number, and it differs from every $\bar n$. Let $X$ be the entity at $V$ whose extension is everything at every arrow, except that it does not hold of $d$ at the limit arrow or that arrow followed by any loop. This is admitted: it is internal at $T^*$, and the values at $V$ are unrestricted. Every number at $V$ necessarily has $X$, but the number property does not entail $X$. So its transport to $V$ is not weakly inextensible.

*Address: `limit-fan-limit-clock#nonstandard-numerals`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Boolean Completeness, □Axiom of Infinity (type e).

Boolean Completeness: given a set of relations at $W$, take at the identity, at $h$ and at each numbered arrow, with any loops after it, the union of their extensions, and at the limit the class that these determine. This is an admitted relation. It includes the given ones and is included in every relation that includes them, since inclusion at all the numbered arrows gives inclusion at the limit, by Łoś's theorem. The Axiom of Infinity at type $e$ holds at $W$, $V$ and $T$, where the individuals are infinite in number and every actual extension is available, and it holds at the ultrapower of $T$ by Łoś's theorem.

*Write-up: [fans-with-limit-observations](fans-with-limit-observations.html). Address: `limit-fan-limit-clock#internal-limit`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: The propositions true just at the arrows to a sink with index 1, with any loops after them, and the same with index 2. (With homogeneous entrances: the propositions true just at the arrows to a sink in the first copy, and in the second. With an internal middle: the images of the two propositions under the diagonal embedding.) No other arrow comes after these. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The propositions true just at the arrows to a sink with index 1, with any loops after them, and the same with index 2. (With homogeneous entrances: the propositions true just at the arrows to a sink in the first copy, and in the second. With an internal middle: the images of the two propositions under the diagonal embedding.) No other arrow comes after these. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Actuality.

At the evaluation object, and at the target $V$ of any arrow out of it, the proposition $\{1_V\}$ is in the domain. It is true, and every proposition true at $1_V$ contains $1_V$, so it entails every truth. So Actuality holds at every such object, and is necessary.

*General argument `arguments/identity-singletons-actuality`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: The proposition true just at the identity is admitted at each object: at all the numbered arrows and at the limit it is false. At $T^*$, with an additive clock or a quotient on individuals, it is the class of the sequence of such propositions at $T$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: The proposition true at the identity and at the numbered arrow of index 1 followed by an even integer, and nowhere else. It is lost and regained by adding one, or by moving to that arrow followed by 1 and adding one. (With an additive clock: the proposition described under split-proposition, made true at the identity as well.) By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The proposition true just at the arrows to $T$ whose loop is an even integer, whatever the index. Its whole value is the same along all of them. Every arrow has a later one to $T$ with an even loop and one with an odd loop. (With an additive clock: the proposition true just at the arrows to $T$ whose loop is an even number, and at those to $T^*$ whose loop is even in the ultrapower, where adding one again changes the truth value.) By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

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
