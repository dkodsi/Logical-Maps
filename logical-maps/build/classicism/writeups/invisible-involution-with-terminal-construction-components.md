# An involution fixing the entrance, with a left inverse and added models

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by Original construction (Universal exits from an involutive retraction). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **¬ □Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □.2.** Necessarily, whatever is possibly necessary is necessarily possible.

## Definition

The objects are $R$ and $S$, with arrows $f:R\to S$ and $g:S\to S$ such that $g\circ g=1_S$ and $g\circ f=f$. There is also an arrow $j:S\to R$, with $j\circ f=1_R$ and $j\circ g=j$. $R$ and $S$ have the same individuals, fixed by these arrows and including a different one for each individual constant. As in a [[coalesced-sum|coalesced sum]], further models are added, with one arrow from $R$ to each and no arrows back: one for each formula of Σ of the form that Possibility+ says to be possible and each tuple of individuals such that the formula is consistent, in which the formula is true of that tuple. An entity of relational type at $R$ or $S$ has an arbitrary extension at each arrow between $R$ and $S$ and, for each added model, an arbitrary entity of it as its value there. Relational constants denote entities that are true everywhere at $R$ and $S$ and have in each added model the value it requires. Evaluation is at $1_R$.

## Arguments

### Fails □Truths are 5-necessary.

At $S$ consider the operator $M$ that holds, at any arrow into $S$, of the propositions true at both $1_S$ and $g$; at any other arrow it holds of the propositions that are true there. (In an added model this is the operator $\lambda p\,.\,p$.) It is admitted, since its extension depends only on the target of the arrow. Since $\{1_S,g\}$ is a group, $M$ necessarily obeys N, K and B, so it is an S5 operator in the sense of [[varieties|Varieties of necessity]]. The proposition $\{1_S\}$ (with the value $\bot$ in any added models) is true at $S$, but false at $g$, so $M$ does not hold of it. So at $S$ some truth is not 5-necessary. As $f$ leads from $R$ to $S$, □Truths are 5-necessary fails.

*Write-up: [sections-and-involutions](sections-and-involutions.html). Address: `invisible-involution-with-terminal-construction-components#involution`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Strong Actuality. Fails Two-hat necessities are ND-necessary.

Let $w$ be the proposition $\{1_R\}$ (with the value $\bot$ in any added models). After any arrow it is true at one arrow at most: after $f$ it is $\{j\}$, and it is $\bot$ after an arrow from which nothing leads back. So after every arrow it entails each proposition or its negation, and since it is true Strong Actuality holds. It is not ND-necessary: every truth at $R$ is still possible after $f$, by $j$, while $w$ is false there. But it is [[varieties|two-hat necessary]]. For this it is enough that, wherever $w$ is false, $\neg w$ is ND-necessary; for then $w$ itself is the truth that the definition requires. After $f$ the truth $\{1_S\}$ shows this: the only way to $w$ is by $j$, after which $\{1_S\}$ is impossible, since $f\circ j\ne1_S$ and $f$ is the only arrow from $R$ to $S$. After an arrow to the sink or to an added model, $w$ is impossible. So a two-hat necessity need not be ND-necessary.

*Write-up: [sections-and-involutions](sections-and-involutions.html). Address: `invisible-involution-with-terminal-construction-components#section`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Possibility+ (signature Σ).

Let $P$ be a formula of Σ and $\bar a$ a tuple of individuals at $R$ of which the schema says that $P$ is possible. Then $P$ is consistent, and the individuals $\bar a$ are distinct from each other and from those that the constants in $P$ denote. So one of the added models was included for $P$ and $\bar a$. The arrow from $R$ to it takes $\bar a$ to a tuple of which $P$ is true there, the constants having there the values that it requires. The values of an entity of $R$ in the different added models are independent of each other, so all these requirements can be met together.

*Write-up: [sections-and-involutions](sections-and-involutions.html). Address: `invisible-involution-with-terminal-construction-components#component-values`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: At $R$, two propositions, each true throughout one added model and at no other arrow, for two different added models. Nothing leads out of an added model. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At $R$, two propositions, each true throughout one added model and at no other arrow, for two different added models. Nothing leads out of an added model. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: At $R$, two propositions, each true throughout one added model and at no other arrow, for two different added models. Nothing leads out of an added model. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □.2.

The argument disjoint-persistent-dot-two at the identity of that object refutes .2 there; an arrow into it is a world at which .2 fails.

*General argument `arguments/disjoint-persistent-necessary-dot-two`. It requires that At some object reachable from the evaluation point, two nonempty disjoint persistent propositions, as in disjoint-persistent-propositions. Here: At $R$, two propositions, each true throughout one added model and at no other arrow, for two different added models. Nothing leads out of an added model. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Automorphisms invisible at an earlier point, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Witnessing, sections and involutions in Classicism, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/invisible-involution-with-terminal-construction-components.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
