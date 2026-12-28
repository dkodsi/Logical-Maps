# Supported predecessors and returning trees [root with words]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi for movable supports. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for fixed pins and branching excursions.; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by Original variants. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **¬ □5-necessities are two-hat necessary.** Necessarily, whatever is 5-necessary is two-hat necessary. In C this is the identity $\Box_5=\hat{\hat\Box}$.
- **¬ □Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

There are three *stages*, $-1$, $0$ and $1$. Each is a set of points in two parts, part $0$ and part $1$, and each part contains $\aleph_1$ doublets (blocks with two points). Part $0$ also has a one-point block at stages $0$ and $1$, and part $1$ has one at stage $1$ only. The arrows, from each stage to itself and to both the others, are the functions that keep each point in its part, send each block into a block, and, with finitely many exceptions, send doublets one-to-one onto doublets, different ones to different ones. An entity at a stage assigns extensions to these arrows. They must be [[pinning|pinned down]] by countably many points, and [[symmetry-constraint|symmetric]] under the permutations of a stage that preserve its blocks and parts. The points are not individuals.

Before the stages comes a [[roots-and-entrances|root]] $R$. Its arrows to itself are the finite words in an infinite alphabet with at least as many letters as Σ has constants. Each word may be followed by an arrow to stage $0$, different for different words, and then by any arrow from there. An entity at $R$ has an arbitrary extension at each word and, independently, for each word an entity of stage $0$ to which the arrow after that word sends it. All these entities must be [[pinning|pinned down]] by one and the same countable set $B$ of blocks, fixed in advance, which contains infinitely many doublets from each part and the one-point block. There is a single individual. Evaluation is at the empty word. The constants of Σ are [[gluing|glued]]: each formula of the kind that Possibly Witnessed Possibility concerns has a letter of its own, after which the constants witness it.

*A member of the group Paired points at three stages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails □5-necessities are two-hat necessary, □Vicinity.

Recover each old guard at the inclusion, and collapse an unmentioned pair to refute Vicinity. Only ordinary arrows are needed.

*Write-up: [supported-predecessor-of-finite-defect-stages](supported-predecessor-of-finite-defect-stages.html). Address: `supported-predecessor-of-finite-defect-stages-extension-words#ordinary-test`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Rigid Comprehension, □Inextensible Comprehension.

At the predecessor use all images compatible with the support. When the support is fixed in advance for every argument, direct images alone suffice.

*Write-up: [supported-predecessor-of-finite-defect-stages](supported-predecessor-of-finite-defect-stages.html). Address: `supported-predecessor-of-finite-defect-stages-extension-words#rigid-fields`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Possibly Witnessed Possibility, □Weakly Rigid Power. Fails BF (type t).

Move a finite tuple of landing objects into the common pin. Independent initial letters then support all required assignments. Exact images of subfields give the power calculation.

*Write-up: [supported-predecessor-of-finite-defect-stages](supported-predecessor-of-finite-defect-stages.html). Address: `supported-predecessor-of-finite-defect-stages-extension-words#witnesses`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Axiom of Infinity (type t), Infinity Schema (type t).

The Infinity schema at type $t$ holds, since for each $n$ there are $n$ different propositions at the evaluation object and identity is literal there. For the Axiom, let $\Phi$ be the entity of type $(tt)t$ whose actual extension is the set of properties with finite actual extension. The domains contain what closed terms with parameters define, so there is an entity $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, true of exactly the properties of properties that hold only of properties with finite actual extension. $W$ holds of $\mathbf 0_t$. If $W$ holds of $Y$ and $\operatorname{Suc}_tY$ holds of $X$, then for some $y$ that has $X$ the property $\lambda u\, .\,Xu\land u\ne y$ has $Y$, so its actual extension is finite; identity being literal, that of $X$ has just one member more; so $W$ holds of $\operatorname{Suc}_tY$. Hence $W$ holds of every finite cardinality, and none holds of $\lambda u\, .\,\top$, whose actual extension is infinite. Only the evaluation object is considered, so it does not matter how necessity is evaluated.

*General argument `arguments/axiom-of-infinity-infinitely-many-actual-propositions`. It requires that For $\sigma=e$ and $\sigma=t$, identity at type $\sigma$ is literal at the evaluation object, and some entity of type $(\sigma t)t$ there has as its actual extension exactly the entities of type $\sigma t$ there whose actual extensions are finite: as when every set of tuples is an actual extension at the evaluation object, or every set of tuples with a support of the kind the model requires, finiteness being preserved by every symmetry. This is finite-extension-properties-everywhere at the evaluation object alone, and it does not matter whether the model is literally an action model. Here: Identity is literal, and the actual extensions at the evaluation object are the sets of tuples with a support of the kind described; the symmetries preserve finiteness, so the set of properties with finite actual extension is one of them. It requires that There are infinitely many propositions at the evaluation world. Here: For each doublet of the stage, or of stage $0$ in the case of the root (one in the fixed set $B$, where there is one), there is the proposition true at the arrows that send its two points to one. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: Take the universe itself at each object. At a stage the group is that of the permutations preserving parts and blocks, which are arrows, with the subgroups fixing countably many points; a set $E$ fixed by those that fix each member of a countable $N$ is the actual extension of the entity whose extension is $gE$ at an arrow to the same stage agreeing on $N$ with such a permutation $g$, and is empty elsewhere. At $R$ it is the group of stage $0$, with the subgroups fixing countably many blocks pointwise, in the first setting, and is trivial in the setting with words, where extensions at words are arbitrary; an entity with empty extensions at the stages may have any supported actual extension. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Truths are ND-necessary, Vanishing Actuality.

Let $a$ be the proposition of the condition. It is true and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: Take the proposition at $R$ true at the empty word alone and empty at every stage. A nonempty word cannot be continued to the empty one, and nothing leads back from the stages. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr; clause for Vanishing Actuality, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Clause for Vanishing Actuality added, and the proof stated so as to give both. The Lean proof covers only the first clause.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object, by definition. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object, by definition. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: In the version `supported`: The proposition true at the arrows to stage 0 and false at $R$ and at the arrows to the other stages. Each stage has arrows to the others. In the version `words`: The proposition true at stage 0 and false at the words and at the other stages. Every world sees a stage, and each stage has arrows to the others. In the version `trees`: The proposition true at stage 0 and false at the other stages and at every node above a stage. From every node one can return to the stage, and each stage has arrows to the others. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A supported predecessor of finite-defect stages, 24 December 2026.
- **OpenAI via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Fixed pins for simultaneous witnesses and branching excursions over paired stages, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/supported-predecessor-of-finite-defect-stages.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
