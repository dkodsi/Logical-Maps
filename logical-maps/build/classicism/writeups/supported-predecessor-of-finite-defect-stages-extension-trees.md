# Supported predecessors and returning trees [returning trees]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi for movable supports. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for fixed pins and branching excursions.; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by Original variants. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **□Finite Weak Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is finite.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

There are three *stages*, $-1$, $0$ and $1$. Each is a set of points in two parts, part $0$ and part $1$, and each part contains $\aleph_1$ doublets (blocks with two points). Part $0$ also has a one-point block at stages $0$ and $1$, and part $1$ has one at stage $1$ only. The arrows, from each stage to itself and to both the others, are the functions that keep each point in its part, send each block into a block, and, with finitely many exceptions, send doublets one-to-one onto doublets, different ones to different ones. An entity at a stage assigns extensions to these arrows. They must be [[pinning|pinned down]] by countably many points, and [[symmetry-constraint|symmetric]] under the permutations of a stage that preserve its blocks and parts. The points are not individuals.

Above each stage there is an infinite tree: at every node, and at the stage itself, there are arrows $n=0,1,2,\ldots$ up to its children, and from every child there is a [[loops-and-returns|return]] to its parent. An entity has an extension at each node reached in this way, after any arrow between stages. Its extensions above a stage must again be determined by countably many blocks. Two entities are identified if their extensions agree at the arrows between stages and, above each, on a tree that contains with each of its nodes all but finitely many of the node's children; what is true throughout such trees is necessary. So this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]; compare [[return-forest]]. There is a single individual. Evaluation is at stage $0$. Individual constants denote the one individual and relational constants the universal relation.

*A member of the group Paired points at three stages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Weakly Inextensible Comprehension, □Finite Weak Rigidity. Fails 5-necessities are two-hat necessary, Vicinity.

An empty forecast preserves the ordinary comprehension test. A varying omission at the first children excludes infinite weakly rigid fields. The ordinary modal comparison survives on the very same stages.

*Write-up: [supported-predecessor-of-finite-defect-stages](supported-predecessor-of-finite-defect-stages.html). Address: `supported-predecessor-of-finite-defect-stages-extension-trees#excursions`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Analytic Necessitism.

Let $\sigma$ be the type at which a real number structure is possible. The antecedent of Analytic Necessitism at $\sigma$ is true. Its consequent would give a real number structure whose property $N$ of being a number is rigid. By Finite Rigidity $N$ would be finite. But its successor relation is a bijection between $N$ and the property of being a number other than zero, and no finite property is in bijection with a subproperty that omits one of its instances ([[finite-subrelations-and-minimal-instances]], part 2). So the instance at $\sigma$ fails. This is the reasoning of [[finite-rigidity-excludes-a-necessary-real-structure]], used here in a model where a real number structure is known to be possible.

*General argument `arguments/analytic-necessitism-finite-rigidity`. It requires that Finite Rigidity holds in the model, and at some object reachable from the evaluation point there is a real number structure at some type: as when, at that object, there are a countably infinite set $A$ of entities of one type $\tau$ and, for each subset of $A$, an entity of type $\tau t$ with that subset as its actual extension, such that every set of tuples of these entities is an actual extension. For then the $\{a\}$ for $a\in A$ serve as numbers, in the order of some enumeration, and all the subsets as reals. What is true at that object is possible at the evaluation point. Here: The type is $t$. For each set $B$ of natural numbers let the proposition $p_B$ be true after a sequence of moves just when, once each return has cancelled the entrance it undoes, the last entrance left is one with number in $B$. When $B$ and $C$ differ infinitely, $p_B\ne p_C$. Number the pairs $(n,s)$ with $s\subseteq\{0,\dots,n-1\}$, and for each set $A$ of natural numbers let $B_A$ be the set of numbers of the pairs $(n,A\cap\{0,\dots,n-1\})$; for different $A$ these differ infinitely, so the $p_{B_A}$ are different, one for each set of natural numbers. This makes no reference to blocks, so it is fixed by every symmetry, and every set of tuples of these propositions is an actual extension. Finite Rigidity follows from [[necessary-finite-weak-rigidity-r]], which is proved separately for this model. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Axiom of Infinity (type t), Infinity Schema (type t).

The Infinity schema at type $t$ holds, since for each $n$ there are $n$ different propositions at the evaluation object and identity is literal there. For the Axiom, let $\Phi$ be the entity of type $(tt)t$ whose actual extension is the set of properties with finite actual extension. The domains contain what closed terms with parameters define, so there is an entity $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, true of exactly the properties of properties that hold only of properties with finite actual extension. $W$ holds of $\mathbf 0_t$. If $W$ holds of $Y$ and $\operatorname{Suc}_tY$ holds of $X$, then for some $y$ that has $X$ the property $\lambda u\, .\,Xu\land u\ne y$ has $Y$, so its actual extension is finite; identity being literal, that of $X$ has just one member more; so $W$ holds of $\operatorname{Suc}_tY$. Hence $W$ holds of every finite cardinality, and none holds of $\lambda u\, .\,\top$, whose actual extension is infinite. Only the evaluation object is considered, so it does not matter how necessity is evaluated.

*General argument `arguments/axiom-of-infinity-infinitely-many-actual-propositions`. It requires that For $\sigma=e$ and $\sigma=t$, identity at type $\sigma$ is literal at the evaluation object, and some entity of type $(\sigma t)t$ there has as its actual extension exactly the entities of type $\sigma t$ there whose actual extensions are finite: as when every set of tuples is an actual extension at the evaluation object, or every set of tuples with a support of the kind the model requires, finiteness being preserved by every symmetry. This is finite-extension-properties-everywhere at the evaluation object alone, and it does not matter whether the model is literally an action model. Here: Identity is literal, and the actual extensions at the evaluation object are the sets of tuples with a support of the kind described; the symmetries preserve finiteness, so the set of properties with finite actual extension is one of them. It requires that There are infinitely many propositions at the evaluation world. Here: For each doublet of the stage, or of stage $0$ in the case of the root (one in the fixed set $B$, where there is one), there is the proposition true at the arrows that send its two points to one. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: In the version `supported`: For two doublets of stage 0, the propositions that the one and that the other has been collapsed. In the version `trees`: For two doublets of stage 0, the propositions that the one and that the other has been collapsed, at the stages and at the nodes above them. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object, by definition. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual at every object, by definition. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the universal relation of its type, which is the top element. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds B for pure sentences.

Let $\varphi$ be a closed pure sentence true at the evaluation point. Every world seen sees a world at which $\varphi$ is true, so $\Diamond\varphi$ is true at every world seen; that is, $\Box\Diamond\varphi$.

*General argument `arguments/pure-truths-recur-pure-b`. It requires that Every world seen from the evaluation point sees a world at which the same closed pure sentences are true as at the evaluation point: for instance one of the same object, or, where the later domains are ultrapowers, one of an ultrapower of that object. This is so in an action model if from the target of every arrow out of the evaluation object there is an arrow back to the evaluation object. (The model need not be an action model.) Here: From every node above a stage one can return to the stage, and each stage has arrows to stage 0. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: In the version `supported`: The proposition true at the arrows to stage 0 and false at $R$ and at the arrows to the other stages. Each stage has arrows to the others. In the version `words`: The proposition true at stage 0 and false at the words and at the other stages. Every world sees a stage, and each stage has arrows to the others. In the version `trees`: The proposition true at stage 0 and false at the other stages and at every node above a stage. From every node one can return to the stage, and each stage has arrows to the others. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A supported predecessor of finite-defect stages, 24 December 2026.
- **OpenAI via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Fixed pins for simultaneous witnesses and branching excursions over paired stages, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/supported-predecessor-of-finite-defect-stages.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
