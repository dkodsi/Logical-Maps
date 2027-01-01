# Paired sites with a common endpoint [root and final cluster]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **□Boolean Completeness.** Necessarily, every property of entities of a relational type has a greatest lower bound in that type.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ □5-necessities are two-hat necessary.** Necessarily, whatever is 5-necessary is two-hat necessary. In C this is the identity $\Box_5=\hat{\hat\Box}$.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

There are three *stages*, $-1$, $0$ and $1$. Each is a set of points in two parts, part $0$ and part $1$, and each part contains $\aleph_1$ doublets (blocks with two points). Part $0$ also has a one-point block at stages $0$ and $1$, and part $1$ has one at stage $1$ only. The arrows, from each stage to itself and to both the others, are the functions that keep each point in its part, send each block into a block, and, with finitely many exceptions, send doublets one-to-one onto doublets, different ones to different ones. An entity at a stage assigns extensions to these arrows. They must be [[pinning|pinned down]] by countably many points, and [[symmetry-constraint|symmetric]] under the permutations of a stage that preserve its blocks and parts. The points are not individuals.

There is a single individual. Individual constants denote it, and relational constants the universal relation.

After the stages come countably many further objects, with exactly one arrow from each of them to each other and from each stage to each of them. Before the stages comes a [[roots-and-entrances|root]] $R$ with one arrow to every other object and only the identity to itself. An entity at $R$ has an arbitrary extension at $R$ and at each of the final objects; its extension at each stage must be invariant under all the symmetries of that stage. An entity at a stage likewise has arbitrary extensions at the final objects. Evaluation is at $R$.

*A member of the group Paired points at three stages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □.2, □Inextensible Comprehension, □Weakly Rigid Power.

Amalgamate the finite defects to obtain the rigidity tests. The common end gives directedness. The proof treats the invariant entrance and the two final structures separately.

*Write-up: [paired-terminal](paired-terminal.html). Address: `paired-terminal-exit-invariant-cluster#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Second-Order Analytic Necessitism.

An entity of relational type may have any extensions at the final objects, the same for whichever object one starts from. For a set $A$ of final objects let the label of $A$, at a given relational type, be the relation that is universal at the arrows to members of $A$ and empty at all other arrows. Labels are fixed by all symmetries, and labels of different sets are different at every object, since every object sees all the final ones. So for any relation in the metatheory between labels there is an entity whose extension at every arrow consists of the images of the tuples so related, and no other tuples; it is rigid. Take disjoint families of labels for the natural numbers and for their sets, and the relations of this kind for the number structure and for membership. For each arity the property that holds, at every arrow, of the images of exactly these relations on the labelled numbers and sets is again an entity of the same kind; it is rigid, and it represents every relation on the structure. So the consequent of Second-Order Analytic Necessitism holds at every relational type. At type $e$ the antecedent is false, since there is a single individual at every object.

*Write-up: [paired-terminal](paired-terminal.html). Address: `paired-terminal-exit-invariant-cluster#case-invariant-cluster`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Transversal Choice, Vanishing Actuality. Fails Intensional Choice, □5-necessities are two-hat necessary.

Evaluation is at $R$, from which there is one arrow to each other object and none back. *Transversal Choice.* Every set of tuples is an actual extension at $R$, so a choice made in the metatheory is the actual extension of an entity. *Vanishing Actuality.* The proposition true at the identity of $R$ and at no other arrow is admitted; it is true and entails every truth, and it is false after every arrow that leaves $R$. *Intensional Choice fails.* Let $P$ hold, at the arrow to each stage, of the propositions that some symmetry of that stage moves, and at every other object of every proposition. This is admitted, being unchanged by the symmetries, and it is necessarily instantiated: at a stage the proposition that a given doublet is not collapsed is moved. If $Y$ entailed $P$ and necessarily had exactly one instance, its instance at a stage would be fixed by the symmetries, because the extension there of an entity of $R$ is; but no instance of $P$ there is fixed. *5-necessity and two-hat necessity.* At stage $0$ let $P$ be true except at arrows to stage $1$. It is 5-necessary and not two-hat necessary, by the argument given for the model that is evaluated at stage $0$; the objects after the stages make no difference, $P$ being true there. Since stage $0$ is reachable from $R$, 5-necessity does not necessarily imply two-hat necessity.

*Write-up: [paired-terminal](paired-terminal.html). Address: `paired-terminal-exit-invariant-cluster#case-invariant-cluster-invariant-terminal`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Boolean Completeness.

At a reachable object let $F$ be a property of entities of a relational type, with pin $S$. At other arrows take the union of the extensions of the instances of $F$. At an ordinary arrow $f$ take the union $Z(f)$ of the extensions $X(g)$ for all instances $X$ of $F$ and all $g\equiv_S f$. By the condition $Z$ is in the domain, and every instance of $F$ entails it. Let $Y$ be any entity entailed by every instance of $F$, and let $x$ be in $Z(f)$: say $x\in X(g)$, with $X$ an instance of $F$ and $g\equiv_S f$. Let $T$ be a pin of $Y$ and $U$ a pin of $X$, both including $S$. By the condition there are a symmetry $\pi$ fixing $S$ pointwise and an arrow $a$ with $a\equiv_T f$ and $a\pi\equiv_U g$. Then $x\in X(a\pi)$, that is, $x\in(\pi X)(a)$. Since $\pi$ fixes $S$, $\pi X$ is also an instance of $F$, so it entails $Y$ and $x\in Y(a)=Y(f)$. So $Z$ entails $Y$, and $Z$ is the least upper bound of $F$. (Choice may be used in finding the pins.)

*Write-up: [symmetric-integer-paired-stages](symmetric-integer-paired-stages.html). General argument `arguments/boolean-completeness-by-pin-amalgamation`. It requires that At every reachable object, the evaluation object included, one entity of a relational type entails another just when its extension at every arrow is included in the other's. The arrows out of the object are of two kinds, *ordinary* and *other*. The extensions of an entity at ordinary arrows form a table that has a pin, two arrows $f,g$ with $f\equiv_S g$ (they agree on $S$, and have the same target and labels) getting the same extension if $S$ is the pin, and that respects the symmetries of the arrows' targets. Conversely the admitted tables include, for every property $F$ of such entities in the domain that has a pin $S$, the table whose extension at $f$ is the union of the extensions $X(g)$, for $X$ in the actual extension of $F$ and $g\equiv_S f$, and likewise with intersections for unions. Any two pins are included in a third. The relation $\equiv_S$ is preserved by the symmetries of the target. The symmetries of the object act by precomposition, and those that fix a pin $S$ of a property leave its actual extension unchanged. Whenever $f\equiv_S k$ and $T,U$ are pins that include $S$, there are a symmetry $\pi$ of the object that fixes $S$ pointwise and an arrow $a$ with $a\equiv_T f$ and $a\pi\equiv_U k$. The extensions at other arrows are independent of those at ordinary ones, and may be any from a family closed under all unions and intersections. Here: Match shared intact images before separating doublets. Only finitely many defects remain. At the root and at the arrows to the final objects, pointwise unions and intersections suffice. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At a stage, for two doublets, the propositions that the one and that the other has been collapsed, both true at the final objects. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Any two arrows are followed by the one arrow to the sink, or in the version with a final cluster by the one arrow to a given final object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails Finite Rigidity.

The argument [[finite-rigidity-pinned-size-classes]] with propositions in place of individuals, which needs only infinitely many propositions and so applies with a single individual. Call an intension *codomain-constant* if its value at an arrow depends only on the arrow's codomain; transport keeps an entity codomain-constant with the same values, and a codomain-constant entity whose values are closed under the symmetries is in the domain. Let $V$ be the evaluation object. Transport by a symmetry $g$ of $V$ is a bijection of each domain at $V$, $g^{-1}$ undoing it. For a set $S$ of $n$ propositions at $V$, the disjunction $D_S$ of their haecceities has extension $S$ at $1_V$, identity being literal there; its transport by $g$ has extension $(D_S)_g$, which is the image of $S$ under transport by $g$ (a symmetric entity has $Y_{g}=g\cdot Y_{1}$), again of size $n$. So the $D_S$ with $|S|=n$, for different $n$, lie in different orbits of $G_V$ on entities of type $tt$, and since there are infinitely many propositions there are such $S$ of every finite size. For a set $A$ of positive integers let $Y_A$ be the codomain-constant intension of type $(tt)t$ whose value at an arrow into $V$ is the union of the $G_V$-orbits of the $D_S$ with $|S|\in A$, and $\varnothing$ at arrows into other objects: its values are closed under the symmetries, so it is in the domain, and the $Y_A$ are pairwise distinct. Let $C$ be the codomain-constant intension of type $((tt)t)t$ whose value at each arrow into $U$ is the set of codomain-constant entities of type $(tt)t$ in the domain at $U$; each of these is fixed by every transport, so $C$'s values are closed under the symmetries and $C$ is in the domain. $C$ is persistent, since transport keeps entities codomain-constant. It is inextensible: at a world $k$, every member $B$ of $C$ at a later world $mk$ is $(mk)\cdot Y$ for the codomain-constant $Y$ at $V$ with $B$'s values at the codomains reachable from $mk$'s codomain and $\varnothing$ elsewhere (in the domain, as $B$'s values are closed under the symmetries), and $k\cdot Y$ is a member of $C$ at $k$; so a tester necessarily true at $k$ of the members of $C$ there is true at $mk$ of $B$. So $C$ is rigid, with the infinitely many members $Y_A$ at $V$. It is not [[finite-relations|finite]] in the model: the codomain-constant intension true at each arrow of the cardinalities that hold, at the identity of its codomain, only of relations with finite extension there has values closed under the symmetries (transport by a symmetry carries a symmetric relation's extension at the identity bijectively onto that of its transport) and so is in the domain; it holds of $\mathbf 0$ and, identity being literal at $1_V$, is closed under successor there, so a finite cardinality holding of $C$ would give $C$ a finite extension. So Finite Rigidity fails at type $((tt)t)t$. No choice is used. In a model without symmetries this is [[finite-rigidity-codomain-constants-propositions]] one type higher; the point of the argument is that a symmetry requirement does not block it, since the symmetries preserve the sizes of finite extensions.

*General argument `arguments/finite-rigidity-invariant-proposition-classes`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: An intension whose extension at an arrow depends only on the arrow's target has an empty pin, and at a stage it is symmetric when its values are closed under the symmetries. At $R$ the extension at a stage must be closed under them too, and the other extensions are arbitrary. Identity is literal. It requires that There are infinitely many propositions at the evaluation world. Here: Propositions about which of the infinitely many objects after the stages an arrow leads to. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.*

### Holds Truths are ND-necessary, Vanishing Actuality.

Let $a$ be the proposition of the condition. It is true and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: The proposition true at the identity of $R$ alone is admitted, and no arrow leads back to $R$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr; clause for Vanishing Actuality, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Clause for Vanishing Actuality added, and the proof stated so as to give both. The Lean proof covers only the first clause.

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: The property that holds, at every arrow, of the properties with finite extension there depends only on the target of the arrow, and the symmetries preserve finiteness; so it is admitted at every object. Identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: Propositions about which of the infinitely many final objects an arrow leads to, false at all other arrows. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds .3.

Suppose .3 fails for $p$ and $q$: some world seen has $\Box p\land\neg q$ and some world seen has $\Box q\land\neg p$. Then $p$ is necessary at the first and $q$ at the second, but $p$ is false at the second and $q$ at the first, against the condition.

*General argument `arguments/nested-futures-dot-three`. It requires that For any two worlds seen from the evaluation point, and any two propositions $p$ and $q$ there: if $p$ is necessary at the first and $q$ at the second, then $p$ is true at the second or $q$ at the first. This is so if the worlds fall into places that form a line, each world seeing its own place and the later ones, where a proposition necessary at one world of a place is necessary at all worlds of that place. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: In the version `invariant-cluster`: From $R$ one sees $R$ itself, then the stages, which see one another, then the final objects, which see one another. A proposition of $R$ has one truth value at each of these objects, and they form a line of clusters. In the version `invariant-terminal`: From $R$ one sees $R$ itself, then the stages, which see one another, then the sink $T$. A proposition of $R$ has one truth value at each of these objects, and they form a line of clusters. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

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

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: That some truth is possibly impossible holds at $R$, where a proposition may be true there only. At a final object there is exactly one arrow in each direction between any two worlds seen, so every arrow is invertible and it is false for ever. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The proposition true at the arrows to one given final object and at no others. From every object there are arrows to it and to the other final objects. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired sites with a common terminal or final cluster, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/paired-terminal.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
