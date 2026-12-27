# Reserve markers [many objects]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

Let $I$ be an uncountable set and $A$ an uncountable abelian group. The markers are the pairs in $I\times A$, and for $b\in I$ the markers $(b,x)$ form a block. A cut is a set of markers that lies within finitely many blocks. There is one object, with one individual, and the arrows are the cuts, composed by union.

$G$ consists of the permutations of the markers that send $(b,x)$ to $(\pi b,x+z_b)$, for a permutation $\pi$ of $I$ and elements $z_b$ of $A$; they are not arrows, but they act on the cuts. The support points are the markers, and supports are countable. More exactly, a relational entity assigns an extension to each cut, and it is admitted if there is a countable set $C$ of markers such that its extension at a cut $D$ depends only on $D\cap C$ and is unchanged by the permutations that fix every member of $C\setminus D$. Evaluate at the empty cut. The individual constants of Σ denote the individual, relational constants the top elements.

Now take countably many objects, each like the one described, with an arrow from every object to every object for each cut. The set $C$ must serve for the arrows to all the objects at once.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails BF (type t).

Let $u$ and $v$ be markers of one block. Let $F$ hold, at a cut that contains $u$ and not $v$, of the propositions that are not changed by first deleting $u$, that is, whose truth value at $D\cup\{u\}$ is their value at $D$ for each cut $D$; and at every other cut let it hold of every proposition. $F$ depends only on which of $u$ and $v$ have been deleted. If $u$ has been deleted and $v$ has not, a permutation of the kind considered that fixes $v$ fixes every marker of its block, so it fixes $u$, and it leaves the extension of $F$ unchanged. So $F$ is admitted, with $\{u,v\}$ as its set $C$. Every proposition $p$ of the evaluation point necessarily has $F$: once $u$ has been deleted, deleting it again changes nothing. But after the cut $\{u\}$ the proposition that $u$ is deleted by the cuts that follow does not have $F$. So the Barcan formula fails at type $t$. With many objects the same holds, with $F$ the same at each.

*Address: `reserve-markers-plain-heads-multiple#propositions-unchanged-by-a-deletion`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Intensional Choice, □Axiom of Infinity (type t). Fails Transversal, Relational Choice, Axiom of Infinity (type e).

*Intensional Choice.* Let $P$ be necessarily instantiated, depending on the countable set $C$, and let $C'$ add to $C$ one marker in each of countably many new blocks. At a cut $D$ take any instance of $P$. It is fixed by the permutations that fix some countable set of markers, and this set touches countably many blocks. A permutation that fixes the markers in $C\setminus D$ moves the other blocks among these into the new ones that $D$ has left alone, infinitely many of them, as $D$ lies within finitely many blocks. A permutation that fixes one marker of a block fixes the whole block; so there is an instance of $P$ at $D$ that is fixed by all the permutations fixing $C'\setminus D$. Choose one such instance for each set $D\cap C'$, and let $Y$ have it as its only instance at $D$. Then $Y$ is admitted, with the set $C'$, it entails $P$ and necessarily has exactly one instance. With several objects choose separately for each; with priorities choose separately for each priority and column below the bound; at the further model, where every extension is admitted, choose as one likes. This applies after every arrow. *The Axiom of Infinity at $t$*: the propositions that a given marker has not been deleted are infinitely many everywhere, except in the further model, where the propositions about the priority are, and the property of having a finite extension is admitted. It fails at type $e$, as there is one individual. *Relational Choice* fails: relate a property of propositions to each of its instances, and one with none to every proposition. A functional relation entailing this would depend on a countable set $C$. Let $b$ and $c$ be blocks that $C$ does not touch, and $p$ and $q$ the propositions that a marker of the one, and that the corresponding marker of the other, has not been deleted. A permutation that exchanges the two blocks fixes $C$ and the property of being $p$ or $q$ and exchanges $p$ with $q$. *Transversal* fails. For a block $b$ let $U_b$ be the set of propositions, for the markers $u$ of $b$, that $u$ has not been deleted. Properties of propositions with the same extension form the classes of an equivalence relation. A transversal of these would be fixed by the permutations fixing some countable set; let $b$ be a block that this set does not touch. The property $Z$ that the transversal selects with extension $U_b$ would be fixed by all the permutations that move the markers of $b$ by adding an element of $A$. But let $C$ be a countable set for $Z$. As $A$ is uncountable, some such permutation takes the part of $C$ in $b$ to a disjoint set, and the image of $C$ serves for $Z$ as well. Deleting the markers of $C$ in $b$ changes nothing about $Z$, as they do not belong to the second set; and by the first set, after that deletion the extension of $Z$, still $U_b$, is unchanged by the permutations that exchange $b$ with a block that $C$ does not touch. That is false.

*Write-up: [reserve-markers](reserve-markers.html). Address: `reserve-markers-plain-heads-multiple#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □Atomlessness, No Contingency (signature Σ), Necessity of Second-Order Analysis. Fails McKinsey.

*Atomlessness.* A proposition other than $\bot$ depends on a countable set $C$ of markers. Whether a marker outside $C$ has been deleted divides it, since the marker may be deleted or left without affecting $C$. *No Contingency.* A closed sentence has the same truth value at every world: the constants denote the single individual and the top elements, and what follows any world is the same as what follows the first, up to the permutations and, with several objects, up to an exchange of the objects. *Second-order analysis.* The parts of a real number structure are fixed by the permutations that fix some countable set. These fix zero, so each number, and so each real; so every relation on the numbers and reals is an actual extension, and every real number structure is standard. *McKinsey fails.* Take one marker in each of countably many blocks. Any cut contains finitely many of them. That the number deleted is even is a proposition, depending on this countable set, which can be made true and made false after any cut.

*Write-up: [reserve-markers](reserve-markers.html). Address: `reserve-markers-plain-heads-multiple#case-single-multiple-priorities`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □.2.

*Without the further model*: any two cuts are followed by their union, and with several objects by one that leads to the same object, so any two worlds have a common later world, and .2 is necessary. *With the exit*: in the further model an arrow with priority $0$ replaces whatever priority is present, unless that is $0$, and no later arrow changes it. So if $\Diamond\Box p$ holds at a world there whose priority is not $0$, arrows with priority $0$ make $p$ true in a set of columns that belongs to the ultrafilter; and this cannot be so for $p$ and for $\neg p$. At a world with priority $0$ nothing can change. So .2 holds in the further model. Now suppose $\Diamond\Box p$ and $\Diamond\Box\neg p$ at a world outside it. From every world outside there is an arrow into the further model, and what an entity becomes there does not depend on the cuts and priorities that went before. So $p$ and $\neg p$ would both be necessary at its first point, which is impossible.

*Write-up: [reserve-markers](reserve-markers.html). Address: `reserve-markers-plain-heads-multiple#case-single-multiple-exit`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □Countable Boolean Completeness.

Let countably many relations of a given type be given after some cut. Each depends on a countable set of markers. Take the union $C$ of these sets, and at each cut and object the union of the extensions. Permutations fixing $C\setminus D$ leave each of the extensions at $D$ unchanged, and so their union; so it is an admitted relation, and it is the least upper bound. What counts as countable in the model is countable: the numerals and the property of having a finite extension are unchanged by all the permutations, so the finite cardinalities are the standard ones. So Countable Boolean Completeness is necessary.

*Write-up: [reserve-markers](reserve-markers.html). Address: `reserve-markers-plain-heads-multiple#case-single-multiple`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Second-Order Analytic Necessitism. Fails Truths are ND-necessary.

*Truths need not be ND-necessary.* Let $p$ be true at the arrows to the present object and at no others. For any true $q$ and an arrow to another object, take any $r$ true there. The arrow back with the empty cut makes $q$ true again, and after it the arrow with the empty cut to the other object makes $r$ true again. So $q$ is ND-possible at that object, where $p$ is false, and no $q$ witnesses the ND-necessity of $p$. *Second-Order Analytic Necessitism.* At any relational type, for each set $A$ of objects take the relation that is universal at the arrows to members of $A$ and empty at the others. These are continuum many, no cut or arrow changes them, distinct ones stay distinct, and the permutations fix them. So for any relation in the metatheory between them there is an entity whose extension at every world is that relation; it is rigid. Take disjoint sets of these entities for the natural numbers and for their sets, with the relations of this kind for the number structure and for membership. The property that holds at every world of exactly the relations of this kind of a given arity, on these numbers and sets, is also of this kind, and represents every relation on the structure. So the consequent holds at every relational type. There is one individual, so at type $e$ the antecedent is false.

*Write-up: [reserve-markers](reserve-markers.html). Address: `reserve-markers-plain-heads-multiple#case-multiple`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: For two markers $u$ and $v$ let $p$ be the proposition that $u$ has been deleted and $q$ the proposition that $v$ has been deleted, both taken to be true after the arrow to the further model where there is one. What is deleted stays deleted, whatever else happens, so each is true at every later world once it is true; and a cut can delete either marker and not the other. In the versions with priorities, where worlds are compared up to finitely many columns, $p$ and $q$ do not depend on the priority or the column. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual, by definition. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is a single individual, by definition. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: In the version `multiple`: Take $p$ to say that one is at the first object. Go to the second by cutting a marker that has not been cut: the truth that it has not been cut is lost for good, and by going back one makes $p$ true again. In the version `single`, `priorities`: Choose markers $c_0,c_1,\dots$, one from each of infinitely many blocks. As a cut lies within finitely many blocks, only finitely many of them are ever cut; let $p$ say that their number is even. Cut one more: the truth that it has not been cut is lost for good, and by cutting another one makes $p$ true again. In the version `exit`: Choose markers $c_0,c_1,\dots$, one from each of infinitely many blocks. As a cut lies within finitely many blocks, only finitely many of them are ever cut; let $p$ say that their number is even and that the exit has not been taken. Cut one more: the truth that it has not been cut is lost for good, and by cutting another one makes $p$ true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/reserve-markers-plain.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
