# Switched pairs on a reverse sequence [cluster]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Strong Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation.
- **□BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **¬ Everything Entails Its ND-Necessity.** Every proposition entails that it is ND-necessary.
- **¬ □Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ □Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

Each member is built from a full action model by cutting down its domains by support under a group $G$ that acts on it from outside its category. $G$ acts on the individuals at each object, and on the objects and arrows (in most members trivially), commuting with composition and with the arrows' action on the individuals; so a symmetry changes no accessibility. $G$ then acts on the entities of the full action model, type by type, commuting with transport. An entity is supported by a set $P$ of support points if every member of $G$ that fixes $P$ pointwise fixes it. The domains hold the entities with a small support (finite unless the member says otherwise), the support being required in some members only of an entity's extensions at certain arrows, subject to any further restriction the member gives. In a few members $G$, or what counts as a small support, varies from object to object. Unlike the [[symmetric-ideally-full|symmetric ideally-full models]], where a symmetry $g$ is itself an arrow and sends a tagged tuple $\langle\bar x,h\rangle$ to $\langle g\bar x,g\circ h\rangle$, here a symmetry that fixes the objects moves a tuple without moving the arrow it is tagged at.

The worlds are $U$, then $R$, then $T_n$ for each natural number $n$, where $T_n$ sees $T_m$ just in case $m\le n$. There is one arrow from each world to each world it sees. The individuals at $U$ and at $R$ form a set $A$ of the size of the continuum, with a designated member $a$; at $T_n$ there is also a countably infinite set $D_n$, in which two members are marked. Arrows fix the members of $A$, and arrows from $T_n$ to an earlier-numbered world send $D_n$ to $a$.

A relational entity assigns an extension to each world seen. The group and the supports depend on the world, and the groups fix all worlds. At $T_n$ an entity must be unchanged by the permutations of $D_0,\ldots,D_n$ that fix some finite set. At $R$ it must be unchanged when the marked pairs are exchanged at any set of worlds $T_n$ outside some finite set. At $U$ its extension at $U$ is arbitrary, the rest must be an entity of $R$, and for some $N$ each extension at a $T_n$ must have a finite support that contains no member of a marked pair in $D_m$ with $m\ge N$. Individual constants of Σ denote $a$ and relational constants the top elements. Evaluate at $U$.

After all the $T_n$ there is a countably infinite set of further worlds that all see one another. Their individuals are those in $A$, and every assignment of extensions to them is admitted, whatever is assigned to the other worlds.

*A member of the group Action models supported under an external group, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Boolean Completeness (type t).

At every world a proposition is a truth value for each world seen. The permutations and exchanges move only individuals, so they impose no condition on propositions, and neither does the condition imposed at $U$. So every set of worlds seen is a proposition, and any class of propositions has its union as least upper bound and its intersection as greatest lower bound.

*Address: `switched-line-end-cluster#every-set-of-worlds-is-a-proposition`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Everything Entails Its ND-Necessity.

Let $p$ be the proposition of $U$ true at one world $w$ of the cluster and nowhere else. It is true at $w$. But any $q$ true at $w$ is possible at every other world of the cluster, since $w$ is seen from there, and $p$ is false there. So $p$ is not ND-necessary at $w$, and $p$ does not entail its own ND-necessity.

*Address: `switched-line-end-cluster#worlds-of-the-cluster`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Intensional Choice, Transversal Choice, □.3, □Strong Atomicity, □BF (type t), □Axiom of Infinity (type e). Fails □Intensional Choice.

*Intensional Choice* fails at $R$. Let $P$ hold there of $a$ at $R$ and at each $T_n$ of the two individuals marked there. Exchanging marked pairs does not change it. If $Y$ entailed $P$ and necessarily had exactly one instance, it would hold at each $T_n$ of just one of the two, and the exchange at any one world $T_n$ would change it; but it must be unchanged by the exchanges outside some finite set. It holds at $U$. Let $P$ be necessarily instantiated at $U$, and let $N$ be the number that the condition on entities of $U$ gives for it. Choose one instance at $U$ and one at $R$. At $T_n$ take any instance; its finite support may contain marked members of $D_m$ with $N\le m\le n$, but some permutation of $D_m$ that fixes the support of $P$ there moves them to unmarked ones. So there is an instance whose support avoids these pairs, and the property $Y$ whose only instance at each $T_n$ is one so chosen satisfies the condition with the same $N$. *Transversal Choice* holds at $U$, since every set of tuples is an actual extension there. *.3*: of any two worlds one sees the other. *Strong Atomicity*: at every world, for any one world seen and one tuple there, the relation that holds of that tuple at that world and of nothing at any other is admitted. After an arrow it is again such a relation, or it is empty; so it is a strong atom, and every relation that is not empty is entailed by one. *Barcan at $t$*: the conditions restrict only the tuples, so every set of worlds seen is a proposition, and every proposition of a later world is the image of one of the present world. *The Axiom of Infinity at $e$*: there are infinitely many individuals everywhere, and the property of having a finite extension is admitted, being unchanged by all the permutations.

*Write-up: [switched-chain](switched-chain.html). Address: `switched-line-end-cluster#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Second-Order Analytic Necessitism, □Axiom of Infinity (type t).

Every world sees the infinitely many worlds of the cluster, and every set of worlds seen is a proposition. So there are infinitely many propositions everywhere, and as the property of having a finite extension is admitted the Axiom of Infinity at type $t$ is necessary. *Second-Order Analytic Necessitism.* At type $e$ let the labels be the members of $A$, which are continuum many. At each relational type let the label of a set of worlds of the cluster be the relation that is universal at those worlds and empty at all others. Labels are the same at every world, different labels stay different, since every world sees the whole cluster, and all the permutations and exchanges fix them. So for any relation in the metatheory between labels there is an entity whose extension at every world consists of exactly the tuples so related; it is rigid. Take disjoint sets of labels for the natural numbers and for their sets, and relations of this kind for the number structure and for membership. The property that holds, at every world, of exactly these entities of a given arity on the labelled numbers and sets is again of this kind, and it represents every relation on the structure. So there is, at every type, a structure that is necessarily a real number structure, with represented powers of every arity.

*Write-up: [switched-chain](switched-chain.html). Address: `switched-line-end-cluster#case-cluster`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Analytic Necessitism.

*Withdrawn 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after the report of a subagent (M6): Analytic Necessitism and its second-order form are schemas, one sentence for each type $\sigma$, and hold only if every instance does. The argument builds a rigid real number structure at the type $\tau$ of the condition alone, so it proves only that instance. The instances at other types are not settled by it, and at the base types they can fail: in a one-object model the only propositions fixed by every arrow are $\bot$ and $\top$, so constant intensions cannot carry a rigid continuum at type $t$, and where arrows collapse individuals none is possible at type $e$ (as in the graded-maps models, whose own argument refutes the instance at $e$ and so conflicted with this one). The construction is kept: it still gives the instance at its type, and with it, by categoricity across types ([[real-structures-isomorphic]]), the necessity of every (second-order) analytical sentence at every type, which other arguments already record.*

Let $v$ be the evaluation object and $\tau$ and the $Y_A$ as in the condition: codomain-only intensions in the domain, continuum many and pairwise distinct at every reachable object, whose transport along an arrow into an object is the like intension there; and for any set $T$ of tuples of them the codomain- only intension with value $T$ at an object is in the domain. Carry the natural numbers and the sets of natural numbers onto the $Y_A$ at $v$ and take as numbers, successor, reals and membership the codomain-only intensions with the corresponding values at each object. Along every arrow the structure goes to an isomorphic one at the target, which is a real number structure there, every set of its numbers being the set of members of one of its reals. So the structure is rigid, with necessarily distinct numbers and reals, and necessarily a real number structure: the consequent of Analytic Necessitism holds, and so does the principle. (The withdrawn analytic- necessitism-exact-collapses-symmetric built such a structure for its antecedent.)

*General argument `arguments/analytic-necessitism-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At every world take the members of $A$, which are continuum many individuals. All the permutations and exchanges fix them, and so do the arrows, so any set of $k$-tuples of them is the extension at that world of an admitted relation, one that is empty at the other worlds. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: There is one arrow from a world to each world it sees, and of any two worlds one sees the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □Truths are 5-necessary.

Let $X$ be the operator of the condition. We check that, at every arrow $k$, it is N, K and B, as an S5 operator must be. If $k$ is in the class on which $X$ holds just of the true propositions, all three are trivial, since each $X$-claim is evaluated at $k$ alone. Otherwise $X$ holds at $k$ of the propositions true at every invertible arrow out of the target $U$. If $m$ out of $U$ is invertible, $m\circ k$ is not in the class either, since $k=m^{-1}\circ(m\circ k)$ and the class is closed under following by invertible arrows. $X$ holds at $k$ of whatever is necessary, distributes over the conditional, and holds only of truths, identities being invertible. Suppose $X$ does not hold of $q$ at $k$, because $q$ is false at an invertible $n$. For invertible $m$ out of $U$, $n\circ m^{-1}$ is invertible and $q$ is false at $(n\circ m^{-1})\circ m$, so $X$ does not hold of $q$ at $m\circ k$; thus $X$ holds of $\neg Xq$. Now if $r$ is true at $k$, $X$ does not hold of $\neg r$, so it holds of $\neg X\neg r$: this is B. So $X$ is an S5 operator, necessarily. Now let $V$ be the object and $p$ the proposition of the condition. At $V$, $p$ is true but $X$ does not hold of it, so it is not necessary under every S5 operator. So at some object reached from the evaluation object not every truth is 5-necessary.

*General argument `arguments/five-necessity-isomorphism-somewhere`. It requires that At the evaluation object, or at the target $V$ of some arrow out of it, some proposition in the domain is true at the identity and false at an invertible arrow out of $V$, and the domain at $V$ contains the operator that holds, at each arrow $k$, of the propositions at the target $U$ of $k$ that are true at every invertible arrow out of $U$. (On some class of arrows that is closed under following by invertible arrows and does not contain the identity, it may instead hold just of the true propositions.) Where the model is an ultraproduct or is obtained by compactness, this is asked of the models it is obtained from; in other models that are not literally action models, the invertible arrows are those that act on entities and have an inverse. Here: The worlds of the final cluster all see one another, with one arrow between any two, so every arrow among them is invertible, and every assignment of extensions to them is admitted. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Truths are ND-necessary, Vanishing Actuality.

Let $a$ be the proposition of the condition. It is true and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: The proposition true at $U$ alone is admitted, and no other world sees $U$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr; clause for Vanishing Actuality, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Clause for Vanishing Actuality added, and the proof stated so as to give both. The Lean proof covers only the first clause.

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: The property that holds, at every world, of the properties with finite extension there is unchanged by all the permutations and exchanges, so its extensions have empty supports and it is admitted at every world. Identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: Every set of worlds seen is a proposition, and every world sees the infinitely many worlds of the cluster. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: That some truth is possibly impossible holds at $U$, where a proposition may be true there only. In the final cluster every arrow is invertible, so there it is false for ever. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: The proposition true at $U$ and at one given world $w$ of the cluster. From $U$ and from $w$ one can go to another world of the cluster and from there to $w$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Necessity of Second-Order Analysis.

Let $v$ be reachable from the evaluation point. If every type is finite at $v$ there is no real number structure there, a real number structure having the infinitely many distinct numbers $0$, its successor, and so on. Otherwise let $D$ be as in the condition. Carry the natural numbers and the sets of natural numbers into $D$ by an injection: the numbers, zero, successor, reals and membership are sets of tuples from $D$, so extensions at $v$ of entities there, which form a real number structure $\mathfrak R^*$ at $v$, its fullness and the leastness of its numbers being tested against properties whose extensions among its numbers are all the sets of them. Its second-order quantifiers, applied to tuples from $D$, range over all relations on $D$, so for each second-order analytical sentence $A$, $A(\mathfrak R^*)$ holds at $v$ iff $A$ is true of the natural numbers with all their sets under full semantics. Any real number structure $\mathfrak R$ at $v$, of any type, is isomorphic to $\mathfrak R^*$ by relations in the domain there (Background, [[real-structures-isomorphic]], a theorem of C), and $A(\mathfrak R)\leftrightarrow A(\mathfrak R^*)$ is a theorem of C given such an isomorphism, relations on the one structure being carried to the other by comprehension. So at every reachable object every real number structure satisfies exactly the second-order analytical sentences true of the natural numbers with all their sets, and each instance $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R) \to A(\mathfrak R)$ or $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ of the Necessity of Second-Order Analysis holds, with the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis. The choice of the injection needs no choice principle, $D$ having the cardinality of the continuum.

*General argument `arguments/second-order-analysis-full-continuum`. It requires that At every object $v$ reachable from the evaluation point, either every type has finitely many entities at $v$, or there is a set $D$ of continuum many entities of one type at $v$ such that, for each $k\ge1$, every set of $k$-tuples from $D$ is the extension at $v$ of an entity in the domain there. Here: At every world take the members of $A$, which are continuum many individuals. All the permutations and exchanges fix them, and so do the arrows, so any set of $k$-tuples of them is the extension at that world of an admitted relation, one that is empty at the other worlds. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The proposition true at one given world of the cluster and nowhere else. Every world sees that world and the others of the cluster. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Irrecoverability.

Let $p$ be true at a world $u$ that can be reached. Among the ranks of $u$ and of the worlds seen from it at which $p$ is true there is a least one, $r$; let $w$ be such a world of rank $r$. Let $q$ be any proposition true at $w$. If from $w$ one sees a world at which $p$ is false, and from there a world $x$ at which $p$ is true, then $x$ has at most the rank of $w$, and at least the rank $r$; so it has the same rank as $w$, and $q$ is possible at $x$. Thus every truth $q$ at $w$ is such that $\Box(\neg p\to\Box(p\to\Diamond q))$. So Irrecoverability holds for $p$ at $u$. As $u$ was arbitrary, it is necessary. In an ultraproduct, each factor satisfies this sentence, and so the ultraproduct does.

*General argument `arguments/well-founded-layers-irrecoverability`. It requires that The evaluation point and the worlds that can be reached from it have ordinals as ranks. A world never sees one of higher rank. And if a world $w$ sees a world $v$ of the same rank, then every proposition true at $w$ is possible at $v$, as it is if the arrow from $w$ to $v$ has a left inverse. The usual case: finitely many objects, or clusters of objects, passed in one order, with invertible loops. (The model need not be an action model. If it is an ultraproduct, this is required of each factor.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Give the worlds of the final cluster rank 0, $T_n$ rank $n+1$, $R$ rank $\omega$ and $U$ rank $\omega+1$. There is one arrow from each world to each world it sees, so the arrows within the cluster are invertible. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Intensional Choice can fail further along a line, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/switched-line.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
