# A tower of paired observations [Cantor base]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the sequence and predecessor. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the Cantor version. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the version with two returns.; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the sequence and predecessor, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the Cantor version, 24 December 2026.</p>

## Package

- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ □Atoms are self-atoms (type t).** Necessarily, every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ □Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

First define objects $H_0,H_1,\dots$. The object $H_{j+1}$ has two arrows, left and right, to $H_j$. At a relational type an entity of $H_{j+1}$ is any extension together with any two entities of $H_j$. So the arrows out of $H_j$ form a finite binary tree, followed by the arrows of $H_0$.

Next take an object, the *source*, with a family of exits to $H_j$ for each $j$, indexed by a compact space. The left and right arrows after an exit to $H_{j+1}$ are again exits, to $H_j$, with specified indices. An entity of the source is an extension together with a value at each exit that agrees with these identifications and is a continuous function of the index, where the set of values is given the discrete topology; the source may have further arrows, and then its entities have values there too. In each case there are isolated indices whose left and right indices differ, and others for which they are the same. Relational constants denote top.

The source is called $S$. There is one individual. The object $H_0$ has the shifts of sequences as its loops: an entity there is a sequence of extensions, and a loop drops an initial segment. The exits from $S$ to $H_0$ are indexed by Cantor space with one more isolated point, and values there must be constant sequences. At each later level add isolated indices, some with left and right indices taken from nearby pieces of ever finer partitions of the preceding space, and others with the two the same. The root $R$ has an arrow to $S$ and further isolated exits: copies dense around the exits of $S$, at which the values over $H_0$ may be any sequences, and exits comparing each added index with the index of $S$ near which it lies. Evaluate at $R$.

*A member of the group Paired observations at a limit, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails □Atoms are self-atoms (type t), □Atomicity (type t).

At $S$, no proposition confined to the exits indexed by Cantor space is an atom, since every nonempty open and closed set can be divided. The proposition true just at the exit with the added isolated index is an atom, but at $H_0$ it becomes the sequence that is constantly true, which can be divided.

*Write-up: [paired-cantor](paired-cantor.html). Address: `tower-of-paired-observations-construction-cantor#cantor-component`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the sequence and predecessor. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the Cantor version. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the version with two returns., 2026-12-24.*

### Fails Countable Boolean Completeness (type t).

Fix an exit $e$ from $S$ to $H_0$ with infinitely many isolated copies among the exits from $R$. These copies converge to $e$. Divide them into two infinite sets, and for each member of the first take the proposition true just after that copy and the shifts that follow it. An upper bound of this countable family is true after all these copies, hence by continuity after $e$, and hence after all but finitely many of the copies in the second set. Making it false after one of these gives a smaller upper bound. So the family has no least upper bound.

*Address: `tower-of-paired-observations-construction-cantor#omitted-nearby-exit`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds McKinsey.

From $R$ one can go to $S$ and from there to $H_0$. The values there of an entity of $S$ are constant sequences, which the shifts leave unchanged. So after this arrow every proposition of $R$ is settled: it is necessary or its negation is. If it is necessarily possible, it is therefore possibly necessary.

*Address: `tower-of-paired-observations-construction-cantor#settled-after-the-exits-of-s`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Weakly Rigid Power.

Let $F$ be weakly rigid at the starting point, with extension $E$. At an isolated exit the extension of $F$ consists just of the images of the members of $E$: otherwise the relation leaving out one other tuple there, and nothing elsewhere, would necessarily hold of each member of $E$ without being entailed by $F$. Compare an isolated exit whose left and right indices differ with a nearby one where they coincide. By continuity $F$ has the same extension at both, so every member of $E$ has the same value at the left index as at the right. So at each level all members of $E$ together take their limiting values, away from finitely many isolated indices. Hence any subset of $E$ also determines a continuous relation, and this is a weakly rigid subrelation of $F$. A weakly rigid subrelation at a later object is the image of the one determined by the members of $E$ sent into it. So the property of being a weakly rigid subrelation of $F$ is itself weakly rigid. In the version with returns, the added exits from which two others can be reached are used to show that these subsets have images in the ultrapower.

*Write-up: [tower-of-paired-observations](tower-of-paired-observations.html). Address: `tower-of-paired-observations-construction-cantor#comparisons`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Inextensible Comprehension, □Vanishing Actuality, Modal Well-Ordering.

For Inextensible Comprehension, given a relation take the one with the same actual extension and with nothing in its extension after any arrow except the identity. All the continuity conditions and identifications hold for it. Whatever its present members necessarily have, it entails, both now and later, so it is inextensible. In the same way there is a proposition true only at the present object. It is true, and false after every arrow other than the identity, which gives Vanishing Actuality. For Modal Well-Ordering choose one well-order of each domain and use it whenever that object is reached. The values at different exits to the same object are then equal, so the continuity conditions and identifications hold.

*Write-up: [tower-of-paired-observations](tower-of-paired-observations.html). Address: `tower-of-paired-observations-construction-cantor#ordinary-lifts`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Fails BF (type t).

Take an exit to $H_1$ whose left and right indices are the same. Every proposition of the starting point has the same truth value at both objects reached from there. But $H_1$ has a proposition true at the left one and false at the right. Consider the property of propositions that leaves out just that proposition after this exit and leaves out nothing elsewhere. Every proposition of the starting point necessarily has it, but it is not necessary that every proposition has it.

*Write-up: [tower-of-paired-observations](tower-of-paired-observations.html). Address: `tower-of-paired-observations-construction-cantor#repeated-child`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Holds Strong Atomicity.

Isolated exits are dense, so a relation with an instance anywhere has one at the starting point, at $S$ (or at $r$ in the version with returns), or at an isolated exit. Take that single tuple there and nothing elsewhere. An object is reached at most once in this way from a given exit, since of the left and right indices of an isolated exit at most one is isolated. So after any arrow the relation is still a single tuple or is empty, and it is a strong atom. In the version with returns, an object shared by several others is counted once, and a tuple in the actual extension at $r$ is still a single tuple after the entrance followed by the return.

*Write-up: [tower-of-paired-observations](tower-of-paired-observations.html). From the group *Paired observations at a limit*, shared argument `paired-observations-at-a-limit#isolated-atoms`. It requires that A relation that holds of one tuple at the evaluation object, at the source, or at an isolated exit, and of nothing elsewhere, becomes after any arrow a relation that holds of one tuple at one arrow, or of nothing. Here: Of the left and right indices of an isolated exit at most one is isolated, and nothing returns to an earlier object. In the version over Cantor space the relation can be chosen at one of the exits added at $R$, to hold at one place of a sequence only, and a shift moves that place or drops it. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: Take two of the isolated exits to $H_0$ (in the version over Cantor space, two of those added at $R$), and for each the proposition true just after it and after whatever follows it. Being true at a single isolated index, it is continuous. In the version over Cantor space its value there is the sequence that is constantly true, and shifts leave this unchanged; in the others $H_0$ sees only itself. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: At every object the actual extension of an entity may be any set of tuples, whatever its values at the exits; where $H_0$ has shifts, a constant sequence is an entity there. Take the universe itself, and a trivial group, at each object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At every object every set of tuples is the actual extension of some entity, and identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: At $H_0$ the propositions are all sequences of truth values. Every other object has an independent choice for each arrow to a copy of $H_0$, or, at $S$, for the infinitely many open and closed parts of Cantor space. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the identity of the object in question, or any world seen from there at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$ at that object, and so is not necessary.

*General argument `arguments/regained-truth-necessary-irrecoverability`. It requires that At some object that can be reached from the evaluation point there is a proposition as described in truth-regained-after-losses. Here: At $H_0$ take the proposition true at the even positions. After a shift to a later odd position the truth that the position was no later than it was is lost for good, and one more step makes the proposition true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: The object $H_0$ admits every sequence of truth values. Take one that alternates. After any shift a further one makes it true and another makes it false. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired observations and restoration of Barcan, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired observations over a Cantor set, 24 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired observations with two returns, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/tower-of-paired-observations.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
