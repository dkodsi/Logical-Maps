# A tower of paired observations [preceding site]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the sequence and predecessor. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the Cantor version. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the version with two returns.; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the sequence and predecessor, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the Cantor version, 24 December 2026.</p>

## Package

- **□Strong Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **¬ □BF (type t).** Necessarily, if every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Self-atoms are strong atoms (type t).** Every self-atom is a strong atom.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

First define objects $H_0,H_1,\dots$. The object $H_{j+1}$ has two arrows, left and right, to $H_j$. At a relational type an entity of $H_{j+1}$ is any extension together with any two entities of $H_j$. So the arrows out of $H_j$ form a finite binary tree, followed by the arrows of $H_0$.

Next take an object, the *source*, with a family of exits to $H_j$ for each $j$, indexed by a compact space. The left and right arrows after an exit to $H_{j+1}$ are again exits, to $H_j$, with specified indices. An entity of the source is an extension together with a value at each exit that agrees with these identifications and is a continuous function of the index, where the set of values is given the discrete topology; the source may have further arrows, and then its entities have values there too. In each case there are isolated indices whose left and right indices differ, and others for which they are the same. Relational constants denote top.

The source is called $S$. Start with the version having convergent sequences, and add a root $R$ with an arrow to $S$. For each exit from $S$ to $H_j$ add a sequence of new exits from $R$ to $H_j$, independent of one another and of their left and right continuations. An entity of $R$ is an extension at $R$, an entity of $S$, and a value at each new exit, where each sequence of values is eventually equal to the value at the exit from $S$ to which it belongs. Evaluate at $R$.

*A member of the group Paired observations at a limit, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Strong Atomicity. Fails □BF (type t).

At every object, a relation with an instance somewhere is entailed by one with a single tuple at a single isolated place, and after any arrow that relation still has a single tuple or none. The object $S$ is $R$ or can be reached from it, and the Barcan Formula fails there, because of the exits whose left and right indices coincide.

*Write-up: [tower-of-paired-observations](tower-of-paired-observations.html). Address: `tower-of-paired-observations-construction-predecessor#finite-trees`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the sequence and predecessor. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the Cantor version. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the version with two returns., 2026-12-24.*

### Holds BF.

Every entity of an object reached by one of the new exits is the value there of an entity of $R$, since the value at one new exit can be changed freely. So a property that everything at $R$ necessarily has holds of everything after each new exit. By convergence it also holds of everything after the exit from $S$ that these approximate.

*Write-up: [tower-of-paired-observations](tower-of-paired-observations.html). Address: `tower-of-paired-observations-construction-predecessor#restoration`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the sequence and predecessor. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the Cantor version. GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, for the version with two returns., 2026-12-24.*

### Fails Countable Boolean Completeness (type t).

For each $n$ let $p_n$ be the proposition true just after the exit from $S$ to $H_0$ with index $2n$; at $R$ let it be true also at the new exits that approximate this one. The $p_n$ form a countable family. An upper bound $z$ is true at every even index, hence by continuity at $\infty$, and hence at all large enough indices. Make $z$ false at one large odd index, and at $R$ also at the new exits that approximate it. The result is a smaller upper bound. So the family has no least upper bound.

*Address: `tower-of-paired-observations-construction-predecessor#omitted-late-index`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Axiom of Infinity (type t).

At $S$ and at $R$ a proposition may be true at any finite set of the exits with finite index and false elsewhere, so there are infinitely many propositions. Every set of tuples is the actual extension of some entity there, in particular the set of the properties of propositions with finite extension. So no finite property has every proposition as an instance.

*Address: `tower-of-paired-observations-construction-predecessor#infinitely-many-exits`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Inextensible Comprehension, □Vanishing Actuality, Modal Well-Ordering.

For Inextensible Comprehension, given a relation take the one with the same actual extension and with nothing in its extension after any arrow except the identity. All the continuity conditions and identifications hold for it. Whatever its present members necessarily have, it entails, both now and later, so it is inextensible. In the same way there is a proposition true only at the present object. It is true, and false after every arrow other than the identity, which gives Vanishing Actuality. For Modal Well-Ordering choose one well-order of each domain and use it whenever that object is reached. The values at different exits to the same object are then equal, so the continuity conditions and identifications hold.

*Write-up: [tower-of-paired-observations](tower-of-paired-observations.html). Address: `tower-of-paired-observations-construction-predecessor#ordinary-lifts`. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Holds Strong Atomicity.

Isolated exits are dense, so a relation with an instance anywhere has one at the starting point, at $S$ (or at $r$ in the version with returns), or at an isolated exit. Take that single tuple there and nothing elsewhere. An object is reached at most once in this way from a given exit, since of the left and right indices of an isolated exit at most one is isolated. So after any arrow the relation is still a single tuple or is empty, and it is a strong atom. In the version with returns, an object shared by several others is counted once, and a tuple in the actual extension at $r$ is still a single tuple after the entrance followed by the return.

*Write-up: [tower-of-paired-observations](tower-of-paired-observations.html). From the group *Paired observations at a limit*, shared argument `paired-observations-at-a-limit#isolated-atoms`. It requires that A relation that holds of one tuple at the evaluation object, at the source, or at an isolated exit, and of nothing elsewhere, becomes after any arrow a relation that holds of one tuple at one arrow, or of nothing. Here: Of the left and right indices of an isolated exit at most one is isolated, and nothing returns to an earlier object. In the version over Cantor space the relation can be chosen at one of the exits added at $R$, to hold at one place of a sequence only, and a shift moves that place or drops it. By GPT-6.3 Astra (OpenAI) in separate sessions, prompted by Daniel Kodsi, 2026-12-25.*

### Fails Analytic Necessitism.

Let $V$ be the object of the condition, with finitely many entities of every type, and let a real number structure exist at the evaluation point. It is possible, so the antecedent of Analytic Necessitism holds. Any structure that is necessarily a real number structure would be one at the worlds into $V$, where every type is finite, but a real number structure has infinitely many numbers. So the consequent fails.

*General argument `arguments/analytic-necessitism-finite-object`. It requires that Some object reachable from the evaluation point has finitely many entities of every type, and there is a real number structure at the evaluation point. Here: Every type is finite at $H_0$, as under finite-types-somewhere. At $S$ and $R$ any set of tuples may be an actual extension, and for each set of natural numbers there is a proposition true at the exits of index 1 to $H_{j+1}$ for just the $j$ in the set, and at no other exits (except, at $R$, at the new exits that approximate these). So there is a real number structure of propositions there. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: $H_0$ is an extensionalist sink with one individual, so every type is finite there. With two returns, $H_0$ sees only itself and $r$, with finitely many arrows and one individual, and every type is again finite. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The object $H_0$ sees only itself and has two propositions. Take $n=2$. With two returns, $H_0$ sees only itself and $r$, which have 32 and four. Take $n=32$. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: Let $p_n$ be true only at the exit from the evaluation object to $H_0$ of index $2n$ (in the second version, of index $2n$ in one of the sequences of new exits). The value of an admitted entity at index $i$ is its value at the limit for all large $i$, so a proposition entailed by every $p_n$ is true at the exit of index $2m+1$ for some $m$; let $r$ be true there only. The proposition is false at the exits to every $H_{j+1}$, apart from what the identifications of left and right continuations require there, and this too is constant for large indices. Any set of tuples may be the actual extension of an admitted entity here, so the property and the pairing with numerals are in the domain. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □McKinsey, McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary, and in particular true.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: The object $H_0$ sees only itself, and there is an arrow to it from every object. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: Take two of the isolated exits to $H_0$ (in the version over Cantor space, two of those added at $R$), and for each the proposition true just after it and after whatever follows it. Being true at a single isolated index, it is continuous. In the version over Cantor space its value there is the sequence that is constantly true, and shifts leave this unchanged; in the others $H_0$ sees only itself. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: The object $H_0$ sees only itself and has two propositions. At $S$ and $R$ there are infinitely many, since a proposition may be true at any finite set of the exits with finite index and false elsewhere. With two returns, take $H_0$ itself, which has 32 propositions, and $r$, which has four; nothing else can be reached from them. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Fails Self-atoms are atoms (type t), Self-atoms are strong atoms (type t).

Let $p$ be true at exactly $k$ and $k'$. It is a possible proposition. At $k$ it becomes the proposition true at the arrows $m$ with $m\circ k\in\{k,k'\}$, that is, at the identity alone; this is an atom there. Likewise at $k'$. So wherever $p$ is true it is an atom, and $p$ is a self-atom. But $\{k\}$ entails $p$, is not the bottom proposition and is not entailed by $p$. So $p$ is not an atom, and so not a strong atom, since it entails neither $\{k\}$ nor its negation.

*General argument `arguments/isolated-incomparable-arrows`. It requires that Out of the evaluation object there are two distinct arrows $k$ and $k'$, neither of the form $m\circ k'$ or $m\circ k$ respectively, such that $m\circ k=k$ and $m\circ k'=k'$ each hold only when $m$ is the identity; $\{k\}$ and $\{k'\}$ are in the domain of propositions. So it is when there are exits to two extensionalist [[terminals|sinks]] at which extensions may be chosen separately. In a model that compares tables along a filter or trees, $k$ and $k'$ are arrows that act on entities, and the condition is that at the target of each the proposition true at exactly $k$ and $k'$ becomes the proposition true at the identity alone. Here: Take the exits from the evaluation object to the sink $H_0$ of two different finite indices; the value there may be chosen without affecting the value at the limit. (With two returns, what follows either of them is the arrow $c$ or the exit of index $\infty$.) By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: At every object the actual extension of an entity may be any set of tuples, whatever its values at the exits; where $H_0$ has shifts, a constant sequence is an entity there. Take the universe itself, and a trivial group, at each object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Grz.

The argument maximal-partial-order-grz at the identity of every reachable object gives Grz there, so Grz is necessary.

*General argument `arguments/maximal-partial-order-necessary-grz`. It requires that At every object reachable from the evaluation point, the arrows out of it form a partial order in which every nonempty set has a maximal member, as in maximal-partial-order. Here: No arrow leads back, and every object has only its identity as a loop. An arrow out of $R$ can be followed by one to $S$, then by one to some $H_j$, and then by at most $j$ more. So no arrow has infinitely many arrows one after another beyond it, and every nonempty set of arrows has a last member. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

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

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: There are infinitely many propositions; at the sink $H_0$ there are two. With two returns there are 32 at $H_0$ and four at $r$, and nothing else can be reached from them. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Grz.

Suppose Grz fails for $p$ at a world $u_0$ that can be reached: $p$ is false at $u_0$, while $\Box(\Box(p\to\Box p)\to p)$ is true there. Then $\Box(p\to\Box p)$ is false at $u_0$. More generally, at any world seen from $u_0$ at which $p$ is false $\Box(p\to\Box p)$ is false, so from there one sees a world at which $p$ is true but not necessary, and from this a world at which $p$ is false. Going on in this way (a use of dependent choice) gives an infinite sequence of worlds, each seen from the one before, along which $p$ is alternately true and false, against the condition.

*General argument `arguments/settling-paths-necessary-grz`. It requires that What truth-settles-on-paths says of the evaluation object holds at every object that can be reached from it, itself included. Here: Every arrow but an identity leads to a later object of the finite chain formed by the root (if there is one), $S$, and the $H_j$ with $j$ decreasing. So after finitely many steps nothing changes. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired observations and restoration of Barcan, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired observations over a Cantor set, 24 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired observations with two returns, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/tower-of-paired-observations.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
