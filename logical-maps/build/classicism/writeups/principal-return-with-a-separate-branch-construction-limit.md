# Principal return with a separate branch [limit exit]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi.</p>

## Package

- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Weak Rigid Comprehension.** Every relation, including a proposition, is coextensive with a weakly rigid one, that is, with one that is weakly persistent and weakly inextensible.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ □Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

There are a [[roots-and-entrances|root]] $R$, an *ordinary site* $S$, the target of one principal [[roots-and-entrances|entrance]] from the root, and an old model on a separate branch, whose domain at type $\tau$ is $K_\tau$. At a relational type, an entity of the root is a triple $(P,Q,a)$: any extension $P$ at $R$, any extension $Q$ at $S$, and any $a$ in $K_\tau$. The branch sends $(P,Q,a)$ to $a$. An entity of $S$ is a pair $(Q,[x])$: an extension at $S$, and as its bottom return coordinate a class in the [[reduced-returns|ultrapower]] of the root's domain by a free ultrafilter on the natural numbers. The return from $S$ reads the second place, and so leads into the ultrapower of the whole construction, from which the same steps can be repeated. An ordinary entrance remembers the entire root entity in the return coordinate, by a constant [[reduced-returns|germ]] or a constant value. Thus the entrance sends $(P,Q,a)$ to $(Q,[(P,Q,a)])$, with a constant sequence in the second place. Work in the universe of sets, iterate along finite histories, and evaluate at the initial root $R$.

There is one individual. The separate branch leads to the first object of the version of the [[fans-with-a-limit-arrow|fans with a limiting observation]] having one individual and one free ultrafilter. In that model the value of an entity at a last exit is fixed as the ultrafilter limit of its values at the numbered exits.

*A member of the group Principal entrances with reduced returns, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Boolean Completeness, Weak Rigid Comprehension, Finite Inextensibility. Fails □Rigid Power.

The extensions at $R$ and $S$ and the value on the branch are independent. On the branch one can take unions, or sets of images, at all the independent places and then the limits these determine. So there are all joins and weakly rigid copies at the root. Moving omissions exclude infinite inextensible extensions. The independent branch witnesses failure of Rigid Power.

*Write-up: [rigidity-under-returns](rigidity-under-returns.html). Address: `principal-return-with-a-separate-branch-construction-limit#limit`. By GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 2026-12-26.*

### Holds Strong Actuality.

Let $w$ be the proposition true at $R$ now, and with nothing in its other two components. It is true, and it entails every proposition true at $R$. At $S$ its image is false now and returns, at every index, to $w$ itself. Of any sequence of propositions of $R$, almost all are true now or almost all are false now, so the image of $w$ entails every proposition of $S$ or its negation. On the separate branch the image of $w$ is bottom. After a return the same situation recurs in the ultrapower. So $w$ is a strong atom.

*Write-up: [maximalist-entrances-and-returns](maximalist-entrances-and-returns.html). Address: `principal-return-with-a-separate-branch-construction-limit#present-truth-at-the-root`. By GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, 2026-12-26.*

### Holds Axiom of Infinity (type t).

The values at the numbered exits of the fan are independent, so there are infinitely many propositions at $R$. Every set of tuples is the actual extension of some entity of $R$, in particular the set of the properties of propositions with finite extension. So no finite property has every proposition as an instance.

*Address: `principal-return-with-a-separate-branch-construction-limit#infinitely-many-exits-of-the-fan`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Modal Well-Ordering.

At each type choose a well-order of the domain at $R$, one of the domain at $S$, and a relation of the first object of the fan that is necessarily a well-order there; [[limit-fan]] has one, by its recorded argument for Modal Well-Ordering. The three parts of an entity of $R$ are independent, so together these give an entity. It is a well-order at $R$, at $S$ and along the separate branch. After a return one has the corresponding entity of the ultrapower, so the same holds there and later, by the theorem of Łoś.

*Address: `principal-return-with-a-separate-branch-construction-limit#orders-on-the-two-parts`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Analytic Necessitism.

Let $\sigma$ be the type at which a real number structure is possible. The antecedent of Analytic Necessitism at $\sigma$ is true. Its consequent would give a real number structure whose property $N$ of being a number is rigid. By Finite Rigidity $N$ would be finite. But its successor relation is a bijection between $N$ and the property of being a number other than zero, and no finite property is in bijection with a subproperty that omits one of its instances ([[finite-subrelations-and-minimal-instances]], part 2). So the instance at $\sigma$ fails. This is the reasoning of [[finite-rigidity-excludes-a-necessary-real-structure]], used here in a model where a real number structure is known to be possible.

*General argument `arguments/analytic-necessitism-finite-rigidity`. It requires that Finite Rigidity holds in the model, and at some object reachable from the evaluation point there is a real number structure at some type: as when, at that object, there are a countably infinite set $A$ of entities of one type $\tau$ and, for each subset of $A$, an entity of type $\tau t$ with that subset as its actual extension, such that every set of tuples of these entities is an actual extension. For then the $\{a\}$ for $a\in A$ serve as numbers, in the order of some enumeration, and all the subsets as reals. What is true at that object is possible at the evaluation point. Here: The separate branch leads to a fan. Its object $V$ has infinitely many arrows out and every profile admitted, so the sets of natural numbers inject into its propositions and every set of tuples is an actual extension there: there is a real number structure at type $t$. Finite Rigidity follows from [[finite-inextensibility-r]], which is proved separately for this model. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: The separate branch leads to a fan whose object $T$ has only its identity and the full hierarchy over one individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The object $T$ at the end of the fan sees only itself and has two propositions. Take $n=2$. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: In the triple $(P,Q,a)$ the extension $P$ at the root is any set of tuples. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □McKinsey, McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary, and in particular true.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: The object $T$ at the end of the fan sees only itself. It can be reached from $R$ along the separate branch, and from $S$ by returning first. After a return the same holds in the ultrapower, in which $T$ is unchanged, its domains being finite. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: Take the proposition true only after the first numbered exit of the fan, and the one true only after the second. The value at the limit is false in both cases. Each of these exits leads to an object that sees only itself. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: The object $T$ at the end of the fan sees only itself and has two propositions. At $R$ there are infinitely many, since the values at the numbered exits of the fan are independent. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: At $R$ and $S$ the actual extension of an entity may be any set of tuples, and so it may at the objects $W$, $V$ and $T$ of the fan to which the separate branch leads. The group is trivial. Take the universe itself, or its ultrapowers at the ultrapowers of the construction that returns lead to; these have the same analytical truths. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □McKinsey.

Let $p$ be a proposition of any object that can be reached, and suppose $\Box\Diamond p$ there. At some world seen $p$ is necessary or impossible. It is not impossible, since $\Diamond p$ is true at every world seen. So $\Diamond\Box p$. Hence McKinsey holds at every world, and is necessary.

*General argument `arguments/propositions-settle-necessary-mckinsey`. It requires that For each object that can be reached, the evaluation object included, and each proposition there, some world seen from that object is one at which the proposition is necessary or impossible. This is so if every world sees some world that sees only itself (at an [[terminals|extensionalist sink]], for instance), the same or different ones. A sink with loops is not enough. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: From everywhere outside the branch one can return to the root and enter the branch, and every world of the branch sees the sink $T$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Irrecoverability.

Let $p$ be true at the evaluation point. Suppose first that $p$ is true at some world $u$ of the second kind. If no proposition of the evaluation object ever changes its truth value after $u$, then $p$ is never false after $u$, and so $\Box(\neg p\to\Box(p\to\Diamond q))$ is true at $u$ for every $q$. If well-founded-layers holds at $u$, the argument well-founded-layers-irrecoverability gives a world as required, seen from $u$. Suppose now that $p$ is false at every world of the second kind. Then the evaluation point itself will do: if $q$ is true there, any later world at which $p$ is true is of the first kind, so $q$ is possible at it.

*General argument `arguments/recoverable-or-settled-irrecoverability`. It requires that Each world seen from the evaluation point is of one of two kinds. At worlds of the first kind every proposition true at the evaluation point is possible. At worlds of the second kind, from which only worlds of the second kind are seen, either no proposition of the evaluation object ever changes its truth value again, or the condition well-founded-layers holds. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: From $S$ the return leads to the image of the original entity. The other worlds seen are on the branch, whose three objects form a finite chain with only identities as loops. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **New R-to-T via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI) in New R-to-T, prompted by Daniel Kodsi, Finite entrances and returns, Possibility+ with restricted rigidity and comprehension, and Rigidity under returns, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/principal-return-with-a-separate-branch.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
