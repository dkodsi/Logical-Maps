# Growth at a periodic exit [collapsed entrances]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ □Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ □Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

Let $I$ be a countably infinite set, which is not the set of individuals. The root has the functions $f:I\to I$ as loops. There is one later object, the *periodic* one, whose loops are the integers under addition. The root has an entrance $e_f$ to it for each $f$, with $e_f\circ g=e_{fg}$, and nothing returns to the root. An entrance is *free* when its composites with the integers are all distinct, and *collapsed* when they are all equal to it. The root has one individual, sent to $0$; the periodic object has the natural numbers, fixed by its loops. An entity of relational type is given by an extension at each arrow out, and transport is precomposition. At the periodic object it is admitted when some positive integer $k$ is a period of the whole sequence of its extensions at the loops. An entity's whole value at a collapsed entrance must be fixed by every loop. At the root an entity is admitted when it has a finite *pin* $P\subset I$, such that its extension at a loop $f$, and its whole value along $e_f$, depend only on the restriction of $f$ to $P$, and when its extension at $\pi f$ is the image under $\pi$ of its extension at $f$, for each permutation $\pi$ of $I$. Relational constants of Σ denote top, and individual constants the root's individual. Evaluate at the root.

Every entrance from the root is collapsed, and the whole value of an entity along the entrance $e_f$ depends only on the restriction of $f$ to its pin.

*A member of the group Periodic integer entrances, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Atomlessness, Possible Infinity (type e). Fails Infinity Schema (type e).

Split a row by the equality of two unused images or by doubling the period. The integer site supplies every finite size of individual field.

*Write-up: [periodic-entrances-and-individual-growth](periodic-entrances-and-individual-growth.html). Address: `periodic-entrances-and-individual-growth-diagram-collapsed#split`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Boolean Completeness, Inextensible Comprehension.

Amalgamate finite pins to form joins. To copy a current extension, include its images under maps injective on a pin of the argument and use empty entrance rows.

*Write-up: [periodic-entrances-and-individual-growth](periodic-entrances-and-individual-growth.html). Address: `periodic-entrances-and-individual-growth-diagram-collapsed#collapsed`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails B for pure sentences.

The pure sentence saying that there is exactly one individual is true at the root. After an entrance there are infinitely many individuals, at the periodic object and at everything later, so the sentence is impossible there. So it is true but not necessarily possible.

*Address: `periodic-entrances-and-individual-growth-diagram-collapsed#individuals-multiply`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Grz.

Let $p$ be true, pinned down by the finite set $N$, and let $x$ be a $p$-world of greatest rank $r_N$, the identity being a $p$-world and the ranks bounded. If $y=m\circ x$ comes after $x$ and a $p$-world $z$ after $y$, then $r_N(z)\ge r_N(y)\ge r_N(x)\ge r_N(z)$, so $r_N(y)=r_N(x)$ and $y$ agrees on $N$ with some $g\circ x$, which is in $p$ by symmetry; by pinning $y$ is in $p$. So $p\land\Box(\neg p\to\Box\neg p)$ holds at $x$, and Grz holds. This generalizes non-increasing-grz: the ranks need only be bounded and change only when the arrow's behaviour on $N$, up to symmetry, changes.

*General argument `arguments/bounded-rank-grz`. It requires that Every proposition at the evaluation object is symmetric and pinned down by a finite set of points, and for every finite set $N$ of points the arrows $h$ out of the evaluation object have ranks $r_N(h)$ in some finite set of natural numbers, with $r_N(m\circ h)\ge r_N(h)$ for every arrow $m$ out of the target of $h$, and equality only if $m\circ h$ agrees on $N$ with $g\circ h$ for some symmetry $g$ at the target of $h$ (in a model without symmetries, with $h$ itself). Here: The points are the elements of $I$, an entrance $e_f$ acting on them as $f$ does; the symmetries are the permutations of $I$ at the root, and the identity alone at the periodic object. Propositions are pinned down by finite sets, a loop and an entrance being told apart by their targets, and symmetric. For a finite set $N$ with $k$ elements let the rank of a loop $f$ be $k$ minus the number of elements of $f(N)$, and the rank of every entrance $k+1$. A further loop $g$ cannot lower the rank. If the rank stays the same, $g$ is one-to-one on $f(N)$, so it agrees there with a permutation $\pi$, and $gf$ agrees with $\pi f$ on $N$. An entrance has a higher rank than any loop, and only itself comes after it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: For distinct $i,j,l\in I$: the proposition true at the loops $f$ with $f(i)=f(j)$ and at every arrow to the periodic object, and the same with $l$ in place of $j$. They are admitted, with pins $\{i,j\}$ and $\{i,l\}$: they are unaffected by permutations, and constant along the entrances. Both persist, since a further function keeps $f(i)$ and $f(j)$ equal, and neither includes the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: Any entrance $e_f$: the loops of the periodic object fix it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: For distinct $i,j\in I$: the proposition true just at the entrances $e_f$ with $f(i)=f(j)$, and that true just at those with $f(i)\ne f(j)$. Each has pin $\{i,j\}$, and only $e_f$ itself comes after $e_f$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □Truths are 5-necessary.

Let $X$ be the operator of the condition. We check that, at every arrow $k$, it is N, K and B, as an S5 operator must be. If $k$ is in the class on which $X$ holds just of the true propositions, all three are trivial, since each $X$-claim is evaluated at $k$ alone. Otherwise $X$ holds at $k$ of the propositions true at every invertible arrow out of the target $U$. If $m$ out of $U$ is invertible, $m\circ k$ is not in the class either, since $k=m^{-1}\circ(m\circ k)$ and the class is closed under following by invertible arrows. $X$ holds at $k$ of whatever is necessary, distributes over the conditional, and holds only of truths, identities being invertible. Suppose $X$ does not hold of $q$ at $k$, because $q$ is false at an invertible $n$. For invertible $m$ out of $U$, $n\circ m^{-1}$ is invertible and $q$ is false at $(n\circ m^{-1})\circ m$, so $X$ does not hold of $q$ at $m\circ k$; thus $X$ holds of $\neg Xq$. Now if $r$ is true at $k$, $X$ does not hold of $\neg r$, so it holds of $\neg X\neg r$: this is B. So $X$ is an S5 operator, necessarily. Now let $V$ be the object and $p$ the proposition of the condition. At $V$, $p$ is true but $X$ does not hold of it, so it is not necessary under every S5 operator. So at some object reached from the evaluation object not every truth is 5-necessary.

*General argument `arguments/five-necessity-isomorphism-somewhere`. It requires that At the evaluation object, or at the target $V$ of some arrow out of it, some proposition in the domain is true at the identity and false at an invertible arrow out of $V$, and the domain at $V$ contains the operator that holds, at each arrow $k$, of the propositions at the target $U$ of $k$ that are true at every invertible arrow out of $U$. (On some class of arrows that is closed under following by invertible arrows and does not contain the identity, it may instead hold just of the true propositions.) Where the model is an ultraproduct or is obtained by compactness, this is asked of the models it is obtained from; in other models that are not literally action models, the invertible arrows are those that act on entities and have an inverse. Here: At the periodic object the loops are the integers. The proposition true at the even loops has period $2$, and is false at the loop $1$. The operator is constant there, so it has period $1$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: The root has one individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: Take the universe itself at each object. At the periodic object the sequence with the same extension at every loop has period $1$, so every set of tuples is an actual extension and the group is trivial. At the root the group is that of the permutations of $I$, which are loops, with the subgroups fixing finitely many members of $I$. A set $E$ fixed by those that fix each member of $P$ is the actual extension of the entity whose extension is $\pi E$ at a loop agreeing on $P$ with a permutation $\pi$, and is empty at every other loop and at the periodic object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Weakly Inextensible Comprehension.

At the object $v$ of the condition take the property whose extension at every loop is the set of propositions true at the identity, and whose extension at every other arrow is full. Suppose $Y$ is weakly inextensible with the same extension at the identity, and let $k>0$ be a period of $Y$. For any proposition $q$ and any loop $n$ consider the property that holds of everything at every arrow, except that at the loops $n+jm$, for $j$ an integer, it does not hold of $q$, where $m$ is a multiple of $k$ and of a period of $q$. It has period $m$. If $q$ is not the transport along any loop $n+jm$ of a proposition now true, every proposition now true necessarily has this property, so $Y$ does not hold of $q$ at $n$. So whenever $Y$ holds of $q$ at $n$, $q$ is such a transport, and since $m$ is a period of $q$, this means that $q$ is true at the loop $-n$. Take $n=k$: there $Y$ has the extension it has at the identity, namely all the propositions now true. So every proposition true at $0$ is true at $-k$. But the proposition true just at the multiples of $k+1$ is true at $0$ and not at $-k$.

*Write-up: [witness-tree-with-collapsed-periodic-leaves](witness-tree-with-collapsed-periodic-leaves.html). General argument `arguments/periodic-loops-somewhere`. It requires that At some object $v$, the evaluation object or one that can be reached from it, the loops are the integers under addition, and an arrow from $v$ to any other object is unchanged when it is preceded by a loop. Every entity of relational type at $v$ has a period: for some positive integer $k$ its extensions at $n$ and at $n+k$ are the same for every loop $n$. And every assignment of extensions to the loops that has a period is that of an entity in the domain at $v$ whose extensions at the arrows to other objects are all empty, and of one whose extensions there are full. If the model is an ultraproduct, this is asked of each factor. Here: The periodic object, which sees only itself. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-25.*

### Holds Possible Infinity (type e).

Let $v$ be the reachable object with infinitely many individuals, and $\Phi$ the entity of type $(et)t$ there whose actual extension is the set of properties with finite actual extension. As a term with the parameter $\Phi$ defines it, there is at $v$ an entity $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$. It holds of $\mathbf 0_e$, and identity being literal at $v$ it holds of $\operatorname{Suc}_eY$ whenever it holds of $Y$, since removing one instance from a property with infinite actual extension leaves an infinite one. So at $v$ every finite cardinality holds only of properties with finite actual extension, and none holds of the universal property: the Axiom of Infinity at type $e$ is true at $v$, and is therefore possible at the evaluation point.

*General argument `arguments/possible-infinity-infinitely-many-individuals-somewhere`. It requires that At some object $v$ reachable from the evaluation point there are infinitely many individuals, identity at type $e$ is literal, and some entity of type $(et)t$ has as its actual extension exactly the properties whose actual extensions are finite (as when every set of tuples, or every suitably supported one, is an actual extension at $v$). What is true at $v$ is possible at the evaluation point. Here: The periodic object has the natural numbers as individuals, and every set of tuples is an actual extension there, of an entity of period $1$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At the periodic object, the proposition true just at the even integers, which has period 2. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Growth at a periodic exit, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/periodic-entrances-and-individual-growth.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models
