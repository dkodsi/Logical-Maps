# Returning fans over Cantor space

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ □Atoms are self-atoms (type t).** Necessarily, every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ □Self-Atomicity (type t).** Necessarily, every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Weak Rigid Comprehension.** Every relation, including a proposition, is coextensive with a weakly rigid one, that is, with one that is weakly persistent and weakly inextensible.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.

## Definition

Let $D$ be Cantor space together with one isolated point. There are two objects $R$ and $S$ and one individual. The arrows are composites of the following: an arrow $f$ and arrows $f_{r,n}$ from $R$ to $S$, for $r$ in $D$ and $n$ a natural number; a [[loops-and-returns|return]] $u$ from $S$ to $R$; loops $z_r$ at $S$ for $r$ in $D$; and infinitely many loops at $R$, at least as many as there are constants in Σ. The only identifications are $z_sz_r=z_r$ and $z_sf_{r,n}=z_rf$. An entity of relational type is any assignment of extensions to arrows meeting two conditions, which are also required of its transports: at $S$, its transport along $z_r$ is a locally constant function of $r$; at $R$, for each $r$, its transports along $f_{r,n}$ and along $z_rf$ are equal for all sufficiently large $n$. Evaluate at $R$. Every relational constant denotes top and every individual constant the one individual.

*A member of the group Locally constant families, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Vanishing Actuality, Modal Well-Ordering, □Axiom of Infinity (type t). Fails □Atomicity (type t), □Atoms are self-atoms (type t).

The proposition true at the identity alone is admitted at both objects, which gives □Vanishing
Actuality. For Modal Well-Ordering, choose a well-order of each domain of $R$ and of $S$ and
take the relation whose extension at every arrow is the chosen well-order for its target; it is
constant on the families that the two conditions concern. At both objects there are infinitely
many propositions, and the numerals form an admitted property, so induction on them gives □Axiom
of Infinity (t).

At $S$, let $*$ be the isolated point of $D$. The proposition true at $z_*$ alone is an atom.
After $z_*$ it is true at both the identity and $z_*$, and these are divided by the proposition
true at the identity alone. So it is not then an atom, though it is true; hence it is not a
self-atom, and Atoms are self-atoms (t) is not necessary. And the proposition true just at the
loops $z_r$ with $r$ in the Cantor part of $D$ has no atom below it: a nonempty part is true at
$z_r$ for all $r$ in some nonempty relatively clopen set, by the first condition, and is divided
by a smaller clopen set. So Atomicity (t) is not necessary.

*Write-up: [returning-fan](returning-fan.html). Address: `returning-fan-top#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds B for sentences of Σ.

Every constant denotes top or the one individual, so its transport along any arrow is again its denotation at the target, and the truth value of a sentence of the signature at an arrow depends only on the arrow's target. Every object has an arrow to $R$: the identity at $R$ and the return $u$ at $S$. So a sentence true at $R$ is possible after every arrow, which is B (Σ).

*Write-up: [returning-fan](returning-fan.html). Address: `returning-fan-top#case-top`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Analytic Necessitism, Second-Order Analytic Necessitism.

*Withdrawn 2026-12-12 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, after the report of a subagent (M6): Analytic Necessitism and its second-order form are schemas, one sentence for each type $\sigma$, and hold only if every instance does. The argument builds a rigid real number structure at $tt$ alone, so it proves only that instance. The instances at other types are not settled by it, and at the base types they can fail: in a one-object model the only propositions fixed by every arrow are $\bot$ and $\top$, so constant intensions cannot carry a rigid continuum at type $t$, and where arrows collapse individuals none is possible at type $e$ (as in the graded-maps models, whose own argument refutes the instance at $e$ and so conflicted with this one). The construction is kept: it still gives the instance at its type, and with it, by categoricity across types ([[real-structures-isomorphic]]), the necessity of every (second-order) analytical sentence at every type, which other arguments already record.*

At type $\tau:=tt$. For each object $V$ reachable from the evaluation point fix an injection $A\mapsto E^A_V$ from the sets of natural numbers into the sets of propositions at $V$, possible as these are infinitely many, and let $Y_A$ be the intension whose value at an arrow into $V$ is $E^A_V$: it depends only on the codomain, so it is in the domain, and its transport along an arrow into $V$ is the $Y_A$ of $V$, distinct for distinct $A$. Take the $Y_{\{n\}}$ for numbers and all the $Y_A$ for reals, with $Y_{\{n\}}$ a member of $Y_A$ when $n\in A$, and take as numbers, successor, reals and membership the codomain-only intensions whose value at $V$ is the corresponding set of tuples of the $Y_A$ of $V$. Along every arrow the structure is carried to the like structure at the target, an isomorphic copy, which is a real number structure there: every set of its numbers is the set of members of one of its reals, and every property that holds of its zero and is closed under its successor holds of all its numbers. Such a structure is rigid, its numbers and reals are necessarily distinct, and it is necessarily a real number structure; and the codomain-only intension of type $((\tau)^kt)t$ whose value at each object is the set of codomain-only $k$-ary relations among its numbers and reals there is a represented power of arity $k$, since at every world each $k$-ary relation agrees on them with one of them. So the consequents of Analytic Necessitism and of its second-order form hold, and both principles hold. (The argument of the withdrawn analytic-necessitism-unretracted-arrow would refute this structure; its step from inextensibility is the gap.)

*General argument `arguments/analytic-necessitism-codomain-everywhere`. It requires that The model is an action model, its domains perhaps restricted, and at every object reachable from the evaluation point the domain contains every intension whose value at an arrow depends only on the arrow's codomain. (As for extensionally-full, this excludes models whose tables are compared only up to a filter.) Here: An assignment of extensions depending only on the target of the arrow is constant on every indexed family, so it satisfies the condition on that family. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: At $R$, the proposition true just at $f_{r,n}$, for each $r$ and $n$. At $S$, for each clopen set of indices, the proposition true just at the loops $z_r$ with $r$ in it. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, auditing the withdrawn arguments for the failure of Analytic Necessitism, 2026-10-29.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

### Holds Arithmetic Necessitism.

The numbers at a type $\sigma$ are the instances of $\mathbb N_\sigma$, the least property containing $\mathbf 0_\sigma$ and closed under $\operatorname{Suc}_\sigma$ (Background); the numerals $\mathbf 0_\sigma$, $\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ are closed terms, so each denotes at every object, and transport along an arrow carries its denotation at the source to its denotation at the target. At any object $v$ reachable from the evaluation point, extensional fullness gives a property whose extension at $v$ is exactly the numerals there; it contains $\mathbf 0_\sigma$ and is closed under successor, so the numbers at $v$ are exactly the numerals, every numeral being an instance of every inductive property. Persistence of $\mathbb N_\sigma$ and, given $\Box I^*_\sigma$, the necessary distinctness of the numbers are theorems of C (the proof of necessary-rigid-comprehension-implies-arithmetic-necessitism). Inextensibility, $\Box\forall X\,.\,(\forall n\,.\,\mathbb N_\sigma n\to\Box Xn)\to\mathbb N_\sigma\le X$: at a reachable $v$ and for an arrow $j$ from $v$ to $u$, the numbers at $u$ are the numerals there, which are the transports along $j$ of the numbers at $v$, so any $X$ that necessarily holds of the numbers at $v$ holds at $u$ of the numbers there. So $\mathbb N_\sigma$ is rigid, and Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: At every object the actual extension of an entity is unrestricted; only its extensions at other arrows are constrained. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Fails □Atoms are self-atoms (type t), □Self-Atomicity (type t).

At the object given by the condition the principles fail. Let $p$, $k$, $m$, $m'$ be as given, and let $q$ be the proposition at the target of $k$ that contains $m$ and not $m'$. The atom $p$ is true at $k$. There the transport $kp$ of $p$ is true at both $m$ and $m'$, so $kp\wedge q$ is not the bottom proposition, entails $kp$ and is not entailed by it. So $p$, though true at $k$, is not an atom there: it is not a self-atom. Nothing but $p$ itself and the bottom proposition entails $p$, so no self-atom entails it.

*General argument `arguments/atom-divided-where-true-somewhere`. It requires that At some object reachable from the evaluation point some atom $p$ among the propositions has the following property. For some arrow $k$ in $p$ and arrows $m,m'$ out of the target of $k$, both $m\circ k$ and $m'\circ k$ are in $p$, while some proposition at the target of $k$ contains $m$ and not $m'$. (So it is when $k$ alone makes up a proposition, $m\circ k=k$ for some $m$ other than the identity, and some proposition at the target of $k$ contains the identity and not $m$.) Here: At $S$ take $k=z_*$, where $*$ is the isolated point of $D$. It makes up a proposition by itself, since extensions at the loops $z_r$ need only be locally constant in $r$. Also $z_*\circ z_*=z_*$, and some proposition at $S$ contains the identity and not $z_*$. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: Let $p_n$ be true at the arrow $f_{*,i}$, where $*$ is the isolated point of $D$, of number $2n$ only. For all sufficiently large $i$ the transports of an admitted entity along $f_{*,i}$ and along $z_*f$ are equal. So a proposition $z$ entailed by every $p_n$ is true at the arrow $f_{*,i}$, where $*$ is the isolated point of $D$, of number $2m+1$ for some $m$, and $r$ may be the proposition true there only. Any set of tuples may be the actual extension of an admitted entity here, so the property and the pairing with numerals are in the domain. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: The arrows whose first step is one free loop, and those whose first step is another. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Tame Rigidity.

$F$ is weakly rigid. By (a), whatever it holds of it holds of necessarily. If $X$ necessarily holds of the members of $E$, then its extension at each $j$ includes $j\cdot E$, and by (b) it includes the other members of the extension of $F$ at $j$ as well; so $F$ entails $X$. But $F$ is not rigid. Its transport $g\cdot F$ has at the identity the extension $F$ has at $g$, and at $k$ the extension $F$ has at $h$, which contains $\bar y$. The relation given by (c) necessarily holds of everything $g\cdot F$ holds of, and is not entailed by $g\cdot F$, since it lacks $\bar y$ at $k$. So $g\cdot F$ is not weakly inextensible, and Tame Rigidity fails.

*General argument `arguments/forced-limit-member`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). There are a relation $F$ at the evaluation object with actual extension $E$, arrows $g$ and $k$ with composite $h=k\circ g$, and a tuple $\bar y$ in the extension of $F$ at $h$, such that: (a) $j\cdot E$ is included in the extension of $F$ at $j$, for every arrow $j$ out of the evaluation object; (b) whenever a tuple $\bar z$ is in the extension of $F$ at an arrow $j$ but not in $j\cdot E$, there is a set of arrows $i$ with $\bar z\in i\cdot E$ such that every relation in the domain that has $\bar z$ in its extension at all of them has it in its extension at $j$; and (c) some relation in the domain at the target of $g$ has, at each arrow $m$ out of that object, the transport along $m$ of every member of the extension of $F$ at $g$, but does not have $\bar y$ at $k$. Here: Let $r$ be the isolated point of $D$. $E$ consists of $\bot$ and the propositions $\{f_{r,n}\}$. $F$ has $\bot$ and $\{1_S\}$ at every $f_{r,n}$ and at $z_r\circ f$, and $\bot$ alone at every other arrow but the identity. It is admitted: for the isolated $r$ nothing need vary continuously. The transport of $\{f_{r,n}\}$ is $\{1_S\}$ along $f_{r,n}$ and $\bot$ along every other arrow but the identity. (b) A relation holding of $\{1_S\}$ at every $f_{r,n}$ holds of it at $z_r\circ f$. (c) Take $g=f$, $k=z_r$, $\bar y=\{1_S\}$. At $f$ the relation $F$ holds just of $\bot$, and the relation at $S$ that holds just of $\bot$ at every $z_s$, and of everything at the other arrows, is admitted. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Actuality.

At the evaluation object, and at the target $V$ of any arrow out of it, the proposition $\{1_V\}$ is in the domain. It is true, and every proposition true at $1_V$ contains $1_V$, so it entails every truth. So Actuality holds at every such object, and is necessary.

*General argument `arguments/identity-singletons-actuality`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: The proposition true at the identity alone is false on all the arrows that the two conditions concern, so it is admitted. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Intensional Choice.

For each object $U$ and type $\sigma$ fix a well-ordering $<_U$ of the domain $D^\sigma_U$, and let $W$ be the intension of type $\sigma\to\sigma\to t$ with $W(h):={<_{\operatorname{cod}h}}$. Its value depends only on the arrow's codomain, so by the condition it is in the domain, and at every world its extension well-orders that world's type-$\sigma$ domain. Given $F$ with $\Box\exists x\, .\,Fx$, put $G:=\lambda x\, .\,Fx\land\forall y\, .\,(Fy\to\neg Wyx)$, the $W$-least $F$. It is definable from $F$ and $W$, so in the domain; $G\le F$, and its extension at every arrow is the singleton of the least element of $F$'s. So Intensional Choice holds, and the same at every reachable object gives $\Box$Intensional Choice. Cian Dorr's observation that such models are qualitatively full, made precise.

*General argument `arguments/intensional-choice-well-ordering`. It requires that The model is an action model, its domains perhaps restricted, and at every object reachable from the evaluation point the domain contains every intension whose value at an arrow depends only on the arrow's codomain. (As for extensionally-full, this excludes models whose tables are compared only up to a filter.) Here: An assignment of extensions depending only on the target of the arrow is constant on every indexed family, so it satisfies the condition on that family. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, at Cian Dorr's suggestion, 2026-10-03.*

### Holds Strong Atomicity.

Let $Y$ be a relation other than $\bot$, take $\bar a$ and $w$ as in the condition, and let $X$ hold of $\bar a$ at $w$ and of nothing else anywhere. Then $X$ entails $Y$. After an arrow $h$, the transport of $X$ holds of something only at arrows $k$ with $k\circ h=w$. There is at most one of these, and there it holds of $\bar a$ alone. So any relation at the target of $h$ either holds of $\bar a$ at that arrow, and is entailed by the transport of $X$, or does not, and then its negation is entailed. So $X$, which is not $\bot$, is a [[strong-atoms|strong atom]].

*Write-up: [trace-cover](trace-cover.html). General argument `arguments/isolated-occurrences`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). Every relation in the domain at the evaluation object, other than $\bot$, holds of some tuple $\bar a$ at some arrow $w$ such that the relation that holds of $\bar a$ at $w$, and of nothing else anywhere, is in the domain, and for each arrow $h$ out of the evaluation object there is at most one arrow $k$ with $k\circ h=w$. (This is single-occurrences-everywhere at the evaluation object alone.) Here: By the second condition on entities, wherever an entity at $R$ holds of some tuple at an arrow whose path passes through some $z_rf$, it holds of the same tuple when that step is replaced by $f_{r,n}$ for large $n$. So an entity other than $\bot$ holds of some tuple at an arrow $w$ whose path contains no $z_r$. The entity holding of that tuple at $w$ alone meets both conditions, and for any arrow $h$ from $R$ there is at most one $k$ with $kh=w$. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-25.*

### Holds □Relational Choice, □Transversal Choice.

At any reachable object $W$, let $U$ be a serial relation in the domain there. Using the axiom of choice, pick for each $x$ a $y$ with $(x,y)$ in the extension of $U$ at the identity, and let $S$ be the intension whose value at every arrow $W\to W$ is the graph of this choice and whose value at arrows with any other codomain is empty; it depends only on the codomain, so the condition puts it in the domain, and at the identity it is a functional subrelation of $U$. Likewise a set of representatives of an equivalence relation at $W$, made into such an intension, is a transversal. Since $W$ was any reachable object, both principles hold at every world.

*General argument `arguments/necessary-relational-choice-codomain-intensions`. It requires that The model is an action model, its domains perhaps restricted, and at every object reachable from the evaluation point the domain contains every intension whose value at an arrow depends only on the arrow's codomain. (As for extensionally-full, this excludes models whose tables are compared only up to a filter.) Here: An assignment of extensions depending only on the target of the arrow is constant on every indexed family, so it satisfies the condition on that family. By Claude Fable 5.1 (Anthropic), at Cian Dorr's direction, 2026-10-14.*

### Holds Necessity of Arithmetic.

At each type $\sigma$. At any object $v$ reachable from the evaluation point the numbers at $\sigma$ are the numerals there, as in the argument arithmetic-necessitism-extensionally-full. If the numerals are pairwise distinct at $v$, as they are when $\sigma$ has infinitely many entities there, the $n$th being the cardinality of the properties with $n$ instances, then $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are the least relations closed under their clauses, and by extensional fullness the relations whose extensions are the graphs of addition and multiplication on the numerals are present and closed under them, so the two are standard. So an arithmetical sentence $A$ at $\sigma$ has at $v$ its truth value in the standard model. If two numerals coincide at $v$, then $I^*_\sigma$ fails at $v$, since zero is a numeral other than every successor and successor is injective on the numerals only when they are pairwise distinct; and then $I_\sigma=\Diamond I^*_\sigma$ is false at $v$ too, $I^*_\sigma$ being true if possible (Background, [[potential-infinity-forms]]). So $\Box(I_\sigma\to A)$ holds when $A$ is true in the standard model and $\Box(I_\sigma\to\neg A)$ when it is false. No choice is used.

*General argument `arguments/necessity-of-arithmetic-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: At every object the actual extension of an entity is unrestricted; only its extensions at other arrows are constrained. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-11-24 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* The case of a type with finitely many entities at $v$ had argued that two numerals then coincide at every object $v$ sees, the type being finite at each by the condition finite-types-stay-finite. That needs a finite bound on those objects, not only that each is finite: in [[full-omega-chain-new-individuals]] every object has finitely many individuals and the numerals at type $e$ are pairwise distinct at each. The cases are now divided by whether the numerals are pairwise distinct at $v$, and the condition is no longer required: where they coincide $I^*_\sigma$ fails, and with it $I_\sigma$, which is Potential Infinity at $\sigma$.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: The arrows with an even number of returns. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Necessity of Second-Order Analysis.

Let $v$ be any object reachable from the evaluation point and $\mathfrak R$ a real number structure at $v$ (Background, Analysis). Its clauses are tested against the properties present at $v$, and by extensional fullness every set of entities of its type there is the extension at the identity of one of them. So the extension of $N$, the least property containing $0$ and closed under $S$, is the closure of $0$ under successor, that set being the extension of a property, and the numbers with $0$ and $S$ are a copy of the natural numbers. Every set of numbers is the set of members of exactly one real, each such set being the extension of a property, so the reals with membership are a copy of the sets of natural numbers. The structure's sum and product are those of the natural numbers, the relations that define them being all the relations on the numbers. A second-order analytical sentence $A(\mathfrak R)$ quantifies over the relations among entities of the structure's type at $v$, applied to the structure's numbers and reals, and their extensions at the identity are all the relations on these, again by extensional fullness. So $A(\mathfrak R)$ holds at $v$ exactly when $A$ holds of the natural numbers with all their sets under full semantics, which depends neither on $v$ nor on $\mathfrak R$. Hence $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R)$ holds when $A$ is true of them and $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ when it is false: every instance of the Necessity of Second-Order Analysis holds, and with it the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis, as recorded. No choice is used.

*General argument `arguments/second-order-analysis-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: At every object the actual extension of an entity is unrestricted; only its extensions at other arrows are constrained. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. Huntington's theorem is no longer used: the structure is standard because its numbers are the closure of zero under successor and its reals correspond to all the sets of them.

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: Every relational constant denotes top. An individual constant, if Σ has one, can only denote the one individual, so a sentence it occurs in is equivalent at every world to its universal generalization, and the arguments using this condition are unaffected. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The arrows with an even number of returns. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: The proposition true at the identity alone is false on all the arrows that the two conditions concern, so it is admitted. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: By the normal forms, no composite containing a return or a free loop is an identity. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds Countable Boolean Completeness.

*Withdrawn 2026-10-16 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction: Countable Boolean Completeness now measures countability at every type, not only by the finite cardinalities of individuals. The argument shows only the instance counting at $e$; at a type with infinitely many entities a countable property may have infinitely many instances, so the verdict no longer follows.*

The natural numbers are the finite cardinalities at type $e$ (Background, after Goodsell), and with a single individual there are three: $\mathbf{0}_e$, true of the empty property; $\operatorname{Suc}_e\mathbf{0}_e$, true of the universal one; and the empty cardinality, which is $\operatorname{Suc}_e$ of the second and of itself. By extensional fullness the property of being one of these three is in the domain, so it bounds natural numberhood. A countable property therefore has at most three members in its extension, and their join is its least upper bound.

*General argument `arguments/three-numbers`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: At every object the actual extension of an entity is unrestricted; only its extensions at other arrows are constrained. By Claude Opus 5.5 (Anthropic), on Cian Dorr's question whether the failure of Boolean Completeness at type $t$ refutes its countable form here, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Holds Transversal Choice, □Transversal Choice, □Relational Choice.

Take any object reachable from the evaluation point. For an equivalence relation there, a transversal of its extension, chosen in the metatheory, is by extensional fullness the extension of an element of the domain. For a serial relation there, so is a function, chosen in the metatheory, that picks for each input one of its outputs. The equivalence, transversal, serial and functional conditions contain no modal operator, so extensions at the object are all that matters. The condition is about every object, so both principles hold necessarily.

*General argument `arguments/transversal-choice-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: At every object the actual extension of an entity is unrestricted; only its extensions at other arrows are constrained. By Cian Dorr (observation); recorded by Claude Fable 5.1 (Anthropic), on a question of Zachary Goodsell, after an observation of Christopher Sun, 2026-09-25.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The Relational Choice and Transversal Choice arguments merged into one, stated for every extensionally full model.

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic. Its first sentence, deriving extensional fullness from ideal fullness, is now the group's reason for meeting extensionally-full.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* The necessary forms added: the condition is about every object, and so is the argument.

### Fails Weak Rigid Comprehension.

Suppose $R$ were weakly rigid with actual extension $E$. By weak persistence its extension at each $h$ in $H$ includes $h\cdot E$. By weak inextensibility it includes nothing else: for each $\bar y$ not in $h\cdot E$ the relation given by (b) necessarily holds of every member of $E$, so is entailed by $R$, and lacks $\bar y$ at $h$. So the extension of $R$ is exactly $h\cdot E$ at every $h$ in $H$, against (a). So the relation with actual extension $E$ is coextensive with no weakly rigid relation.

*General argument `arguments/unattainable-images`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). There are a set $E$ of tuples that is the actual extension of a relation at the evaluation object, and a set $H$ of arrows out of it, such that (a) no relation in the domain with actual extension $E$ has extension exactly $h\cdot E$ at every $h$ in $H$; while (b) for each $h$ in $H$ and each tuple $\bar y$ at its target that is not in $h\cdot E$, some relation in the domain has every member of $k\cdot E$ in its extension at each arrow $k$ and does not have $\bar y$ at $h$. Here: Let $r$ be the isolated point of $D$. $E$ consists of $\bot$ and the propositions $\{f_{r,2n}\}$; $H$ is the set of arrows $f_{r,n}$. The transports of $E$ along $f_{r,n}$ include $\{1_S\}$ just when $n$ is even, while an admitted extension is the same at $f_{r,n}$ for all large $n$. A single tuple can be left out at a single $f_{r,n}$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails BF (type t).

Let $F$ be the property. Then $\Box Fx$ is true for every proposition $x$ of the evaluation object, but at some world seen $\forall x\,Fx$ is false. So $\forall x\,\Box Fx\land\neg\Box\forall x\,Fx$, against the Barcan Formula for propositions. The arguments barcan-t-transport and full-nonepic-barcan are cases of this.

*General argument `arguments/untransported-proposition-barcan`. It requires that Some property of propositions at the evaluation object holds, at every world seen, of the images there of all the propositions of the evaluation object; and at some world seen it does not hold of every proposition of the object there. (The model need not be an action model.) Here: At $f_{r,0}$ for one $r$, the property of having the same truth value at all the loops $z_s$. Since $z_sf_{r,0}=z_rf$, every transport has it; a proposition true at $z_s$ for $s$ in some clopen set and false at the others lacks it. The property holds of everything at the other arrows, and one exceptional $n$ is allowed. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A fan of exits with return paths, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/returning-fan-top.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
