# Split forcing evaluations with finite proposition algebras [constructible ground]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **□Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.
- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.

## Definition

As in the main version, but carried out in Gödel's $L$, where CH holds. The ground $r$ and its extension $s$ by $\aleph_2$ Cohen reals are joined by arrows $i:r\to s$ and $j:s\to r$ with $ji=1$. The individuals at both are the members of the same sufficiently large ordinal. An entity at $r$ consists of an arbitrary extension there and a name, invariant under the automorphisms of the forcing algebra, for its extension at $s$. An entity at $s$ consists of an entity from $r$, to which $j$ carries it, and an arbitrary extension at $s$. Every real is constructible at $r$ and not at $s$, so the two disagree about analysis as well as about CH.

*A member of the group A ground and its forcing extension, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Functional Choice, □Atomicity (type t), □Boolean Completeness (type t), Possible Infinity (type e). Fails Non-contingency of the Continuum Hypothesis.

Homogeneity makes both proposition algebras finite, while unrestricted local extensions give different continuum hypotheses and the split transports permit Functional Choice at the ground evaluation.

*Write-up: [split-forcing-evaluations-with-finite-proposition-algebras](split-forcing-evaluations-with-finite-proposition-algebras.html). Address: `split-forcing-evaluations-with-finite-proposition-algebras-construction-constructible#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Plenitude. Fails Atomicity.

Use the split construction with ground ordinal $K$ of cardinality at least $\max(\aleph_2,2^{\aleph_0},|A^\omega|)$ for the Boolean completion $A$. Enlarging $K$ in the second proof preserves the embeddings of the reals and the coding of new subsets. The future operation $i h r$ represents each ground function $h$ with relational output. At $(et)t$ the future family of predicates whose extensions are new subsets of $K$ has no atom below it. These arguments apply to the split domains only.

*Write-up: [split-transport-with-homogeneous-future-extensions](split-transport-with-homogeneous-future-extensions.html). Address: `split-forcing-evaluations-with-finite-proposition-algebras-construction-constructible#new-subsets`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Boolean Completeness.

The two ground factors have joins computed by ordinary union and by forced union. Each symmetry fixes the latter up to forced equality. Complementation gives the required meets.

*Write-up: [split-forcing-evaluations-with-finite-proposition-algebras](split-forcing-evaluations-with-finite-proposition-algebras.html). Address: `split-forcing-evaluations-with-finite-proposition-algebras-construction-constructible#invariant-unions`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails Necessity of Analysis.

At $e$ the real structures already used to test CH disagree on whether every real is constructible.

*Write-up: [split-forcing-evaluations-with-finite-proposition-algebras](split-forcing-evaluations-with-finite-proposition-algebras.html). Address: `split-forcing-evaluations-with-finite-proposition-algebras-construction-constructible#constructible-ground`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Inextensible Comprehension, □Weakly Rigid Power.

Let $i$ carry $r$ to $s$ and $j$ return, with $ji=1$. For any set $E$ of tuples at $r$ let $R_E$ be the relation whose extension is $E$ and whose name denotes at $s$ the set of images of members of $E$ along $i$; this name is invariant. At $s$, and at every later arrow, the relation holds of just the images of members of $E$, so it is rigid. A weakly rigid relation at $r$ with extension $E$ has at $i$ the images of members of $E$ and no others, so it is $R_E$. Now let $X$ be a weakly rigid relation at $s$ with extension $T$. After $j$ its extension is the image $j[T]$: a tuple at $r$ outside $j[T]$ is omitted by the property that holds of everything at $s$ and that $j$ carries to the property of being different from it. So $j[T]$ is an actual extension at $r$. After $ij$ the extension is the image of $j[T]$, so $j$ carries $X$ to $R_{j[T]}$. Conversely, if $j[T]$ is an actual extension at $r$, the relation with extension $T$ that $j$ carries to $R_{j[T]}$ is rigid. So weakly rigid relations are rigid at both objects. For Rigid Power, let $F$ be rigid. A rigid relation entailing $F$ after $i$ holds of images of tuples at $r$, and is the one to which $i$ carries $R_A$ for some set $A$ of members of $F$. A rigid relation $R_B$ entailing $F$ after $j$ is the one to which $j$ carries the rigid relation at $s$ whose extension is the set of members of $F$ that $j$ sends into $B$. So after every arrow the rigid relations entailing $F$ are the ones to which the present ones are carried, and the property of being one of them is rigid. As the rigid and the weakly rigid relations are the same, this gives Weakly Rigid Power at both objects. For Inextensible Comprehension at $s$, take the relation with the given extension that $j$ carries to the empty relation; it is empty after every arrow but the identity. At $r$ the relations $R_E$ serve.

*Address: `split-forcing-evaluations-with-finite-proposition-algebras-construction-constructible#exact-images-under-the-return`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals), at type $t$. Let $n$ bound the number of propositions at the objects reachable from the evaluation point. The numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ denotes a finite cardinality, and at the identity arrow of a reachable object it holds of no property of propositions, a property it holds of having $n+1$ instances any two of which are distinct, hence literally distinct. A closed sentence holds at an arrow exactly when it holds at the identity arrow of the arrow's target, so at no world does that numeral hold of a property, and Potential Infinity (type $t$) fails. No choice is used.

*General argument `arguments/boundedly-many-propositions`. It requires that There is a natural number $n$ such that every object reachable from the evaluation point has at most $n$ propositions. Here: There are at most eight at each object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □Transversal Choice, □Relational Choice, □Well-Ordering.

Take any world that counts for necessity at the evaluation object. Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the world are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the world are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the world differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor. Since this holds at every world that counts for necessity, the principles hold necessarily. At different worlds different transversals, subrelations and well-orders may be used, and nothing is said about whether one relation serves at all of them; for that see modal-well-ordering-uniform-well-orders.

*General argument `arguments/choice-full-actual-extensions-everywhere`. It requires that What full-actual-extensions says of the evaluation object holds at every world that counts for necessity there, the universe of sets being allowed to vary with the world. (Unlike extensionally-full, the model need not be an action model.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "every world that counts" may be read as every arrow of some large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: The extension at $r$ may be any set of tuples from $r$, and at $s$ any set of tuples from $s$ in the sense of $V^A$; only the extension at $s$ of an entity of $r$ must be invariant. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: Since $ji=1$, any arrow out of $r$ can be continued to any other arrow out of $r$. Of two arrows out of $s$, the identity can be continued to every arrow, and $j$ and $ij$ can each be continued to the other. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □.2.

The argument directed-dot-two at the identity of every reachable object gives .2 there, so .2 is necessary.

*General argument `arguments/directed-necessary-dot-two`. It requires that At every object reachable from the evaluation point, any two arrows $h,h^{\prime}$ out of it have a common later world, $m\circ h=m^{\prime}\circ h^{\prime}$ for some arrows $m,m^{\prime}$. Here: Any two arrows out of $r$ can be continued to the identity of $r$, and any two arrows out of $s$ to $j$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails Possible Infinity (type t).

At a world with $n$ propositions, the numeral $\operatorname{Suc}^n_t\mathbf{0}_t$, a finite cardinality, holds of the universal property of propositions, so the Axiom of Infinity at type $t$ fails there. It fails at every world, so Possible Infinity at type $t$ fails.

*General argument `arguments/finitely-many-propositions-everywhere`. It requires that There are finitely many propositions at every object reachable from the evaluation point. Here: There are four at $r$ and eight at $s$. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Actuality.

At the evaluation object, and at the target $V$ of any arrow out of it, the proposition $\{1_V\}$ is in the domain. It is true, and every proposition true at $1_V$ contains $1_V$, so it entails every truth. So Actuality holds at every such object, and is necessary.

*General argument `arguments/identity-singletons-actuality`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: At $r$, the proposition true there with the empty name, which is invariant. At $s$, the proposition true there that $j$ carries to the impossible proposition. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At $r$, and at $s$ within its own universe, every set of tuples of arguments is the actual extension of some entity, and finiteness is the same in both universes. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: The members of the infinite ordinal $K$, at both objects. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds Strong Actuality, □Strong Actuality.

Let $V$ be the evaluation object or the target of an arrow out of it, and $w:=\{1_V\}$, in the domain at $V$. It is true at $1_V$. Under an arrow $f$ out of $V$ it becomes $\{k : k\circ f=1_V\}$, the set of retractions of $f$, which has at most one member and so lies below $q$ or below $\neg q$ for every proposition $q$ at $f$'s target. So Strong Actuality holds at $1_V$. A closed sentence holds at an arrow iff it holds at the identity of the arrow's target, so Strong Actuality holds at every world after the evaluation point, and □Strong Actuality holds there.

*General argument `arguments/strong-actuality-unique-retractions`. It requires that At the evaluation object, and at the target of every arrow out of it, the singleton of the identity arrow is in the domain. Here: At $r$, the proposition true there with the empty name, which is invariant. At $s$, the proposition true there that $j$ carries to the impossible proposition. It requires that At the evaluation object, and at the target of every arrow out of it, every arrow out of that object has at most one retraction. Here: The arrow $i$ has the one retraction $j$, and $j$ and $ij$ have none. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Contingent CH with finite proposition algebras or necessary distinctness, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Propositional atomicity and Plenitude with contingent CH, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Reusing the analysis models, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/split-forcing-evaluations-with-finite-proposition-algebras.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
