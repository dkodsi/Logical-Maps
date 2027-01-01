# Class-reflecting surjections with free words [at a root before it]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.
- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Vanishing Actuality.** There is an actual-world proposition that is, necessarily, impossible if false: a true proposition that entails every true proposition and that is true at every world from which it is possible.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Persistent Comprehension.** Every relation, including a proposition, is coextensive with a persistent one.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ □Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ □Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ .3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ ND (type t).** Distinct propositions are necessarily distinct.
- **¬ Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.

## Definition

A symmetric ideally-full model with finite pinning sets over one object $K$, or a root in front of it, whose arrows are those of a product of a monoid of surjections with free words. The constants of Σ are interpreted by compactness.

Let $U$ be a countable set divided by an equivalence relation $E$ into infinitely many infinite classes. An arrow of the one object $K$ is a pair $(u,h)$ of a finite word $u$ in two letters and a surjection $h$ of $U$ onto itself that reflects $E$: points sent into one class were in one class. Following $(u,h)$ by $(w,k)$ gives $(uw,kh)$. The symmetries of $K$ are the pairs of the empty word and an automorphism of $E$. So these are the arrows of [[symmetric-class-reflecting-surjections]] together with a word that each arrow lengthens.

An individual of $K$ is a function $x$ from finite words to $U$ with finitely many values; the arrow $(u,h)$ takes it to the function whose value at $w$ is $h(x(uw))$. An entity of relational type has an extension at each arrow. The extension at $(w,k)$ depends, for all $w$ alike, only on $w$ and on what $k$ does to some fixed finite set of points; and when $k$ is followed by a symmetry the extension is moved by that symmetry.

For any finite number of the sentences to be witnessed, constants can be given values at $K$ that are put together from the witnesses, each on the arrows whose word begins in its own way; at $R$, constants denote the entities with these values and empty actual extension. The model is obtained from these by compactness, with both objects kept.

Put a new object $R$ before $K$. Its only loop is its identity, and it has one [[roots-and-entrances|entrance]] $j:R\to K$, which can be followed by all arrows of $K$. Let $F$ be a finite set of at least two points of $U$, large enough for the values given to the constants. The individuals of $R$ are the individuals of $K$ whose values are in $F$, and $j$ leaves them as they are. An entity of relational type at $R$ consists of an arbitrary extension there and an entity of $K$ whose extension at $(w,k)$ depends only on $w$ and on what $k$ does to $F$, its transport along $j$. Evaluate at $R$.

*A member of the group Symmetric ideally-full models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Boolean Completeness (type t).

At $K$, let a property of propositions depend only on a finite set $N$ of points. The greatest lower bound of its instances is the proposition true at $(w,h)$ when all of them are true at $(w,k)$ for every $k$ that agrees with $h$ on $N$. It is admitted. To see that every lower bound entails it, move the points on which the lower bound depends off those on which a given instance depends, except for points of $N$; one reflecting surjection can then do what is prescribed on both. At $R$ every proposition depends only on $F$, so the conjunction of any set of propositions, arrow by arrow, is admitted.

*Write-up: [reflecting-surjections-with-words](reflecting-surjections-with-words.html). Address: `reflecting-surjections-with-words-construction-source#scalar-meets`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Rigid Comprehension, Relational Choice. Fails □Weakly Inextensible Comprehension, □Relational Choice, □Transversal Choice.

*Rigid Comprehension*: given a set of tuples at $R$, take the relation that holds at each later arrow of just their images. All of them depend only on $F$, so this relation does too, and it is rigid. *Relational Choice* holds because every extension is available at $R$. The other three fail because Weakly Inextensible Comprehension, Relational Choice and Transversal Choice fail at $K$, the last for the division of individuals according to the class of their value at the empty word.

*Write-up: [reflecting-surjections-with-words](reflecting-surjections-with-words.html). Address: `reflecting-surjections-with-words-construction-source#rigid-images`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Truths are ND-necessary.

At $R$ the proposition true just at the identity is true, entails every truth, and is impossible if false. At $K$ let $p$ be a truth that depends only on the finite set $N$. Let $\delta$ be true at the arrows with empty word whose map $h$ is one-to-one on $N$ and preserves $E$ there. Such a map agrees on $N$ with an automorphism of $E$, so $\delta$ entails $p$. And if a later arrow is in $\delta$ so was the earlier one: its word was empty, and if $kh$ is one-to-one on $N$ and preserves $E$ there, so does $h$, because $k$ reflects $E$. So $\delta$ is true, and whatever makes it possible makes $p$ true.

*Address: `reflecting-surjections-with-words-construction-source#truths-with-their-words`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-27.*

### Holds Transversal Choice, Relational Choice, Well-Ordering.

Let $M$ be the universe of the condition; it satisfies Choice, and the domains at the evaluation object are sets in it. Transversal Choice: the extension of an equivalence relation on a type is a set in $M$, so $M$ has a set with exactly one member in each class. That set is the extension of some property, and this property is a transversal. Relational Choice: the extension of a serial relation is a set in $M$ in which every input has an output, so $M$ has a subset of it that is a function defined on every input, and this is the extension of some relation. Well-Ordering: $M$ has a well-order of the domain of the type, and this is the extension of some relation $R$; the extension of any property is a set in $M$, so it has an $R$-least member if it is not empty. None of the three principles contains a modal operator, so extensions at the evaluation object are all that matters. The identity in the definition of a functional relation is genuine identity there: singletons are extensions, so distinct entities at the evaluation object differ in some property. In a Boolean-valued universe these are theorems of set theory about the sets of that universe, so they have value one. In an ultraproduct the principles hold because they hold in each factor.

*General argument `arguments/choice-full-actual-extensions`. It requires that At the evaluation object every set of tuples from the domains there is the extension of some entity there. More generally, the sets may be taken in a universe $M$ that satisfies Zermelo set theory with Choice (the universe of sets, a set model of the theory, or a forcing extension read through names or Boolean values): the domains are then sets of $M$, and the extensions of the relational entities are exactly the sets of tuples in $M$. If the model is an ultraproduct or is obtained by compactness, this is required of each factor. (Unlike extensionally-full, the model need not be an action model.) Here: In each of the models from which this is obtained by compactness, the extension at $R$ is arbitrary. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails .3.

Let $h\in p\setminus q$ and $h^{\prime}\in q\setminus p$. Since $p$ is persistent, every world after $h$ is in $p$, so $\Box p\land\neg q$ holds at $h$; symmetrically $\Box q\land\neg p$ holds at $h^{\prime}$. So $\Diamond(\Box p\land\neg q)\land\Diamond(\Box q\land\neg p)$ holds at the evaluation point, against .3. This is incomparable-dot-three without fullness: in a full model the sets of worlds after two incomparable arrows are such propositions, and in a restricted model it is enough that some persistent propositions cross, such as the sets of arrows identifying two given points.

*General argument `arguments/crossing-persistent-dot-three`. It requires that Two propositions $p,q$ at the evaluation object are persistent, $h\in p$ implying $m\circ h\in p$ for every arrow $m$ out of the target of $h$ (and likewise for $q$), and neither includes the other. Here: In each of the models from which this is obtained by compactness, the propositions that the word of an arrow (out of $R$, of what follows $j$) begins with the first letter, and with the second. Later arrows lengthen the word at its end. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: In each of the models from which this is obtained by compactness, the propositions that the word of an arrow (out of $R$, of what follows $j$) begins with the first letter, and with the second. Later arrows lengthen the word at its end. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails ND (type t), Plenitude.

Let $h$ be an arrow other than the identity, and $p$ the proposition true at the identity only. Then $p\ne\bot$, but $h$ carries both to $\bot$. So Distinctness is Necessary (type t) fails. Plenitude fails for the relation $U$, of type $ttt$, whose actual extension relates $p$ to $\top$ and every other proposition to $\bot$; the condition provides it, and it is functional. An operation $X$ of type $tt$ with $Xp=\top$ and $X\bot=\bot$ would give, applying its transport along $h$ to $\bot$, both $\top$ and $\bot$, which are distinct at the target of $h$.

*General argument `arguments/isolated-free-root-nonidentity`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: In each of the models from which this is obtained by compactness, nothing returns to $R$, whose only loop is its identity. The extension at $R$ is arbitrary, and the entity of $K$ with every extension empty depends on no point. It requires that Some arrow out of the evaluation object is not its identity. Here: The entrance $j$. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Strong Actuality, Vanishing Actuality, Truths are ND-necessary, Inextensible Comprehension, Persistent Comprehension, Transversal.

By the first part of the condition, the transport of $E^\circ$ along any arrow $h$ other than the identity has an empty extension at every arrow, so it is the bottom element; for the extension of $h\cdot E^\circ$ at $k$ is that of $E^\circ$ at $k\circ h$, which is not the identity. Let $p$ be the proposition true at the identity only.

*Strong Actuality, Vanishing Actuality.* $p$ is true, and it entails every truth. After any other arrow it is bottom, so there it entails everything, and $\Diamond p\to p$ holds. So necessarily $p$ entails every proposition or its negation, and necessarily it is true if possible.

*Truths are ND-necessary.* If $q$ is true, then $\Box(\Diamond p\to q)$, since $\Diamond p$ is true at the identity only; and $p$ is true.

*Inextensible and Persistent Comprehension.* Let $X$ have actual extension $E$. $E^\circ$ is coextensive with $X$. It is inextensible: if $Y$ is necessarily true of each member of $E$, then $E^\circ\le Y$, since the extension of $E^\circ$ is empty except at the identity; and after any other arrow $E^\circ$ is bottom. The complement of $D^\circ$, where $D$ is the complement of $E$, is also coextensive with $X$; it is true of everything after every other arrow, so it is persistent.

*Transversal.* Let $\mathcal F$ be the set of all $E^\circ$ for $E$ a set of entities of type $\sigma$. By the condition some property, $\mathcal F^\circ$, has $\mathcal F$ as its actual extension. Any property with actual extension $E$ is coextensive with $E^\circ$ and with no other member of $\mathcal F$.

*General argument `arguments/isolated-free-root`. It requires that The model is an action model, its domains perhaps restricted. No arrow out of the evaluation object, other than its identity, can be followed by an arrow that makes the composite the identity. For every relational type and every set $E$ of tuples from the domains there, the domain contains the entity $E^\circ$ whose actual extension is $E$ and whose extension at every other arrow is empty. Here: In each of the models from which this is obtained by compactness, nothing returns to $R$, whose only loop is its identity. The extension at $R$ is arbitrary, and the entity of $K$ with every extension empty depends on no point. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: In each of the models from which this is obtained by compactness, take the universe itself at both objects. At $R$ every set of tuples is an actual extension, and the group is trivial. At $K$ take the symmetries, with the subgroups that fix some finite set of points. An individual is fixed by the symmetries that fix its values. A set $D$ of tuples fixed by the symmetries that fix a finite set $N$ is the actual extension of the entity with extension $gD$ at an arrow whose word is empty and whose map agrees on $N$ with a symmetry $g$, and empty extension at every other arrow. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Truths are ND-necessary, Vanishing Actuality.

Let $a$ be the proposition of the condition. It is true and entails every truth. No world outside $a$ sees a world in $a$, so $\Box(\Diamond a\to a)$. That is Vanishing Actuality. If $p$ is true, $a$ entails $p$, so $\Box(\Diamond a\to p)$, and $a$ witnesses that $p$ is ND-necessary.

*General argument `arguments/nd-necessity-isolated-actual-world`. It requires that The actual-world proposition $a$ is in the domain and entails every truth, and no world outside $a$ sees a world in $a$. Here: The proposition true just at the identity of $R$ is admitted, and nothing returns to $R$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr; clause for Vanishing Actuality, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-09-23.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The finite-support, symmetric and full action models' copies (eight records) stated once for the topic; what varied, why no world outside the actual world sees back into it, is each record's reason for meeting actual-world-isolated.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Clause for Vanishing Actuality added, and the proof stated so as to give both. The Lean proof covers only the first clause.

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: In each of the models from which this is obtained by compactness, the property that holds at every arrow of the properties with finite extension there depends on no point and is preserved by the symmetries. Identity is literal, since the property that holds at each arrow just of the image of a given entity is admitted. It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: The functions with values in a set of two points, which may be taken in $F$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: In each of the models from which this is obtained by compactness, the property that holds at every arrow of the properties with finite extension there depends on no point and is preserved by the symmetries. Identity is literal, since the property that holds at each arrow just of the image of a given entity is admitted. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: For each $n$, the proposition that the word of an arrow has length $n$; it depends on no point. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: Relational Choice is true at $R$ and false at $K$, which has arrows only to itself. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: In each of the models from which this is obtained by compactness, the proposition that the word of an arrow (out of $R$, of what follows $j$) has even length; count it true at the identity of $R$. One more letter makes it false and a second true again. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: In each of the models from which this is obtained by compactness, the proposition that the word of an arrow (out of $R$, of what follows $j$) has even length; it is false at the identity of $R$. Every arrow has later ones with words of either parity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails □Atomicity, □Atomicity (type t).

[[reflecting-surjections-with-words]] is seen from this model: The entrance $j$ leads from $R$ to $K$, whose entities are all kept. So every pure sentence necessary here is true there. Not necessary here, since they or their necessitations fail there: [[atomicity-r]], [[atomicity-t]].

*Address: `reflecting-surjections-with-words-construction-source#sees-reflecting-surjections-with-words`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-27.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Class-reflecting surjections with free words and a common pin, 26 December 2026.
- **Dorr, class-reflecting surjections** — Cian Dorr, class-reflecting surjections of infinitely many infinite classes, 16 October 2026, with Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.

<p class='cert'>Record: <code>topics/classicism/models/reflecting-surjections-with-words.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
- **Background: Boolean Completeness does not imply Rigid Comprehension.** Dorr, Cian. Boolean Completeness does not imply Rigid Comprehension. Unpublished draft in progress, 30 July 2026, 27 pages. All page, proposition and lemma locators for this source refer to that draft. Parts of the draft were drafted with AI assistance; its mathematical claims are attributed to the author. — §3, Definitions 15–18 and Proposition 20
