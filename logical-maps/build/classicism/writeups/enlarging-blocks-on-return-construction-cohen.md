# Enlarging a block of labels on return [labels as Cohen reals]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **□Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **¬ Rigid Power.** If a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Potential Infinity (type t).** For every natural number, there could be at least that many propositions: each number counted at type $t$ possibly holds of some property of propositions.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

At a stage $R$ there is an infinite stock $A$ of *labels*, and an entity must be unchanged by all permutations of $A$ that fix some finite set ([[external-support]]). From $R$ one goes to a stage $S$ with infinitely many further labels $B$, where the permutations must keep $A$ and $B$ separate, and then again to an $R$, whose stock is $A\cup B$ with all its permutations. What an entity of the first $R$ is at $S$ may not depend on any label in $B$. The composite of the two moves is a map $k$: to find $kx$, rename the labels by a one-to-one map of $A$ onto $A\cup B$ that fixes a finite support of $x$; the choice makes no difference. The labels are the indices of Cohen reals, that is, of new sets of natural numbers. The individuals are the natural numbers. The truth value of a statement at a stage with stock $A$ is an element of the Boolean algebra that adds the reals with indices in $A$, and entities are names whose extensions have such values. There are three kinds of stage, and an arrow leads from $R$ both to $T$, from which one returns to $R$ with the same stock, and to $S$. From $S$ one goes on to a stage $T$ with the larger stock, and from there to $R$ with the larger stock. An entity of $R$ has three independent extensions, at $R$, at $S$ and at $T$; one of $T$ has its own extension and an entity of $R$ as its return; one of $S$ has its own extension, one at the $T$ that follows, and an entity of the old $R$, whose image under $k$ comes after that. The generic reals make the truth values definite, and a countable part of the universe of sets is used so that they exist. Individual constants denote zero. The model is evaluated at $R$. Relational constants denote the top elements.

*A member of the group A ground and its forcing extension, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Gallin Extensional Comprehension, Plenitude.

*Gallin's comprehension principle*: given an extension $E$ at $R$, let a relation hold at the next stage of the tuples whose return has the image of $E$ under $k$. It agrees with $E$ on tuples that come from $R$, and so do its later images. *Plenitude*: let a function be given on the entities of $R$. An operation can be given the right values separately at each stage that follows $R$ directly, since distinct entities of $R$ remain distinct there; and nothing more is needed for its value to be the given one, as every later stage is reached through these and by $k$.

*Write-up: [enlarging-blocks-on-return](enlarging-blocks-on-return.html). Address: `enlarging-blocks-on-return-construction-cohen#return-tests`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Atomicity, □Atomicity (type t), □Boolean Completeness (type t). Fails Rigid Power.

One relation of $R$ entails another just if its three extensions are included in the other's, so a relation with a single tuple in a single one of them is an atom. The propositions are finite in number at every stage. *Rigid Power* fails: the property of being an individual is rigid. At $S$ consider the test that a property passes at the next stage if its extension there differs from every one of the new reals with indices in $B$. Every rigid property of numbers that exists at $S$ passes, since its extension never changes and is not one of these reals; but at the next stage each of the new reals is the extension of a rigid property that does not pass. So the property of being a rigid subproperty is not weakly inextensible at $S$.

*Write-up: [enlarging-blocks-on-return](enlarging-blocks-on-return.html). Address: `enlarging-blocks-on-return-construction-cohen#new-reals`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals), at type $t$. Let $n$ bound the number of propositions at the objects reachable from the evaluation point. The numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ denotes a finite cardinality, and at the identity arrow of a reachable object it holds of no property of propositions, a property it holds of having $n+1$ instances any two of which are distinct, hence literally distinct. A closed sentence holds at an arrow exactly when it holds at the identity arrow of the arrow's target, so at no world does that numeral hold of a property, and Potential Infinity (type $t$) fails. No choice is used.

*General argument `arguments/boundedly-many-propositions`. It requires that There is a natural number $n$ such that every object reachable from the evaluation point has at most $n$ propositions. Here: By the count just given there are never more than thirty-two. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Possible Infinity (type t).

At a world with $n$ propositions, the numeral $\operatorname{Suc}^n_t\mathbf{0}_t$, a finite cardinality, holds of the universal property of propositions, so the Axiom of Infinity at type $t$ fails there. It fails at every world, so Possible Infinity at type $t$ fails.

*General argument `arguments/finitely-many-propositions-everywhere`. It requires that There are finitely many propositions at every object reachable from the evaluation point. Here: A proposition is given by finitely many independent truth values: two at $R$ and three at $S$ in the version with labels as individuals; three at $R$, five at $S$ and four at $T$ in the other. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Axiom of Infinity (type e).

In an action model a closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, closed terms denoting entities that every arrow carries to the corresponding denotations at its target (in a one-world or Kripke-style model, the reachable objects are the worlds the evaluation point sees); so it suffices that the Axiom of Infinity at type $e$ holds at the identity arrow of every reachable object $v$. Fix such a $v$, and let $\Phi$ be the entity of type $(et)t$ in the domain at $v$ that holds there of exactly the properties with finite extension. The domain is closed under the operations defined by closed terms, so it contains $W:=\lambda Y^{(et)t}\, .\,\forall X^{et}\, .\,YX\to\Phi X$, which holds at $1_v$ of exactly the cardinalities holding there only of properties with finite extension. $W$ holds of $\mathbf 0_e$, which holds only of properties with empty extension. It passes from $Y$ to $\operatorname{Suc}_e Y$: if $\operatorname{Suc}_e Y$ holds of $X$, then $Xy$ and $Y(\lambda u\, .\,Xu\land u\ne y)$ for some $y$, and since identity at $e$ is literal at $1_v$ the extension of $\lambda u\, .\,Xu\land u\ne y$ is that of $X$ less $y$, which is finite as $W$ holds of $Y$; so $X$ has finite extension. Hence every $Z$ that is a finite cardinality at $1_v$ falls under $W$, and does not hold of $\lambda u\, .\,\top$, whose extension, all the individuals at $v$, is infinite. The step from the domain's entity $\Phi$ is what rules out a nonstandard finite cardinality: without it the impredicative ancestral ranges only over the domain's properties of cardinalities, which need not include one that excludes the universal property. No choice is used: "finite" means in bijection with a natural number, and an infinite set need not be Dedekind infinite.

*General argument `arguments/necessary-axiom-of-infinity-individuals`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Identity is literal, two entities differing in extension at some later stage. The set of properties with a finite extension is unchanged by all the permutations. (Where the labels are Cohen reals, the generic reals are added to a transitive universe, so that what is finite in the extended universe is finite.) It requires that There are infinitely many individuals at every object reachable from the evaluation point. Here: Every stage has infinitely many individuals. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □.3.

At any object that can be reached: suppose .3 fails for $p$ and $q$: some world seen has $\Box p\land\neg q$ and some world seen has $\Box q\land\neg p$. Then $p$ is necessary at the first and $q$ at the second, but $p$ is false at the second and $q$ at the first, against the condition. So .3 is true at every world, and hence necessary.

*General argument `arguments/nested-futures-necessary-dot-three`. It requires that What nested-futures says of the evaluation object holds at every object that can be reached from it, itself included. Here: A proposition of $R$ that is necessary at some later stage has the top element as its image at some $R$, so it was the top element already, since $k$ is one-to-one. A proposition of another stage that is necessary at some later one has the top element as its value at the $R$ that follows, and it is true at the stages between; so it is true at every later stage. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Actuality, □Truths are two-hat necessary.

At any object in question, a true proposition entailing every truth is what Actuality asks for. Let $p$ be true, and let $a$ be the proposition of the condition; $a$ is true and entails $p$. We show that $a$ is not ND-possible at any arrow $h$ at which it is false. Some proposition $v$ true at $h$ is impossible at every later arrow at which $a$ is true. So at $h$ it is necessary that if $v$ is possible, $a$ is false: $v$ witnesses that $\neg a$ is ND-necessary at $h$. So necessarily, if $a$ is ND-possible then $a$, and hence $p$, is true. Thus $a$ is a truth whose ND-possibility necessitates $p$, which is what it is for $p$ to be two-hat necessary. All this holds at the target of every arrow out of the evaluation object, so both principles are necessary.

*General argument `arguments/regained-at-a-loss-everywhere`. It requires that At the evaluation object, and at the target $V$ of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there; and for every arrow $h$ out of $V$ at which $a$ is false, some true proposition in the domain at the target of $h$ is impossible at every later arrow at which $a$ is true again. In a model that is not literally an action model, “arrow” means “world seen”, and sets of worlds that necessity disregards are left out. Here: At $R$ let $a$ be true at that stage and false at the ones that follow it directly, so that $ka=a$. At any other stage the proposition true there, and false in every other part, including the entity of $R$ that belongs to it, is false for good after any move; and any move that leads away from $R$ and back to an $R$ passes through such a stage. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Enlarging a block of labels on return, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/enlarging-blocks-on-return.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
