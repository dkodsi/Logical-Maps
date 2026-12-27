# Retraction with an optional stack or Stone exit [singleton individuals with a Stone exit]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ □Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ □Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **¬ □Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Work in the universe of sets. Two kinds of [[core-and-stages|stage]] alternate, roots and sites: an [[roots-and-entrances|entrance]] leads from a root to a site, and a [[loops-and-returns|return]] from a site to a root. The entrance indices are the natural numbers. A fixed free ultrafilter on them takes the place of the filter of cofinite sets used in [[reduced-power-retraction]]. An entity of relational type at the root is a pair. One part is its actual extension, a set of tuples of root entities. The other is a sequence of extensions at the site, two sequences being identified when they agree for almost all indices, in the sense of the ultrafilter ([[reduced-returns]]). There are loops at the root in one version only. An entity at the site is a pair too: an extension there together with a root entity, which the return gives back. The entrance at $n$ takes a root entity $x$ to the $n$th member of its sequence together with $x$. This structure, with one root and one site, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]]. There is no forcing entrance. No Cohen reals are added. Nothing else is entered, except in the version with a Stone exit. The individuals are the natural numbers at both stages, unaffected by all moves, unless the version says otherwise. The designated point is the initial root. Relational constants denote top.

There is one individual at each stage. In addition every relational entity has a further independent component, an entity of the model Stone retraction with an atomless intermediate algebra at its root, which no entrance or return changes. A proposition is necessary when it is necessary in the retraction and its component is top.

Where a version has more moves, an entity has an extension after each finite sequence of moves, and two tables are identified when they agree along a tree of such sequences in which each member is continued by every return, every loop and almost every entrance. All entities of the kind described are admitted unless a restriction is stated.

*A member of the group Reduced-power retractions, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Finite Weak Rigidity, Finite Inextensibility.

The return sends the entrance extension onto a set containing each fixed current member on almost all columns. In an infinite extension, omit one preimage per column with return indices tending to infinity along the ultrafilter. Each fixed tuple passes necessarily. Both omission tests can be full at any independent exit.

*Write-up: [ultrafilter-stack](ultrafilter-stack.html). Address: `ultrafilter-retraction-construction-stone-exit#return`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Atomicity, Modal Well-Ordering, □Boolean Completeness (type t), □Strong Actuality. Fails □Atomicity (type t), □Rigid Power, □Tame Rigidity, □Weakly Rigid Power.

A truth confined to the actual extension stays atomic on return. The extra coordinate contributes an atomic root factor with complete scalar joins. Its intermediate site has an atomless interval and the Stone retraction obstructs lifting a rigid subrelation.

*Write-up: [ultrafilter-retraction-with-stone-exit](ultrafilter-retraction-with-stone-exit.html). Address: `ultrafilter-retraction-construction-stone-exit#stone-exit`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Axiom of Infinity (type t).

The root has infinitely many propositions, by way of the component in Stone retraction with an atomless intermediate algebra. Every set of properties of propositions is the actual extension of some entity, in particular the set of those with finite extension, and this separates every finite property of propositions from the property of being one. So the propositions are not finite in number.

*Address: `ultrafilter-retraction-construction-stone-exit#infinitely-many-stone-components`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: The last stage $T$ of Stone retraction with an atomless intermediate algebra has two propositions and sees only itself. Take $n=2$. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □McKinsey, McKinsey.

The argument dead-end-mckinsey at the identity of every reachable object gives McKinsey there; a closed sentence holds at an arrow out of the evaluation object just when it holds at the identity of the arrow's target, so McKinsey is necessary, and in particular true.

*General argument `arguments/dead-end-necessary-mckinsey`. It requires that Out of every object reachable from the evaluation point there is a dead-end arrow $h$, with $m\circ h=h$ for every arrow $m$ out of its target. Here: The last stage $T$ of Stone retraction with an atomless intermediate algebra sees only itself, and it can be reached from both stages of the retraction, through the additional component, and from every stage of that model. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails .2.

At a world $h$ in $p$ every later world is in $p$, so $\Box p$ holds there; at a world $h^{\prime}$ in $q$ every later world is in $q$ and so outside $p$, so $\Box\neg p$ holds there. So $\Diamond\Box p\land\Diamond\Box\neg p$ holds at the evaluation point, against .2. This is undirected-dot-two without fullness: in a full model the sets of worlds after two arrows with no common later world are such propositions.

*General argument `arguments/disjoint-persistent-dot-two`. It requires that Two nonempty propositions $p,q$ at the evaluation object are disjoint and persistent: $h\in p$ implies $m\circ h\in p$ for every arrow $m$ out of the target of $h$, and likewise for $q$. Here: In the additional component, the arrows to the last stage $T$ of Stone retraction with an atomless intermediate algebra include isolated points $w_1$ and $w_2$ outside the closed subspace $Z$, whose points are the arrows that pass through $S$. Take the proposition true only after $w_1$ and the proposition true only after $w_2$. The stage $T$ sees only itself. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails B for pure sentences.

The pure sentence $\exists p_1\ldots p_n\bigwedge_{i<j}p_i\ne p_j$ is true at the evaluation object and false at the world $V$ after it and at every world after $V$; so $\Diamond$ of it is false at $V$, and $\Box\Diamond$ of it false at the evaluation object. (The chain's own argument of 25 September, stated once.)

*General argument `arguments/fewer-propositions-after`. It requires that For some $n$, the evaluation object has $n$ distinct propositions, while some world after it, and every world after that one, has fewer. Here: The root has infinitely many propositions, by way of the additional component. The last stage $T$ of Stone retraction with an atomless intermediate algebra has two, and sees only itself. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds Finite Inextensibility, Finite Weak Rigidity.

Let $F$ be a relation at the evaluation object $V$ that is weakly rigid or inextensible, and suppose it has distinct instances $x_0,x_1,\dots$.

First, for each $m$, for almost all $i$ something that has $F$ after $h_i$ returns to $x_m$. If $F$ is weakly rigid it is persistent ([[weakly-rigid-persistent]]), so for almost all $i$ it holds of the image of $x_m$, which returns to $x_m$. If $F$ is inextensible, then for almost all $i$ it is weakly inextensible after $h_i$. Suppose nothing that has it there returns to $x_m$. By (3) some $T$ necessarily holds of everything that has $F$ there, so there $F\le T$; hence whatever has $F$ after the return has $T$. But after the return $F$ holds of $x_m$ again, and $T$ does not.

Let $B_m$ be a set in the filter, included in $D_m$, for whose members $i$ this is so for all of $x_0,\dots,x_m$; we may take $B_0\supseteq B_1\supseteq\cdots$. For $i\in B_0$ let $k(i)$ be the greatest $m$ with $i\in B_m$, which exists since the $D_m$ have empty intersection, and let $b_i$ have $F$ after $h_i$ and return to $x_{k(i)}$. Each $x_m$ is returned to only at indices outside $B_{m+1}$, which are negligible, and nothing else is returned to. So (2) gives an $X$ that necessarily holds of every tuple of $V$, and so of every present instance of $F$, while for every $i\in B_0$ the tuple $b_i$ has $F$ and lacks $X$ after $h_i$. By (1) it is not necessary that whatever has $F$ has $X$. So $F$ is not weakly inextensible, although weakly rigid relations and inextensible relations are. So $F$ has only finitely many instances, and is [[finite-relations|finite]].

*General argument `arguments/finite-extensions-by-omission-with-returns-here`. It requires that At the evaluation object $V$, either every weakly inextensible relation has finitely many instances, or there are entrances $h_i$ from $V$, compared modulo a proper filter on the indices $i$ that contains sets $D_0\supseteq D_1\supseteq\cdots$ with empty intersection (for instance the filter of cofinite sets of natural numbers, or any larger one), such that: (1) what is necessary at $V$ is true after $h_i$ for almost all $i$; and after $h_i$ there is a return such that for each entity $x$ of $V$, for almost all $i$, the return takes the image of $x$ after $h_i$ back to $x$, and what is necessary after $h_i$ is true after the return; (2) if $A$ is in the filter, and $b_i$ is a tuple available after $h_i$ for each $i\in A$, and each tuple of $V$ is what $b_i$ returns to for only negligibly many $i$, then some $X$ at $V$ necessarily holds of every tuple of $V$ but for no $i\in A$ holds of $b_i$ after $h_i$ (one takes $X$ to fail, after $h_i$, only of tuples that return to the same thing as $b_i$); (3) for each tuple $x$ of $V$ and almost all $i$, some entity $T$ available after $h_i$ necessarily holds of every tuple there that does not return to $x$, but after the return does not hold of $x$. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: The entrances are compared modulo the ultrafilter, and each is undone by the return. $X$ omits $b_n$ at the $n$th site and $T$ omits $x$ after the return. When there is a Stone exit both are top there. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: In these versions there is one individual at each stage; in the version with a Stone exit this includes the stages of Stone retraction with an atomless intermediate algebra. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: In these versions there is one individual at each stage; in the version with a Stone exit this includes the stages of Stone retraction with an atomless intermediate algebra. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, retraction with an atomic forecast, 24 December 2026.
- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, the reduced-power retraction, 26 November 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, An entrance that hides a stack, 25 December 2026.
- **Astra via Kodsi, 25 Dec (Stone exit)** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, unrestricted Stone exit, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Relational Choice, maximalist exits and tagged returns, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Symmetries of the stack and retraction, 25 December 2026.
- **New R-to-T via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Inverse images on the stack, 26 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Retraction with a complete atomless quotient, 26 December 2026.
- **Sikorski** — Roman Sikorski, homomorphism extension theorem, Annales de la Société Polonaise de Mathématique 21 (1948), 332–335.

<p class='cert'>Record: <code>topics/classicism/models/ultrafilter-retraction.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
