# Ordinal descent with cofinite exit sequences [mixed]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ □Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **¬ □Atoms are self-atoms (type t).** Necessarily, every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ □Atoms are strong atoms (type t).** Necessarily, every atom is a strong atom.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Self-atoms are strong atoms (type t).** Every self-atom is a strong atom.
- **¬ Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **¬ □Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ □Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **¬ □Finite Rigidity.** Necessarily, every rigid relation, including a proposition, is finite.
- **¬ □5-necessities are two-hat necessary.** Necessarily, whatever is 5-necessary is two-hat necessary. In C this is the identity $\Box_5=\hat{\hat\Box}$.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.

## Definition

At an object of the kind called $R$ there are moves $H_{i,n}$, for a countable ordinal $i$, the *index*, and $n\in\mathbb N$, and a *reset* $J_{i,B}$ for each index $i$ and each closed sentence $B$ of the signature. An entity of relational type is given there by a table, which assigns an extension to each finite word of moves, and which is produced by a system of *states*. Each state has an extension and a countable ordinal *height*, besides any further data mentioned below. Moves of index at least the height change nothing; the others lead to a state whose height is at most their index. After $H_{i,n}$ and then $H_{k,m}$ with $k<i$, the state no longer depends on $n$.

Two tables give the same entity if they agree on a tree that at each of its words keeps, for each $i$, all but finitely many $H_{i,n}$, and keeps every reset and every arrow of any other kind described below. What is true throughout such a tree is necessary, except that exits, where there are any, impose a further condition. So a single $H_{i,n}$ acts on tables but not on entities, and this is not literally an [[action-model|action model]].

Start from [[ordinal-resets]], whose one object, of the kind $R$, has cuts, which erase markers, as a third kind of move. This is now the *source*. At every world there is in addition, for each target listed below, a sequence of exits indexed by $\mathbb N$. Each state carries, besides its extension, its height and its finite set of markers, one entity of the target for each exit. For two tables to give the same entity they must also have, at each word of the tree, the same values at all but finitely many exits; and what is necessary must be necessary at almost all the exits of each word of the tree. Evaluation is at the source, at the empty word.

There are three targets: the full action model on $\{1,a\}$ with $a^2=a$ and one individual, with any value allowed; the full action model on the additive monoid of natural numbers with infinitely many fixed individuals, where only constant tables are allowed as values; and a model of integer stages of paired points, like [[integer-stages-paired-individuals-glued-constants]] with one individual, where the only values allowed are those with one extension at every arrow, up to translation of the stages. The constants are [[gluing|glued]] at the source: after a reset for a sentence they behave as an interpretation chosen to make it true.

*A member of the group Moves that lower an ordinal, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Axiom of Infinity (type e), Axiom of Infinity (type t), Atomlessness, Necessity of Second-Order Analysis. Fails □Axiom of Infinity (type e), □Axiom of Infinity (type t), □Atomlessness, □Atoms are self-atoms (type t), □Atoms are strong atoms (type t), Self-atoms are atoms (type t), Self-atoms are strong atoms (type t).

Terms use the old state products and evaluate the exit coordinates in their own full domains. The exit images are closed under those evaluations. A necessary assertion must hold throughout the appropriate cofinite sets of exits, allowing local finiteness and infinity tests to separate.

*Write-up: [ordinal-exits](ordinal-exits.html). Address: `ordinal-exits-finite-target-mixed#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Grz, Witnessed Possibility. Fails Possibly Witnessed Possibility, □Grz, □McKinsey, □Irrecoverability, □Finite Rigidity, □5-necessities are two-hat necessary.

*At the source.* The resets are those of [[ordinal-resets]]. For Grz argue by induction on the height as in the finite case; the values at the other two targets that a proposition of the source can have are settled there, being constant.
*At the second target*, the additive monoid of natural numbers with infinitely many fixed individuals, the proposition that is true at the even numbers refutes McKinsey, Grz and Irrecoverability, and the property of being an individual is rigid and infinite. So none of these principles is necessary, nor is Finite Rigidity.
*At the third target* the proposition that the stage is below $1$ is 5-necessary but not two-hat necessary, as in [[integer-stages-paired-individuals-glued-constants]].
*Possibly Witnessed Possibility.* Let $p$ be the universal closure of a relational constant. At the second target some entity makes the following true: $p$, and necessarily if $p$ then possibly $p$ is false and possibly true again. No entity makes it true at the source, by Grz, or at the first target; and the constant itself has a settled value at the other two. So the condition is possible for some entity, but not possible for the constant.

*Write-up: [ordinal-exits](ordinal-exits.html). Address: `ordinal-exits-finite-target-mixed#case-mixed`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Finite Weak Inextensibility.

Suppose the extension of $F$ is infinite, and let $b_0,b_1,\dots$ be distinct members of it. Choose countable ordinals $k<j$ greater than the heights of $F$ and of all the $b_n$, and use the relation that omits $b_n$ after $H_{j,n}$. After such a move $F$ still holds of $b_n$, so $F$ does not entail the relation. But a given tuple becomes $b_n$ after $H_{j,n}$ for at most one $n$, or for finitely many when there are cuts: what it becomes after a further move of index $k$ does not depend on $n$, whereas that move leaves each $b_n$ as it was. So every member of the extension of $F$ necessarily has the relation, and $F$ is not weakly inextensible.

*Write-up: [ordinal-resets](ordinal-resets.html). From the group *Moves that lower an ordinal*, shared argument `descending-ordinals#ordinal-omissions`. It requires that Evaluation is at an object of the kind $R$. For any relation $F$ and distinct tuples $b_0,b_1,\dots$ in its extension there is a relation that omits just $b_n$ after $H_{j,n}$, until the next move of lower index, for some $j$ greater than the heights of all of these, and that is full after any exit or switch. Here: By the construction; one marker lists the supports of all the $b_n$. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Relational Choice, Intensional Choice, Transversal, .2, Countable Boolean Completeness (type t), Analytic Necessitism.

*.2* fails since some proposition is made necessary by one reset and impossible by another. *Countable Boolean Completeness*: let infinitely many propositions be true after just the moves $H_{0,n}$ with $n$ in one of infinitely many disjoint infinite sets, one set for each. From any upper bound one can remove one $n$ from each set. *Choice*: the propositions that say that the constant marker $(b,k)$ survives are distinguished by cuts, but once all markers are erased no symmetry can be broken. So the property of being one of them has no instance that can be singled out by an intension, and no admitted relation chooses between the two markers $(b,0)$ and $(b',0)$ from the property of being one or the other. For *Transversal* use the property that holds of the survival of $(b,k)$ for each $k$ with $b$ fixed: a relation with the same extension that is fixed by the translations of $b$ would do without markers for $b$ altogether. *Analytic Necessitism*: the sets of numbers are all represented, so there is a real number structure, but by Finite Weak Inextensibility no infinite property is rigid.

*Write-up: [ordinal-resets](ordinal-resets.html). From the group *Moves that lower an ordinal*, shared argument `descending-ordinals#marker-tests`. It requires that There are markers and cuts, with the symmetries of [[ordinal-resets]], and values at any exits may be chosen empty throughout, or full throughout. Here: By the construction. The values allowed at the exits include the empty and the full extension at every arrow. It requires that Evaluation is at an object of the kind $R$. For any relation $F$ and distinct tuples $b_0,b_1,\dots$ in its extension there is a relation that omits just $b_n$ after $H_{j,n}$, until the next move of lower index, for some $j$ greater than the heights of all of these, and that is full after any exit or switch. Here: By the construction; one marker lists the supports of all the $b_n$. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: After any exit to the full action model of the monoid $\{1,a\}$ with one individual every type is finite, there being two arrows; and what is necessary is true at almost all of these exits. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type e).

Let $v$ and $n$ be as the condition says. By the argument boundedly-many-individuals, with $v$ in place of the evaluation object, Potential Infinity (type $e$) fails at the identity arrow of $v$: the numeral $\operatorname{Suc}^{n+1}_e\mathbf 0_e$ is a finite cardinality there and holds of no property at the identity arrow of any object reachable from $v$. A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which Potential Infinity fails, and its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-individuals-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ individuals. Here: Among the exits at each world are infinitely many to the full action model on $\{1,a\}$, with $a^2=a$ and one individual. It has a single object, with one individual and four propositions. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails □Potential Infinity (type t).

As for individuals (the argument boundedly-many-individuals-somewhere), at type $t$. With $v$ and $n$ as the condition says, the numeral $\operatorname{Suc}^{n+1}_t\mathbf 0_t$ is a finite cardinality at $v$ and holds of no property of propositions at the identity arrow of any object reachable from $v$, so Potential Infinity (type $t$) fails at the identity arrow of $v$, and at the arrow into $v$; its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-propositions-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ propositions. Here: Among the exits at each world are infinitely many to the full action model on $\{1,a\}$, with $a^2=a$ and one individual. It has a single object, with one individual and four propositions. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: Divide the numbers $n$ of the moves of priority $0$ into infinitely many infinite sets $D_0,D_1,\dots$, and let $p_k$ be true immediately after those numbered by members of $D_k$ and false elsewhere. In terms of states: the initial state of $p_k$ is false and has height $1$, so that moves of positive index change nothing; $H_{0,n}$ leads to a state of height $0$ that is true just when $n\in D_k$, and a reset of index $0$ to a false one. A proposition $z$ entailed by every $p_k$ is true after all but finitely many of those in each $D_k$; choose the least such $d_k$ in each $D_k$ and let $r$ be true immediately after those numbered $d_0,d_1,\dots$. Then $r$ is compatible with $z$, and is incompatible with $p_k$, since they overlap at one number only and tables that agree at all but finitely many numbers are identified. Components at exits are false. The symmetries and the restrictions on tables do not affect these propositions, so the property that holds of just the $p$'s, and the pairing with numerals, continued unchanged wherever those restrictions require, are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Finite Weak Inextensibility.

Let $F$ be a relation at the evaluation object $V$ whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves-here`. It requires that At the evaluation object $V$, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority, with $X$ omitting $b_n$ after the $n$th move of a single priority above all the bounds involved, the heights of countably many states having a countable bound. One marker lists the supports of all the $b_n$, and $X$ is full once that marker is erased; a given tuple has only finitely many images under cuts, so it still becomes some $b_n$ for only finitely many $n$. $X$ is also full after a reset and at the exits. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/ordinal-exits-finite.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
