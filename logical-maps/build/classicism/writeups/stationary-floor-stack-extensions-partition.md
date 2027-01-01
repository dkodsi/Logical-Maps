# A stationary floor under reduced-power layers [values in a Boolean algebra]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the version with values in a Boolean algebra, 25 December 2026.</p>

## Package

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **□Finite Rigidity.** Necessarily, every rigid relation, including a proposition, is finite.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **5.** Every possible proposition is necessarily possible.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

There is a [[core-and-stages|stage]] for each depth 0, 1, 2, …, and one uncountable set of individuals, the same at every stage and unaffected by all moves. A relational entity at depth 0 is a sequence $(E_0,E_1,\dots)$ in which $E_i$ is a set of tuples of entities of depth $i$; its actual extension is $E_0$. A relational entity at depth $d>0$ has three parts: an actual extension; a *forecast*, which assigns to each nonempty finite sequence $s$ of natural numbers a set of tuples of entities of depth $d+|s|$; and a predecessor, an entity of depth $d-1$. Forecasts are identified when they agree at every nonempty member of some tree of sequences in which each member has all but finitely many of its one-step continuations.

The [[loops-and-returns|return]] from depth $d>0$ takes an entity to its predecessor. The [[roots-and-entrances|entrance]] at a number $n$ leads from depth $d$ to depth $d+1$ and makes the old entity the predecessor of the new one. For $d>0$ the new extension is the forecast at $n$, and the new forecast is the part of the old one beyond $n$. For $d=0$ the new extension is $E_1$ and the new forecast assigns $E_{1+|s|}$ to $s$, whatever $n$ is. A proposition is necessary when it is true now and after any number of returns followed by almost any sequence of entrances, "almost any" being understood as for forecasts. The model is evaluated at depth 0. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]]. In this version there are only countably many individuals, and extensions are not sets. Fix an uncountable set $I$, and let $B$ be the complete Boolean algebra of the forcing that adds, by countable approximations, a partition of $I$ and, by finite approximations, a Cohen real for each cell of it. An extension is a function from tuples to $B$, and truth is computed in $B$; identity takes only the values 0 and 1. Otherwise entities, moves and the comparison of forecasts are as described. An entity is admitted when it has a countable support under the permutations of $I$ ([[external-support]]). Individual constants denote one fixed individual and relational constants top.

*A member of the group Reduced-power stacks, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Analytic Necessitism, □Finite Rigidity, □Atomlessness, □Vicinity. Fails Tame Rigidity.

*Analytic Necessitism* holds because there are no real number structures. Such a structure would have a countable support. Take an index $i$ in a cell of the partition that avoids it, and the set of those numbers of the structure at which the Cohen real of that cell has a one. A real of the structure would code this set. But the forcing makes $i$ equivalent to indices outside the support of that real, so an exchange of indices would leave the real unchanged and yet change the set. *Atomlessness*: each nonzero value of a proposition can be divided into two nonzero parts, and there are countably many values to divide. *Vicinity*: at any stage the proposition with value 1 there and 0 elsewhere is true, and necessarily entails that a given truth is possible. *Tame Rigidity* fails: at the floor the property of being an individual is weakly rigid, but after one entrance it is not weakly inextensible, since a property can omit a different individual after each further entrance. The same kind of omission shows that infinite relations are not rigid.

*Write-up: [the-partition-valued-stationary-floor](the-partition-valued-stationary-floor.html). Address: `stationary-floor-stack-extensions-partition#repeated-real-labels`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds 5.

From any stage one can go back to the floor by returns, and this gives exactly the entity one started from. Whether a proposition is identical to top has value 0 or 1. So if a proposition of the floor is possible it remains possible after every move.

*Address: `stationary-floor-stack-extensions-partition#the-floor-is-recovered`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type e).

There are infinitely many individuals at every stage, and moves do not affect them. At each depth let $F$ be the property of properties of individuals whose value at $E$ is the Boolean value of the statement that $E$ has finitely many instances. It has empty support. With value 1 it holds of the empty property and is preserved by the addition of one instance, so it holds of every property with finitely many instances in the sense of the Axiom of Infinity. Its value at the property of being an individual is 0.

*Address: `stationary-floor-stack-extensions-partition#finiteness-in-the-algebra`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Finite Inextensibility.

Let $F$ be inextensible at some positive depth, and let $E$ be its extension there. After almost every entrance, every member of $E$ is what some instance of $F$ there returns to; otherwise a relation that omits one such member after the return, and holds of everything elsewhere, would necessarily hold of every instance of $F$ without being entailed by it. If $E$ were infinite, choose for the entrances $n$ instances $b_n$ that return to different members of $E$, and let a relation omit just $b_n$ after the entrance $n$. Any given tuple is omitted after at most one entrance, but $F$ does not entail the relation. So $E$ is finite. At depth 0, where the entrances may all look the same, the first step shows that every instance of an inextensible relation is what one of its finitely many instances at depth 1 returns to.

*Write-up: [stationary-floor-stack](stationary-floor-stack.html). From the group *Reduced-power stacks*, shared argument `reduced-power-stacks#omission-on-return`. It requires that The stages are numbered by depth. An entrance leads from each depth to the next, and a return from each positive depth undoes it. At every positive depth an entity has an independent extension at each entrance, up to a negligible set of entrances. A relation may omit any one tuple from any one of its extensions, and countably many omissions may be combined. Here: From depth $d+1$ the return leads to depth $d$ and undoes the entrance. At positive depths the forecast has an independent value at each entrance. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails □Countable Boolean Completeness (type t).

At the object given by the condition, Countable Boolean Completeness fails at type $t$, so it is not necessary there or at the evaluation point. Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join-somewhere`. It requires that At some object reachable from the evaluation point there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. In a model that compares tables along a filter or trees, a reachable object is the target of some entrance in every set of entrances belonging to the filter. Here: At depth 1 divide the entrances into infinitely many infinite sets $D_0,D_1,\dots$, and let $p_k$ have value one after the single entrances numbered in $D_k$ and value zero elsewhere, with a false predecessor. If $z$ is entailed by every $p_k$, let $d_k$ be the least number in $D_k$ from which on $z$ has value one after every single entrance in $D_k$, and let $r$ have value one after those numbered $d_0,d_1,\dots$. It is compatible with $z$, and incompatible with each $p_k$, with which it shares only one entrance. These propositions take only the values zero and one and have the support of $z$, or none. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Finite Inextensibility.

Let $F$ be an inextensible relation at an object $V$ that can be reached, and take $a$, $r$ and $U$ as the condition provides. It is necessary that $F$ is inextensible, so $F$ is inextensible after $a$, and there it has finitely many instances $c_1,\dots,c_m$. Each of these necessarily is $c_1$ or … or $c_m$. Since $F$ is weakly inextensible at $U$, it is necessary at $U$ that whatever has $F$ is $c_1$ or … or $c_m$. So after the return whatever has $F$ is $rc_1$ or … or $rc_m$. But after the return $F$ is the original relation at $V$, which therefore has at most $m$ instances and is [[finite-relations|finite]]. Since $V$ was any object that can be reached, Finite Inextensibility is necessary.

*General argument `arguments/finite-inextensibility-by-a-returned-move-everywhere`. It requires that For every object $V$ that can be reached from the evaluation object and every inextensible relation $F$ at $V$, there are a move $a$ from $V$ to some object $U$ (possibly the identity) and a return $r$ from $U$ to $V$ such that $r$ after $a$ takes $F$ back to $F$, what is necessary at $V$ is true after $a$, what is necessary at $U$ is true after $r$, and at $U$ every inextensible relation has finitely many instances. The moves $a$ and $r$ may depend on $F$. Here: From depth 0 the entrance to depth 1 is undone by the return. At positive depths take the identity: inextensible relations are finite there, by the omission of one tuple at each entrance of the forecast, as in [[forecast-floor-cofinite-full]]. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □.3.

At any object that can be reached: suppose .3 fails for $p$ and $q$: some world seen has $\Box p\land\neg q$ and some world seen has $\Box q\land\neg p$. Then $p$ is necessary at the first and $q$ at the second, but $p$ is false at the second and $q$ at the first, against the condition. So .3 is true at every world, and hence necessary.

*General argument `arguments/nested-futures-necessary-dot-three`. It requires that What nested-futures says of the evaluation object holds at every object that can be reached from it, itself included. Here: At depth $d$ the worlds seen belong to the layers $d,d-1,\dots,1$ and, after $d$ returns, to the floor and what lies beyond it. A proposition necessary at a world in one of these layers has value 1 at almost all worlds in it and in all the later ones, and from anywhere beyond the floor one can return to it. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: Take the proposition whose value is 1 at the stages of even depth and 0 at the others, whatever moves have led there. It has empty support. From every stage a further entrance changes the parity of the depth. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A partition-valued stationary floor, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/stationary-floor-stack.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
