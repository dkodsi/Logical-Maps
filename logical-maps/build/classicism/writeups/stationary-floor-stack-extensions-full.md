# A stationary floor under reduced-power layers [full]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the version with values in a Boolean algebra, 25 December 2026.</p>

## Package

- **Weak Rigid Comprehension.** Every relation, including a proposition, is coextensive with a weakly rigid one, that is, with one that is weakly persistent and weakly inextensible.
- **Atomicity.** Every non-bottom entity of each relational type has an atom below it.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **5.** Every possible proposition is necessarily possible.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ □Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

There is a [[core-and-stages|stage]] for each depth 0, 1, 2, …, and one uncountable set of individuals, the same at every stage and unaffected by all moves. A relational entity at depth 0 is a sequence $(E_0,E_1,\dots)$ in which $E_i$ is a set of tuples of entities of depth $i$; its actual extension is $E_0$. A relational entity at depth $d>0$ has three parts: an actual extension; a *forecast*, which assigns to each nonempty finite sequence $s$ of natural numbers a set of tuples of entities of depth $d+|s|$; and a predecessor, an entity of depth $d-1$. Forecasts are identified when they agree at every nonempty member of some tree of sequences in which each member has all but finitely many of its one-step continuations.

The [[loops-and-returns|return]] from depth $d>0$ takes an entity to its predecessor. The [[roots-and-entrances|entrance]] at a number $n$ leads from depth $d$ to depth $d+1$ and makes the old entity the predecessor of the new one. For $d>0$ the new extension is the forecast at $n$, and the new forecast is the part of the old one beyond $n$. For $d=0$ the new extension is $E_1$ and the new forecast assigns $E_{1+|s|}$ to $s$, whatever $n$ is. A proposition is necessary when it is true now and after any number of returns followed by almost any sequence of entrances, "almost any" being understood as for forecasts. The model is evaluated at depth 0. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]]. All such entities are admitted. Individual constants denote one fixed individual and relational constants denote top.

*A member of the group Reduced-power stacks, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails □Atomicity (type t).

At depth 1 take the proposition that is false now, has a false predecessor, and has a forecast true everywhere. Let $q$ be any possible proposition that entails it. Call a sequence of entrances empty for $q$ when $q$ is false at almost all sequences beyond it, in the sense of the trees by which forecasts are compared. If only finitely many first entrances were such that $q$ is true at them or they are not empty for $q$, the forecast of $q$ would be identified with the empty one. So there are infinitely many. Divide them into two infinite sets and restrict $q$ to the sequences beginning in each. This gives two possible propositions that exclude each other. So no atom entails the proposition chosen.

*Address: `stationary-floor-stack-extensions-full#cofinite-forecasts-can-be-divided`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Weak Rigid Comprehension, Atomicity, Necessity of Arithmetic. Fails □Countable Boolean Completeness (type t), Finite Weak Rigidity.

*Weak Rigid Comprehension*: given a set $S$ of tuples at the floor, let a relation have as its extension at each depth the images there of the members of $S$. Every entrance from the floor treats an entity in the same way, so a property that necessarily holds of each member of $S$ holds of all these images; so the relation is weakly rigid. With $S$ infinite this refutes *Finite Weak Rigidity*. *Atomicity*: at the floor entailment is inclusion at every depth, so an entity with one tuple at one depth is an atom. *Countable Boolean Completeness* fails at depth 1: divide the entrances into infinitely many infinite sets, and take for each the proposition true after just the single entrances in it. From any upper bound one can remove one entrance of each set.

*Write-up: [stationary-floor-stack](stationary-floor-stack.html). Address: `stationary-floor-stack-extensions-full#stationary-floor`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Modal Well-Ordering.

Choose at each depth a well-ordering of the entities of the type in question at that depth. Since all entities of the kind described are admitted, there is a relation at the floor whose extension after any moves is the ordering chosen for the depth reached. It is therefore a well-ordering necessarily.

*Write-up: [stationary-floor-stack](stationary-floor-stack.html). Address: `stationary-floor-stack-extensions-full#case-full`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □Finite Inextensibility.

Let $F$ be inextensible at some positive depth, and let $E$ be its extension there. After almost every entrance, every member of $E$ is what some instance of $F$ there returns to; otherwise a relation that omits one such member after the return, and holds of everything elsewhere, would necessarily hold of every instance of $F$ without being entailed by it. If $E$ were infinite, choose for the entrances $n$ instances $b_n$ that return to different members of $E$, and let a relation omit just $b_n$ after the entrance $n$. Any given tuple is omitted after at most one entrance, but $F$ does not entail the relation. So $E$ is finite. At depth 0, where the entrances may all look the same, the first step shows that every instance of an inextensible relation is what one of its finitely many instances at depth 1 returns to.

*Write-up: [stationary-floor-stack](stationary-floor-stack.html). From the group *Reduced-power stacks*, shared argument `reduced-power-stacks#omission-on-return`. It requires that The stages are numbered by depth. An entrance leads from each depth to the next, and a return from each positive depth undoes it. At every positive depth an entity has an independent extension at each entrance, up to a negligible set of entrances. A relation may omit any one tuple from any one of its extensions, and countably many omissions may be combined. Here: From depth $d+1$ the return leads to depth $d$ and undoes the entrance. At positive depths the forecast has an independent value at each entrance. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds 5, □Axiom of Infinity (type e), □Axiom of Infinity (type t), □Intensional Choice, □.3, □Strong Actuality, □Truths are two-hat necessary, Necessity of Second-Order Analysis. Fails Analytic Necessitism, McKinsey, □Irrecoverability, Two-hat necessities are ND-necessary.

*5*: from any stage reached from depth 0 one can return to it, and find every entity as it was. *.3*: of two worlds, take the one reached after fewer returns; what is necessary there is still so after its entrances are undone, and hence at the other. *Strong Actuality*: let $a$ be true at the present stage alone. After any move it is $\bot$, or true at just one later world, reached by returns, so no proposition divides it. It also witnesses that any truth is two-hat necessary; and at depth 0 it is always possible and never necessary, which refutes *McKinsey*, and it is not ND-necessary. *Irrecoverability* fails at depth 1 for the proposition true at depth 1 alone: it can be lost and regained by returning and entering again, while whatever was true of the present stage alone is lost for good. *Intensional Choice*: choose one instance at each of the countably many worlds; the supports of these have a countable union. *Infinity*: there are infinitely many individuals, and infinitely many propositions, depending on the depths at which they are true. *Second-order analysis*: a real number structure has a countable support, which fixes its numbers, and so its reals, and all relations between them; so it is a standard one. Since inextensible relations are finite, no such structure is rigid, which refutes *Analytic Necessitism*.

*Write-up: [stationary-floor-stack](stationary-floor-stack.html). From the group *Reduced-power stacks*, shared argument `reduced-power-stacks#ordinary-layers`. It requires that The stages are numbered by depth. An entrance leads from each depth to the next, and a return from each positive depth undoes it. At every positive depth an entity has an independent extension at each entrance, up to a negligible set of entrances. A relation may omit any one tuple from any one of its extensions, and countably many omissions may be combined. Here: From depth $d+1$ the return leads to depth $d$ and undoes the entrance. At positive depths the forecast has an independent value at each entrance. It requires that Extensions are sets of tuples, and truth is two-valued. Every such entity is admitted, or every one with a countable support under the permutations of the individuals. Here: By definition. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Finite Inextensibility.

Let $F$ be an inextensible relation at an object $V$ that can be reached, and take $a$, $r$ and $U$ as the condition provides. It is necessary that $F$ is inextensible, so $F$ is inextensible after $a$, and there it has finitely many instances $c_1,\dots,c_m$. Each of these necessarily is $c_1$ or … or $c_m$. Since $F$ is weakly inextensible at $U$, it is necessary at $U$ that whatever has $F$ is $c_1$ or … or $c_m$. So after the return whatever has $F$ is $rc_1$ or … or $rc_m$. But after the return $F$ is the original relation at $V$, which therefore has at most $m$ instances and is [[finite-relations|finite]]. Since $V$ was any object that can be reached, Finite Inextensibility is necessary.

*General argument `arguments/finite-inextensibility-by-a-returned-move-everywhere`. It requires that For every object $V$ that can be reached from the evaluation object and every inextensible relation $F$ at $V$, there are a move $a$ from $V$ to some object $U$ (possibly the identity) and a return $r$ from $U$ to $V$ such that $r$ after $a$ takes $F$ back to $F$, what is necessary at $V$ is true after $a$, what is necessary at $U$ is true after $r$, and at $U$ every inextensible relation has finitely many instances. The moves $a$ and $r$ may depend on $F$. Here: From depth 0 the entrance to depth 1 is undone by the return. At positive depths take the identity: inextensible relations are finite there, by the omission of one tuple at each entrance of the forecast, as in [[forecast-floor-cofinite-full]]. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, A partition-valued stationary floor, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/stationary-floor-stack.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
