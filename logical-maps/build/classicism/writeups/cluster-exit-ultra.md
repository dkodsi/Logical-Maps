# Arithmetic exits with and without real structures at the source

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **□Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ □Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Atoms are strong atoms (type t).** Every atom is a strong atom.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

The model is evaluated at its *main object*. Some of the arrows from this object to itself, the *moves*, carry a *priority* $i$, taken from an ordered set, and a *column* $n\in\mathbb N$. A composite has the priority and the column of the first of its moves that has least priority. An entity of relational type has a table, which assigns to each arrow from the main object to itself a set of tuples of entities, its extension there; the set at the identity is the actual extension, and above some bound the priority and column make no difference. Two tables count as the same when they agree at the arrows that are not moves and, for each priority separately, in almost all columns, in a sense of "almost all" given below. So a single move acts on tables but not on entities, and this is not literally an [[action-model|action model]].

An *exit* is an arrow from the main object into another model. Where there is one, an entity has beside its table a component there, which the moves do not change.

Let $K$ be a countable one-object model whose arrows form a group. It has one individual and infinitely many propositions, no atoms at any relational type and no real number structure at any type, Relational Choice fails in it for relations between propositions, and it denies an arithmetical statement of consistency that is true of the standard numbers. One new object is added in front of it. A relation there consists of a *priority table* and an arbitrary entity of $K$ of the same type, its coordinate at $K$. A priority table gives an extension to the empty word, its actual extension, and one to each letter $(a,n)$, for $a<\omega_1$ and $n\in\mathbb N$; every set of tuples is allowed as an extension, and from some countable ordinal on all entries equal the actual extension. Moving along $(a,n)$ makes the entry at $(a,n)$ the actual extension and the entry at every priority from $a$ up, and leaves the earlier priorities and the coordinate at $K$ alone. Two tables are identified when they have the same actual extension and at each priority agree at $U$-almost every column $n$, for a fixed free ultrafilter $U$ on $\mathbb N$. So a proposition is necessary when it is true, true at $U$-almost every column of each priority, and its coordinate is necessary at $K$. A single letter does not act on the classes, so this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]. The individuals are the natural numbers, all sent to the individual of $K$. Evaluation point: the new object.

*A member of the group Least priority wins, with exits to other models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Axiom of Infinity (type t), Axiom of Infinity (type e), Finite Weak Inextensibility. Fails Necessity of Arithmetic.

Enumerate the consequences at counting type $t$ of the selected recursive theory. Its standard example certifies consistency, but second incompleteness gives an exit denying that very sentence. The added stages have natural individuals and indicators of the priorities among the propositions. Moving omissions along the columns of a higher priority exclude infinite weakly inextensible extensions at the source.

*Write-up: [return-series-arithmetic](return-series-arithmetic.html). Address: `cluster-exit-ultra#arithmetic`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Holds Necessity of Second-Order Analysis, Well-Ordering, Truths are ND-necessary. Fails □Axiom of Infinity (type e), □Relational Choice.

Full outer extensions give well-orders and full second-order analysis. Projection guards give ND necessity. The group exit has no real structures, only one individual, and no Relational Choice on scalars.

*Write-up: [return-series-arithmetic](return-series-arithmetic.html). Address: `cluster-exit-ultra#group-exit`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Holds □.3, Independence (signature Σ).

A non-top exit coordinate prevents a box on every outer shift. With both coordinates top, compare the first defective priority. Where both are non-top use .3 at the exit. Finite avoidance interprets the signature independently.

*Write-up: [return-series-arithmetic](return-series-arithmetic.html). Address: `cluster-exit-ultra#single-projection`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Fails Atomlessness, Atomicity (type t), Atoms are strong atoms (type t).

Let $p$ be the proposition that is true at every column of one priority $a$, false at all other priorities, false actually, and $\bot$ at $K$. A proposition entailing $p$ is, on the columns of $a$, either true at $U$-almost all or false at $U$-almost all, so is $p$ or $\bot$: $p$ is an atom. After a letter of priority $a$ it is true actually and at every priority from $a$ up. It is then entailed by the proposition true at just one of these priorities, so it is no longer an atom, though it is not $\bot$. And nothing entailing the proposition that is $\top$ at $K$ and false everywhere before is an atom, because $K$ is atomless.

*Address: `cluster-exit-ultra#one-priority`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type e).

Let $v$ and $n$ be as the condition says. By the argument boundedly-many-individuals, with $v$ in place of the evaluation object, Potential Infinity (type $e$) fails at the identity arrow of $v$: the numeral $\operatorname{Suc}^{n+1}_e\mathbf 0_e$ is a finite cardinality there and holds of no property at the identity arrow of any object reachable from $v$. A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target (at the world seen, in a Kripke-style model), so the arrow into $v$ is a world at which Potential Infinity fails, and its necessitation fails at the evaluation point. No choice is used.

*General argument `arguments/boundedly-many-individuals-somewhere`. It requires that There are an object $v$ reachable from the evaluation point and a natural number $n$ such that every object reachable from $v$ has at most $n$ individuals. Here: $K$ has one individual, and nothing leaves it. This is one sentence, so it carries over to the model obtained by compactness. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Finite Weak Inextensibility.

Let $F$ be a relation at the evaluation object $V$ whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves-here`. It requires that At the evaluation object $V$, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority in the priority table of the object where the model is evaluated, with $X$ top in the coordinate at $K$. The table is unrestricted, and from some countable ordinal on repeats the actual extension. In the version with a tower of levels this is the argument at each level, with $X$ top also in the coordinates at the earlier levels. The model itself comes from the levels by compactness, and the principle is true in it because it is a closed formula without constants that is true at every level. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: Take the proposition that is true everywhere before $K$ and has at $K$ a value that is neither $\top$ nor $\bot$. Wherever it is true, one can go on into $K$ to a point where it is false; and as the arrows of $K$ form a group, one can go on from there to a point where it is true. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: Take a proposition whose value at $K$ is neither $\top$ nor $\bot$ there. After every arrow one can go on into $K$, and the arrows of $K$ form a group, so from any of its points there are arrows to points where the proposition is true and to points where it is false. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Irrecoverability.

Let $p$ be true at a world $u$ that can be reached. Among the ranks of $u$ and of the worlds seen from it at which $p$ is true there is a least one, $r$; let $w$ be such a world of rank $r$. Let $q$ be any proposition true at $w$. If from $w$ one sees a world at which $p$ is false, and from there a world $x$ at which $p$ is true, then $x$ has at most the rank of $w$, and at least the rank $r$; so it has the same rank as $w$, and $q$ is possible at $x$. Thus every truth $q$ at $w$ is such that $\Box(\neg p\to\Box(p\to\Diamond q))$. So Irrecoverability holds for $p$ at $u$. As $u$ was arbitrary, it is necessary. In an ultraproduct, each factor satisfies this sentence, and so the ultraproduct does.

*General argument `arguments/well-founded-layers-irrecoverability`. It requires that The evaluation point and the worlds that can be reached from it have ordinals as ranks. A world never sees one of higher rank. And if a world $w$ sees a world $v$ of the same rank, then every proposition true at $w$ is possible at $v$, as it is if the arrow from $w$ to $v$ has a left inverse. The usual case: finitely many objects, or clusters of objects, passed in one order, with invertible loops. (The model need not be an action model. If it is an ultraproduct, this is required of each factor.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: In $K$ every arrow is invertible: give its worlds rank 0. At the new object give a world its least priority so far (or, if none, one more than all priorities), plus 1. A letter of a priority that is not lower changes nothing, and a lower one lowers the rank. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, Arithmetic exits with and without real structures at the source, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/cluster-exit-ultra.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
