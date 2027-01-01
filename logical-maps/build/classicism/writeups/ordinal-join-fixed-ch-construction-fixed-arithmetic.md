# Ultrafilter priorities with a second mathematical universe [fixed arithmetic]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.

## Definition

The model is evaluated at its *main object*. Some of the arrows from this object to itself, the *moves*, carry a *priority* $i$, taken from an ordered set, and a *column* $n\in\mathbb N$. A composite has the priority and the column of the first of its moves that has least priority. An entity of relational type has a table, which assigns to each arrow from the main object to itself a set of tuples of entities, its extension there; the set at the identity is the actual extension, and above some bound the priority and column make no difference. Two tables count as the same when they agree at the arrows that are not moves and, for each priority separately, in almost all columns, in a sense of "almost all" given below. So a single move acts on tables but not on entities, and this is not literally an [[action-model|action model]].

An *exit* is an arrow from the main object into another model. Where there is one, an entity has beside its table a component there, which the moves do not change.

The main object is that of the ultrafilter version of [[ordinal-priority-cofinite-full]], with the natural numbers as individuals. The priorities are the countable ordinals, and a word of moves reduces to its first move of least priority. Any set of tuples may occur in a table, and "almost all" columns is understood in the sense of a free ultrafilter. There is one exit, to the same construction carried out inside a model $M$ of set theory, with $M$'s natural numbers, ordinals and ultrafilter. An entity may have any entity there as its component. The exit sends every individual to $0$. $0$ and top interpret the constants, except that a compactness argument replaces them by independent ones for the claim about Independence. Evaluation is at the identity of the main object.

Here the real universe is Gödel's $L$, and $M$ is a countable model with the same true arithmetical sentences, in which the continuum hypothesis fails and some real is not constructible.

*A member of the group Least priority wins, with exits to other models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Weak Inextensibility, □Grz, □Axiom of Infinity (type e), Independence (signature Σ), Modal Well-Ordering, □.3, □Atomicity.

The ultrafilter reduces each scalar row to one bit. The first occupied row gives the Grz test and individual rows support atoms. Initial segments give .3. An omission above all the chosen cutoffs proves the finite bound. Full current graphs inside each universe supply the well-orders. Finite avoidance interprets the signature.

*Write-up: [return-series-priorities](return-series-priorities.html). Address: `ordinal-join-fixed-ch-construction-fixed-arithmetic#common`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Holds Necessity of Arithmetic. Fails Necessity of Analysis, Non-contingency of the Continuum Hypothesis.

A Cohen extension witnesses consistency of the inner theory. Full current structures give agreement in arithmetic and disagreement in analysis and CH. Row order, singleton selections, omission and finite assignment give the modal, finite and signature conclusions.

*Write-up: [return-series-priorities](return-series-priorities.html). Address: `ordinal-join-fixed-ch-construction-fixed-arithmetic#fixed-arithmetic`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Fails Countable Boolean Completeness (type t).

Here the model $M$ of set theory is countable. In the model at the exit, for each successor ordinal $i$ among $M$'s priorities, let $a_i$ be the proposition true at the priority $i$ and nowhere else. An upper bound of these, in the model at the exit, is true at every successor priority and is constant from some priority on, and so true from some priority on. Making it false at one large limit priority gives a strictly smaller upper bound. So the $a_i$ have no least upper bound there.

Now consider at the source the propositions that are false at the identity and at every move and have one of the $a_i$ as value at the exit. They are countably many, $M$ being countable, and every set of tuples of entities at the source is the actual extension of a relation; so the property of being one of them exists and is countable. The upper bounds of this property are the propositions whose value at the exit is an upper bound of the $a_i$, and one proposition entails another only if its value at the exit does so. So a least upper bound would have as its value at the exit a least upper bound of the $a_i$. This verdict is pure, so it is not affected by the reinterpretation of Σ used for Independence.

*Address: `ordinal-join-fixed-ch-construction-fixed-arithmetic#countable-inner-model`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Finite Weak Inextensibility.

Let $F$ be a relation at an object $V$ that can be reached whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables. Since $V$ was any object that can be reached, Finite Weak Inextensibility is necessary.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves`. It requires that At every object $V$ that can be reached from the evaluation object, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority, with $X$ omitting $b_n$ after the $n$th move of a single priority above all the bounds involved; $X$ is top at the exit. The exit is the same construction inside a model $M$ of set theory, and the argument is repeated in $M$. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, Ordinal priorities with a second mathematical universe, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/ordinal-join-fixed-ch.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
