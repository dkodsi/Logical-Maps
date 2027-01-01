# Settlement by returns [full]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.

## Definition

There is one object. The moves are finite sequences of letters: $H_{i,n}$ and $R_i$ for natural numbers $i$ and $n$, where $H_{i,n}$ followed by $R_i$ undoes itself; a cut $S_L$ for each finite set $L$ of markers, and for the set of all markers, which deletes the markers outside $L$; and a reset for each closed sentence of the signature. Each entity is given by a table assigning an extension to every sequence of moves. The table must depend, after any sequence, on finitely many markers and on the letters whose index $i$ is below some bound; it must respect the permutations in a group acting on the markers; and after some number of letters $R_0$ and the cut $S_\varnothing$ it must have become constant. Two tables give the same entity, and a proposition is necessary, if they agree, or it is true, throughout a tree of sequences in which each member can be continued by every letter, except finitely many of the $H_{i,n}$ for each $i$. So this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]. Evaluate at the empty sequence. An individual is given by a table of the same kind that assigns a binary digit, in place of an extension, to each sequence of moves. The group is trivial, so every set of tuples is an actual extension. After the first reset, for a sentence $B$, the constants take values that make $B$ true, if any do (see [[sigma-interpretations]]).

*A member of the group Moves that a matching return undoes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Weak Inextensibility, □Atomlessness, □Axiom of Infinity (type e), □McKinsey, Truths are two-hat necessary. Fails Countable Boolean Completeness (type t), Two-hat necessities are ND-necessary.

A product of finitely many systems uses the largest of their return bounds, so the restriction survives term formation. A sufficiently long run of returns followed by the empty cut settles any proposition. The omission stacks and the test for loss followed by recovery still operate before settlement.

*Write-up: [return-settled-priority](return-settled-priority.html). Address: `return-settled-priority-presentation-full#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Logical Necessity.

Closed sentences have countably many patterns, since a sentence remains the same in form when its constants are replaced by variables. For each pattern that some assignment of entities satisfies choose one such assignment. Until the first reset each constant has an unimportant value; after a first reset for a sentence $B$ the constants in $B$ take the values chosen for its pattern, provided that a marker listing the pairs on which all the chosen entities depend has not been deleted and that the number of letters $R_0$ so far has at no point exceeded that of the letters $H_{0,n}$ before them. Every tree that defines necessity contains the reset for $B$ as its first move, so $B$ is possible if its pattern can be satisfied at all. If on the other hand $B$ is true after some sequence of moves, the values of the constants there satisfy its pattern, as there is only one object. So a sentence of Σ is possible just in case its pattern is satisfiable, which is Logical Necessity.

*Write-up: [return-settled-priority](return-settled-priority.html). Address: `return-settled-priority-presentation-full#case-glued-full`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Modal Well-Ordering.

The group is trivial, so any set of tuples whatever is unchanged by it, and the table that has the same set as its extension after every sequence of moves is admitted. Choose in the metatheory a well-ordering of the entities of the type in question. The relation that has it as its extension after every sequence of moves necessarily well-orders them, there being one object with the same entities after every move. So Modal Well-Ordering holds.

*Write-up: [return-settled-priority](return-settled-priority.html). Address: `return-settled-priority-presentation-full#case-full`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □Finite Weak Inextensibility.

Let $F$ be a relation at an object $V$ that can be reached whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables. Since $V$ was any object that can be reached, Finite Weak Inextensibility is necessary.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves`. It requires that At every object $V$ that can be reached from the evaluation object, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: By the return $R_j$, with $j$ above the bounds involved and greater than 0. One marker lists the supports of all the $b_n$, and $X$ is full once that marker is erased; a given tuple has only finitely many images under cuts, so it still becomes some $b_n$ for only finitely many $n$. $X$ is also full after a reset and after a return that is not matched, so it settles as required. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/return-settled-priority.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
