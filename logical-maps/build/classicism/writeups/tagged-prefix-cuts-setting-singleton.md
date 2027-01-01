# Filtered copies of paired prefix cuts [evaluated at V]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Transversal.** Necessarily, there is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **□Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ □5-necessities are two-hat necessary.** Necessarily, whatever is 5-necessary is two-hat necessary. In C this is the identity $\Box_5=\hat{\hat\Box}$.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

There are two main objects, $W$ and $V$. Each has a set of [[words-and-coefficients|index points]], which are not individuals. At $W$ they come in pairs $\{b_i,b'_i\}$, for $i$ in a linearly ordered set. $V$ has the same pairs and one or more extra unpaired points. An arrow between these objects acts on the index points as a function, and a composite arrow as the composite function; unless the text below mentions copies of an arrow, this function determines it. A *cut* keeps the pairs in some initial segment of the order distinct and collapses each of the others. There are cuts from either object to either, and an inclusion $W\to V$.

The pairs are indexed by the countable ordinals, and $V$ has one extra point $*$. The arrows between $W$ and $V$ are the identities, the inclusion $W\to V$, and cuts. A *cut at $i$* fixes the pairs below $i$ and sends every other point to a single point at or above $i$, or to $*$. Each cut occurs in a plain copy and in copies tagged by the natural numbers. A composite has the lesser index, plain counting as less than tagged at the same index, and the first tag met at that index.

The individuals are an uncountable set, the same at each object and fixed by all arrows. A table assigns an extension to each outgoing arrow. At arrows into $W$ and $V$ it must have a finite [[pinning|pin]] of index points and ignore the index and tag of cuts beyond some countable bound. This is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]: an entity of relational type is a class of tables that agree at every plain arrow and, at each index, at almost all tags, in the sense of a fixed free ultrafilter. Relational constants denote top, and individual constants a fixed individual.

Require countable supports, include the one-way exit, and evaluate at $V$, the object with the extra point $*$.

Here *countable supports* means that a table must be unchanged by all permutations of the individuals fixing some countable set of them. The *one-way exit* is an object $T$, entered by one arrow from $W$ and one from $V$ and with no arrow back, whose loops are plain and tagged cuts without index points and whose entities are those of [[ordinal-priority-cofinite-full|well-ordered priorities]] with the ultrafilter.

*A member of the group Cuts with a fresh point, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Weak Inextensibility, □Axiom of Infinity (type e), □Axiom of Infinity (type t), Necessity of Second-Order Analysis, Necessity of Arithmetic, □.3, □Atomicity, □Intensional Choice, □Transversal, □Truths are 5-necessary. Fails Analytic Necessitism, Countable Boolean Completeness (type t), Self-Atomicity (type t), Irrecoverability.

The tagged copies allow a different omission at each tag of a high cut, and a plain cut slightly lower forgets the tag; so Finite Weak Inextensibility holds. For □.3 compare the plain and the tagged cuts by index.

*Write-up: [tagged-prefix-cuts](tagged-prefix-cuts.html). Address: `tagged-prefix-cuts-setting-singleton#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □McKinsey. Fails B for pure sentences.

*□McKinsey.* An entity that comes from $W$ or $V$ has the same extension at every arrow out of $T$. So after any arrow the exit to $T$ settles each proposition for good: either $\Box p$ or $\Box\neg p$ is possible. At $T$ the propositions are those of the well-ordered priority model, where McKinsey holds necessarily. *Pure B.* At $W$ and $V$ some instance of [[countable-boolean-completeness-t]] fails, so its negation is a true closed pure sentence. At $T$ every such instance holds, and only $T$ can be reached from $T$, so after the exit the sentence is impossible.

*Write-up: [tagged-prefix-cuts](tagged-prefix-cuts.html). Address: `tagged-prefix-cuts-setting-singleton#case-paired-full-singleton`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Truths are two-hat necessary. Fails □5-necessities are two-hat necessary, Two-hat necessities are ND-necessary.

*Every truth at $V$ is two-hat necessary.* Let $p$ be true at the identity of $V$, let $N$ consist of $*$ and finitely many pairs that include its pin and a pair at or above its bound, and let $q$ say that the arrow goes to $V$ and fixes $N$. Suppose $q$ is ND-possible after an arrow $a$: for every proposition $r$ true there, some later arrow makes $q$ true and leaves $r$ possible. Then $a$ goes to $W$ or $V$ and keeps the pairs in $N$ distinct, so it fixes them, and the index of $a$, if it is a cut, is above them all. If $a$ sent $*$ to a member of a pair, let $r$ say that this pair is fixed by an arrow back to the same object; a later arrow that brings $*$ back to $*$ collapses the pair, and leaves $r$ impossible. So $a$ fixes $N$ and goes to $V$, and $p$ is true at $a$. *Some two-hat necessary proposition is not ND-necessary.* Let $p$ be the true proposition that the arrow goes to $V$, and let $q$ be any true proposition. A plain cut to $W$ at an index $i$ above the pin and bound of $q$, with output $b_i$, makes $p$ false; following it by the plain cut at $i$ to $V$ with output $*$ gives an arrow that agrees with the identity on the pin, so $q$ is still possible after the first cut. So $q$ does not witness that $p$ is ND-necessary. *Later failure.* Every arrow out of $V$ can be followed by a plain cut to $W$, where by the argument for the settings evaluated at $W$ some 5-necessary proposition is not two-hat necessary.

*Write-up: [tagged-prefix-cuts](tagged-prefix-cuts.html). Address: `tagged-prefix-cuts-setting-singleton#case-singleton`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Fails Relational Choice.

Countable supports are required. Consider the relation that each property having exactly two instances, both of them individuals, bears to each of its instances. It is admitted, with empty support, and is serial once other properties are related to everything. A functional subrelation with the same domain would be unchanged by all permutations of the individuals that fix some countable set $C$. Take two individuals outside $C$ and the property that they alone have at every arrow. Exchanging them fixes the property, so the subrelation would relate it to both or to neither.

*Write-up: [tagged-prefix-cuts](tagged-prefix-cuts.html). Address: `tagged-prefix-cuts-setting-singleton#case-paired-no-exit-singleton`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □.3.

Suppose that after one arrow $p$ is necessary and $q$ false, and that after another $q$ is necessary and $p$ false. Take the one that preserves fewer pairs, and reproduce it after the other, on the pin of the proposition that is false there. That proposition is then both true and false. The arrows to other objects can be reproduced after any arrow between $W$ and $V$, and are comparable among themselves.

*Write-up: [paired-prefix-cuts](paired-prefix-cuts.html). From the group *Cuts with a fresh point*, shared argument `cuts-with-a-fresh-point#comparable-prefixes`. It requires that Of two cuts from one object, the one that preserves fewer pairs can be reproduced after the other, exactly or on any set of index points allowed as a pin. If cuts have tags, it can be reproduced after almost every tagged copy of the other; and of two cuts at one place with the same tag, either can be reproduced after the other. The arrows to other objects, if any, can be reproduced after any arrow between $W$ and $V$, and are comparable among themselves. Here: Of two cuts the one of lesser index, or the plain one if the indices are the same, is the other followed by a copy of itself. When both are tagged and have the same index, almost all tags are common to the two sets concerned; at such a tag either cut is the other followed by one with the output and target required. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Finite Weak Inextensibility.

Let $F$ be a relation at an object $V$ that can be reached whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables. Since $V$ was any object that can be reached, Finite Weak Inextensibility is necessary.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves`. It requires that At every object $V$ that can be reached from the evaluation object, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority, a cut at $i$ having priority $i$ and its tag as its column. Countably many finitely pinned entities are unaffected by cuts above some countable $k$, provided that at $V$ the cut sends $*$, with all the other points it moves, to $*$. The moves are the tagged cuts of this kind at some $j>k$, and $X$ omits $b_n$ after the one tagged $n$; a plain cut of this kind between $k$ and $j$ forgets the tag and leaves $b_n$ as it is. $X$ is top at the exit, and there the argument is that of [[ordinal-priority-cofinite-full]]. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/tagged-prefix-cuts.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
