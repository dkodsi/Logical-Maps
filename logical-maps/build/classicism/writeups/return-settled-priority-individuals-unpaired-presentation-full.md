# Settlement by returns [paired and unpaired; full]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **□Finite Weak Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is finite.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.

## Definition

There is one object. The moves are finite sequences of letters: $H_{i,n}$ and $R_i$ for natural numbers $i$ and $n$, where $H_{i,n}$ followed by $R_i$ undoes itself; a cut $S_L$ for each finite set $L$ of markers, and for the set of all markers, which deletes the markers outside $L$; and a reset for each closed sentence of the signature. Each entity is given by a table assigning an extension to every sequence of moves. The table must depend, after any sequence, on finitely many markers and on the letters whose index $i$ is below some bound; it must respect the permutations in a group acting on the markers; and after some number of letters $R_0$ and the cut $S_\varnothing$ it must have become constant. Two tables give the same entity, and a proposition is necessary, if they agree, or it is true, throughout a tree of sequences in which each member can be continued by every letter, except finitely many of the $H_{i,n}$ for each $i$. So this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]. Evaluate at the empty sequence. The individuals are infinitely many disjoint pairs and infinitely many unpaired individuals, one of them called $s$. There are further moves: every function on the individuals that fixes $s$ and takes two individuals to the members of a pair only if they form a pair. An entity must also be [[pinning|finitely pinned]] with respect to these, and becomes constant after the move that takes every individual to $s$. A reset may in addition apply any function that fixes $s$. The group is trivial, so every set of tuples is an actual extension. After the first reset, for a sentence $B$, the constants take values that make $B$ true, if any do (see [[sigma-interpretations]]).

*A member of the group Moves that a matching return undoes, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Modal Well-Ordering.

The group is trivial, so any set of tuples whatever is unchanged by it, and the table that has the same set as its extension after every sequence of moves is admitted. Choose in the metatheory a well-ordering of the entities of the type in question. The relation that has it as its extension after every sequence of moves necessarily well-orders them, there being one object with the same entities after every move. So Modal Well-Ordering holds.

*Write-up: [return-settled-priority](return-settled-priority.html). Address: `return-settled-priority-individuals-unpaired-presentation-full#case-full`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □Atomlessness, □Axiom of Infinity (type t), □Axiom of Infinity (type e), □Atoms are strong atoms, □Self-atoms are strong atoms, Necessity of Arithmetic, Necessity of Second-Order Analysis, □McKinsey, □Finite Weak Rigidity. Fails Countable Boolean Completeness (type t), Analytic Necessitism, Two-hat necessities are ND-necessary, .2, Vicinity, Irrecoverability, Finite Inextensibility.

*Finite Inextensibility fails.* Let $P$ hold of the unpaired individuals until there is a reset, or a letter $R_0$ that does not undo an earlier $H_{0,n}$, and of nothing after that. Let $X$ necessarily hold of every instance of $P$, and take an unpaired individual $x\ne s$ outside a finite pin of $X$. In a tree that shows that $X$ necessarily holds of $x$, consider a sequence of moves after which $P$ still has instances. It contains no reset, and its maps of individuals can be composed into one map $g$. For any unpaired $y$ the map that differs from $g$ only in sending $x$ to $y$ is again allowed, because $y$ is unpaired. $X$ has the same extension after either, so it holds of $y$. So $P$ entails $X$. The same holds after any moves, so $P$ is inextensible, and it is infinite. *Finite Weak Rigidity* is necessary, for this reason. No map in $M$ can make a pair out of individuals that were not paired. So if an instance $y$ of a weakly rigid relation $F$ depended on a paired individual $b$ outside a finite pin of $F$, closed under pairing, there would be a relation that fails of $y$ just where an unpaired individual has been sent to the partner of $b$; it would necessarily hold of every instance of $F$ without being entailed by $F$. It follows that the instances of $F$ depend only on individuals in such a pin. If there were infinitely many, the letters $H_{j,n}$, for one sufficiently large $j$, would give a relation that fails after $H_{j,n}$ of an instance $b_n$ of $F$, for different $b_n$, and yet necessarily holds of each instance, as in the other versions. The write-up gives the details. *The other verdicts* are proved as in the other versions, by relations and propositions on which the maps of individuals have no effect. Analytic Necessitism fails because there is a real number structure among the relations, while by Finite Weak Rigidity its universe, being infinite, is not rigid.

*Write-up: [return-settled-unpaired](return-settled-unpaired.html). Address: `return-settled-priority-individuals-unpaired-presentation-full#paired-and-unpaired-individuals`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Logical Necessity.

As in the versions where individuals are given by digits, each pattern that can be satisfied is satisfied after a first reset for each sentence $B$ of that pattern, by the values chosen for the relational constants. The individual constants denote distinct individuals other than $s$, and the reset may in addition apply any function that fixes $s$; so there is a first move that takes them to the individuals of the chosen assignment. As there is only one object, a sentence of Σ is possible just in case its pattern is satisfiable, which is Logical Necessity.

*Write-up: [return-settled-unpaired](return-settled-unpaired.html). Address: `return-settled-priority-individuals-unpaired-presentation-full#glued-individual-constants`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/return-settled-priority.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
