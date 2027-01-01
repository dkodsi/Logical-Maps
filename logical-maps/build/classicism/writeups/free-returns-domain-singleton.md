# Freely branching returns [singleton]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **□Finite Weak Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is finite.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ .2.** The Geach axiom, or .2: whatever is possibly necessary is necessarily possible.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Self-atoms are strong atoms (type t).** Every self-atom is a strong atom.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

There is one [[core-and-stages|stage]]. Let $L$ be a set of at least two letters, one for each way of substituting distinct constants of Σ for the variables of a formula without constants. A relational entity assigns to each finite word $w$ of letters an extension, a set of tuples of entities, and a *forecast*. A forecast assigns extensions to nonempty finite sequences of natural numbers; two are identified when they agree at every nonempty member of some tree of sequences in which the one-step continuations of each member form a set in a fixed free ultrafilter. The actual extension is the one at the empty word.

For each letter $l$ there is a [[loops-and-returns|return]], which gives the part of the table from $l$ on. The [[roots-and-entrances|entrance]] at a number $n$ takes $x$ to an entity which every return takes back to $x$; its extension is the forecast of $x$ at $n$ and the empty word, and its forecast is the part of that forecast beyond $n$. A proposition is necessary when it is true after any number of returns followed by almost any sequence of entrances. The constants are glued: for each formula that is true of some entities, the constants substituted in it have, from the corresponding letter on, the tables of such entities. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]]. There is one individual, and all such relational entities are admitted.

*A member of the group Reduced-power stacks, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails Strong Actuality.

Let $w$ be any true proposition. After an entrance every return gives $w$ back as it was, so $w$ is true after every single letter. The proposition that is true after one letter and false after another is therefore one that $w$ does not entail after the entrance, nor does it entail its negation. So no true proposition is a strong atom.

*Address: `free-returns-domain-singleton#truths-restored-by-every-return`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Logical Necessity, □Finite Inextensibility, □Finite Weak Rigidity, □Axiom of Infinity (type t), Necessity of Second-Order Analysis, □Actuality, □Truths are two-hat necessary, □Intensional Choice, □Atomicity. Fails Analytic Necessitism, Countable Boolean Completeness (type t), McKinsey, .2, Irrecoverability, Two-hat necessities are ND-necessary, Self-atoms are strong atoms (type t), Self-atoms are atoms (type t), Functional Choice, Atoms are self-atoms (type t).

Returns from a new generic history agree, although arbitrary initial parameters can distinguish their returns. Gluing therefore realizes the signature tests. The common return from a generic history also allows a tester to omit varying instances of any infinite extension.

*Write-up: [free-returns](free-returns.html). Address: `free-returns-domain-singleton#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Mathematical Possibilism, Modal Well-Ordering. Fails Possible Infinity (type e).

There is one individual and all entities of the kind described are admitted. So for each type there is a relation whose extension at every word, and at every place of every forecast, is one fixed well-ordering of the domain, which gives Modal Well-Ordering. For Mathematical Possibilism, only finite algebras are small in the sense required, since rigid properties are finite, and any infinite domain includes a countably infinite set larger than the benchmark and closed under the powers of its smaller, that is finite, subsets. A finite algebra with $n$ atoms is isomorphic to the algebra of propositions entailing the union of $n$ different atoms, and every set of pairs is an actual extension, so some relation gives the isomorphism. There cannot be infinitely many individuals, since at every stage there is one.

*Write-up: [free-returns](free-returns.html). Address: `free-returns-domain-singleton#case-singleton`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds □Finite Inextensibility, □Finite Weak Rigidity.

Let $F$ be a relation at an object $V$ that can be reached that is weakly rigid or inextensible, and suppose it has distinct instances $x_0,x_1,\dots$.

First, for each $m$, for almost all $i$ something that has $F$ after $h_i$ returns to $x_m$. If $F$ is weakly rigid it is persistent ([[weakly-rigid-persistent]]), so for almost all $i$ it holds of the image of $x_m$, which returns to $x_m$. If $F$ is inextensible, then for almost all $i$ it is weakly inextensible after $h_i$. Suppose nothing that has it there returns to $x_m$. By (3) some $T$ necessarily holds of everything that has $F$ there, so there $F\le T$; hence whatever has $F$ after the return has $T$. But after the return $F$ holds of $x_m$ again, and $T$ does not.

Let $B_m$ be a set in the filter, included in $D_m$, for whose members $i$ this is so for all of $x_0,\dots,x_m$; we may take $B_0\supseteq B_1\supseteq\cdots$. For $i\in B_0$ let $k(i)$ be the greatest $m$ with $i\in B_m$, which exists since the $D_m$ have empty intersection, and let $b_i$ have $F$ after $h_i$ and return to $x_{k(i)}$. Each $x_m$ is returned to only at indices outside $B_{m+1}$, which are negligible, and nothing else is returned to. So (2) gives an $X$ that necessarily holds of every tuple of $V$, and so of every present instance of $F$, while for every $i\in B_0$ the tuple $b_i$ has $F$ and lacks $X$ after $h_i$. By (1) it is not necessary that whatever has $F$ has $X$. So $F$ is not weakly inextensible, although weakly rigid relations and inextensible relations are. So $F$ has only finitely many instances, and is [[finite-relations|finite]]. Since $V$ was any object that can be reached, Finite Inextensibility and Finite Weak Rigidity are necessary.

*General argument `arguments/finite-extensions-by-omission-with-returns`. It requires that At every object $V$ that can be reached from the evaluation object, either every weakly inextensible relation has finitely many instances, or there are entrances $h_i$ from $V$, compared modulo a proper filter on the indices $i$ that contains sets $D_0\supseteq D_1\supseteq\cdots$ with empty intersection (for instance the filter of cofinite sets of natural numbers, or any larger one), such that: (1) what is necessary at $V$ is true after $h_i$ for almost all $i$; and after $h_i$ there is a return such that for each entity $x$ of $V$, for almost all $i$, the return takes the image of $x$ after $h_i$ back to $x$, and what is necessary after $h_i$ is true after the return; (2) if $A$ is in the filter, and $b_i$ is a tuple available after $h_i$ for each $i\in A$, and each tuple of $V$ is what $b_i$ returns to for only negligibly many $i$, then some $X$ at $V$ necessarily holds of every tuple of $V$ but for no $i\in A$ holds of $b_i$ after $h_i$ (one takes $X$ to fail, after $h_i$, only of tuples that return to the same thing as $b_i$); (3) for each tuple $x$ of $V$ and almost all $i$, some entity $T$ available after $h_i$ necessarily holds of every tuple there that does not return to $x$, but after the return does not hold of $x$. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: The entrances are those of the forecast. After an entrance any letter may be used as the return, since all letters then lead back to the same entity. $X$ omits $b_n$ in the forecast at the one-term sequence $n$, and $T$ omits $x$ after the return. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: In this version there is one individual, and only one stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: In this version there is one individual, and only one stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □Atomicity.

Let a table $T$ give an entity other than bottom. Call a sequence *forced* if it belongs to the least class that contains each sequence at which $T$ is nonempty, and contains a sequence whenever it contains one of its continuations by an individually tested move or $U$-almost all of its continuations by entrances. The empty sequence is forced: otherwise the sequences that are not forced include a tree of the kind described on which $T$ is empty, since $U$ is an ultrafilter. So there is a well-founded tree $D$ of sequences, starting from the empty one, whose leaves are sequences at which $T$ is nonempty and in which every other member has as its continuations either exactly one, by an individually tested move, or $U$-almost all entrances.

Choose one tuple from $T$ at each leaf of $D$, and let $A$ have that tuple alone there and be empty everywhere else. If tables must be fixed by the members of a group that fix a countable set of points, $A$ is still admitted: $D$ has countably many leaves, and each chosen tuple has a countable support. $A$ is below $T$. It is not bottom, since every tree of the kind described contains a leaf of $D$, by induction on $D$.

$A$ is an atom. Let $B$ be a table everywhere included in $A$. By induction on $D$, starting from its leaves, at each member $s$ of $D$ either $B$ agrees with $A$ on a tree of continuations of $s$ or $B$ is empty on such a tree. At a leaf this holds because $B$ has the chosen tuple there or not, and $A$ is empty beyond it. At a member with one continuation in $D$ it is inherited from that continuation, $A$ being empty along all the others. At a member whose continuations in $D$ are by entrances, one of the two cases obtains for $U$-almost all of them, $U$ being an ultrafilter. So at the empty sequence $B$ is $A$ or bottom.

An entity of a product of two such orders is above an atom of one of them; and by Łoś's theorem an ultrapower of an atomic Boolean algebra is atomic. So Atomicity holds at every object that can be reached. Choice is used to choose the trees and the tuples.

*General argument `arguments/ultrafilter-forecasts-atomicity`. It requires that At every object that can be reached, the entities of each relational type are given by tables that assign a set of tuples to each finite sequence of moves of certain kinds. (Where one move undoes another, sequences are taken with such pairs cancelled; so which moves may continue a sequence can depend on the sequence.) Each move is either *tested individually*, or is one of countably many entrances tested through a free ultrafilter $U$: two tables give the same entity just if they agree throughout some tree of sequences that contains the empty one and, with each sequence, its continuation by every individually tested move and by $U$-almost every entrance. All tables are admitted, or all that are fixed by the members of a group that fix some countable set of points. (The entities may instead be pairs of such entities and entities of a second model of the same kind, possibly inside a model of set theory; or the object may be an ultrapower of one of this kind.) Here: The letters are tested individually and the entrances of the forecast through the ultrafilter. In the version with symmetric domains, tables must be fixed by the members of a group that fix a countable set. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/free-returns.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
