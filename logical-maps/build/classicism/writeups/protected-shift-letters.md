# An exact shift before the generic returns

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Finite Inextensibility.** Necessarily, every inextensible relation, including a proposition, is finite.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Logical Necessity.** The Logical Necessity schema: necessity at distinct matching constants is equivalent to universal truth of the pure-formula. Preserve the side conditions of Witnessed Possibility.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **□Actuality.** Necessarily, there is a true proposition that entails every true proposition.
- **□Truths are two-hat necessary.** Necessarily, every truth is two-hat necessary. In C this is the identity $\hat{\hat\Box}=\lambda p\, .\,p$.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ Tame Rigidity.** Every weakly rigid relation, including a proposition, is rigid.
- **¬ Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **¬ BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **¬ Self-atoms are atoms (type t).** Every self-atom is an atom.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

Besides the moves described next there are free letters $p_l$, one for each way of substituting distinct constants of Σ for the variables of a formula without constants; nothing cancels against them. The constants are [[gluing|glued]]: for each such formula that is true of some entities, the constants substituted in it denote such entities after the corresponding letter.

There is one individual. The moves are words in a [[loops-and-returns|return]] $j$, a *shift* $h$ and [[roots-and-entrances|entrances]] $0,1,2,\dots$, written in the order in which they are made, with two cancellations: $h$ followed by $j$ is no move at all, and an entrance followed by $j$ is the same as $j$ followed by $h$. So a return from an entrance does not lead back to the original entity, but to what became of it after $j$ and then $h$; the shift can be undone exactly. A relational entity assigns an extension, a set of tuples of entities, to every reduced word, and its actual extension is the one at the empty word. Two tables are identified when they agree at every word that does not begin with some returns followed by an entrance and, for each $a$, for almost all $n$ (in the sense of a fixed free ultrafilter), at every word beginning with $a$ returns and the entrance $n$. A proposition is necessary when its table is identified with the one that is true everywhere. This structure, evaluated as it stands, is a [[large-set-model|large-set model]], not an [[action-model|action model]].

*A member of the group Reduced-power stacks, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Inextensibility, □Axiom of Infinity (type t), Modal Well-Ordering, Necessity of Second-Order Analysis. Fails Tame Rigidity, Finite Weak Rigidity, BF (type t), Possible Infinity (type e), Analytic Necessitism, Functional Choice.

The first return tests a projection of the original input. The shift makes every input available to that projection, which allows the finite bound after shifting without imposing it on weak rigidity at the source.

*Write-up: [protected-shift](protected-shift.html). Address: `protected-shift-letters#common`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Logical Necessity, □Atomicity, Mathematical Possibilism.

Independent subtrees realize the witness assignments. Basic isolated rows supply atoms.

*Write-up: [protected-shift](protected-shift.html). Address: `protected-shift-letters#letters`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Fails Self-atoms are atoms (type t).

Let $p$ and $p^{\prime}$ be two of the free letters. The proposition true at the words $p$ and $p^{\prime}$ only is not an atom. Nothing cancels against a free letter, so after either word it is true at the empty word only, and is then an atom. So it is a self-atom that is not an atom.

*Address: `protected-shift-letters#two-letters-as-a-self-atom`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: Let $p_k$ be true exactly at the words consisting of an entrance $n$ followed by $k$ shifts $h$, whatever group element the move carries. Let $z$ be entailed by every $p_k$. For each $n$ let $k(n)$ be the greatest $k\le n$ such that, beyond the entrance numbered $n$, $z$ is true wherever $p_0,\dots,p_k$ are, as the model compares tables (if there is none, let $r$ be false there); $k(n)$ exceeds any given number for almost all $n$. Let $r$ be true, beyond the entrance numbered $n$, exactly where $p_{k(n)}$ is. Then $r$ is compatible with $z$, being true after almost every entrance only where $z$ is, and incompatible with each $p_k$, since $k(n)\ne k$ for almost all $n$. Any set of tuples may be the actual extension of an admitted entity here, so the property and the pairing with numerals are in the domain. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual, and only one stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual, and only one stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □Actuality, □Truths are two-hat necessary.

At any object in question, a true proposition entailing every truth is what Actuality asks for. Let $p$ be true, and let $a$ be the proposition of the condition; $a$ is true and entails $p$. We show that $a$ is not ND-possible at any arrow $h$ at which it is false. Some proposition $v$ true at $h$ is impossible at every later arrow at which $a$ is true. So at $h$ it is necessary that if $v$ is possible, $a$ is false: $v$ witnesses that $\neg a$ is ND-necessary at $h$. So necessarily, if $a$ is ND-possible then $a$, and hence $p$, is true. Thus $a$ is a truth whose ND-possibility necessitates $p$, which is what it is for $p$ to be two-hat necessary. All this holds at the target of every arrow out of the evaluation object, so both principles are necessary.

*General argument `arguments/regained-at-a-loss-everywhere`. It requires that At the evaluation object, and at the target $V$ of every arrow out of it, some proposition $a$ in the domain is true and entails every truth there; and for every arrow $h$ out of $V$ at which $a$ is false, some true proposition in the domain at the target of $h$ is impossible at every later arrow at which $a$ is true again. In a model that is not literally an action model, “arrow” means “world seen”, and sets of worlds that necessity disregards are left out. Here: All tables are admitted. Let $a$ be the proposition true at the empty word alone. It entails every truth. Suppose $a$ is false after a word $u$ and true again after further moves $k$. Only $j$ cancels anything ($h$ followed by $j$ is the identity, and an entrance followed by $j$ is $j$ followed by $h$), so $k$ reduces to a power $j^m$ with $m\ge1$: for instance, $h$, an entrance and $j$ twice make the identity. After $u$ let $v$ again be the proposition true at the empty word alone; it is impossible after $j^m$, since no later move undoes $j$. There is one object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: Fix a free letter $p_l$. Nothing cancels against it, so the number of its occurrences in a reduced word is well defined. The proposition true at the words in which that number is even can always be made true and always be made false by a further use of $p_l$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Strong Actuality.

At any object in question let $a$ be the proposition of the condition, let $h$ be an arrow out of that object and $q$ any proposition in the domain at the target of $h$. The later arrows at which $a$ is true are not separated by $q$: it is true at all of them or false at all of them. So at $h$ (in a model that is not literally an action model, by the condition directly) the proposition $a$ necessarily entails $q$ or necessarily entails $\neg q$. As $h$ and $q$ were arbitrary, $a$ is a true strong atom. So Strong Actuality holds at the target of every arrow out of the evaluation object, and is necessary.

*General argument `arguments/undivided-actual-world`. It requires that At the evaluation object, and at the target $V$ of every arrow out of it, some proposition $a$ in the domain is true, and after no arrow $h$ out of $V$ does a proposition in the domain at the target of $h$ separate two arrows $k,k^{\prime}$ for which $a$ is true at both $k\circ h$ and $k^{\prime}\circ h$. In a model that is not literally an action model, the second clause says that, for every world $h$ seen (sets of worlds that necessity disregards left out) and every proposition $q$ in the domain there, $a$ necessarily entails $q$ or necessarily entails $\neg q$. Here: All tables are admitted. Let $a$ be the proposition true at the empty word alone. If further moves $k$ after a word $u$ lead back to the empty word, $k$ reduces to a power of $j$, since only $j$ cancels anything, and only one power will do, since $j^r$ is not the identity for $r\ge1$. So after any word $a$ is true at one reduced word at most, and no proposition separates the arrows at which it is true. There is one object. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/protected-shift-letters.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
