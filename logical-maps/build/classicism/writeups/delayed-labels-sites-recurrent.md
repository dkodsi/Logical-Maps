# Delayed labels on ordered thresholds [two objects without an exit]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

This is a variant of [[tagged-prefix-cuts]], in which each cut has in addition one of two labels. In all but one of its versions there are two main objects, $W$ and $V$, with [[words-and-coefficients|index points]], as there.

Fix a dense linear order $I$ without endpoints in which every countable set has an upper bound, every countable set of points above a point $b$ has a lower bound above $b$, and, for any two points above $b$, some automorphism of $I$ takes one to the other and fixes everything up to $b$. A *threshold* is a pair $(c,b)$ with $b<c$ in $I$, and thresholds are ordered lexicographically; there is also one least threshold. Each $b$ in $I$ has two labels of its own. Besides an identity, the arrows are of the following kind. Each has a threshold $(c,b)$, one of the two labels of $b$, and either no column or a natural number as its column. When two arrows are composed, the one of lower threshold decides; at the same threshold, an arrow with no column counts as lower than one with a column, and between two of the same kind the column of the first and the label of the second are kept. There is one individual.

An entity of relational type is given by a table, which assigns to each arrow a set of tuples of entities, the set at the identity being the actual extension; at thresholds above some bound the set must be the same. The table must be [[external-support|supported]] by a countable subset of $I$: it is fixed by the order automorphisms of $I$, and by the exchanges of the two labels of finitely many points, that leave alone that subset and its labels. In addition, for each $a$ in $I$ there must be some $v>a$ such that at thresholds $(c,b)$ with $c\le v$ exchanging the two labels of $a$ makes no difference, either on the arrow or in the sets. Two tables give the same entity when they agree at the arrows with no column and, at each threshold separately, in almost all columns according to a fixed nonprincipal ultrafilter. So this is a [[large-set-model|large-set model]], not literally an [[action-model|action model]].

There are two objects, $W$ and $V$. Each comes with a set of points that are not individuals: two points for each threshold and, at $V$ only, one more point $*$. There is an arrow from $W$ to $V$ that keeps every point fixed. The other arrows described above exist between any two of the objects, and each of them also keeps fixed the points at lower thresholds and sends all others to one point, which is at or above its own threshold (or is $*$). A table may also depend on where an arrow sends finitely many points. The evaluation point is the identity at $W$.

Relational constants denote top.

*A member of the group Cuts with a fresh point, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Finite Weak Inextensibility, □Axiom of Infinity (type t), Necessity of Second-Order Analysis, □.3, □Atomicity, □Truths are 5-necessary. Fails Self-Atomicity (type t), Analytic Necessitism.

Write *plain* for arrows without a column. *□Finite Weak Inextensibility.* Given distinct instances $x_0,x_1,\dots$ of $F$, choose thresholds $k<j$ above everything on which $F$ and the $x_n$ depend, and let $X$ hold of everything except of $x_n$ after an arrow with threshold $j$ and column $n$. If $a$ becomes $x_n$ after this arrow, it does so after the plain arrow with threshold $k$ too, which does not change $x_n$; so this happens for at most one $n$, and everything necessarily has $X$, though $F$ is not included in it. *□.3.* Of two arrows from one object, the one of lower threshold can be reproduced after the other; at the same threshold and column, either can be reproduced after the other; and there is just one exit. *□Atomicity.* Take an arrow, or almost all columns of one threshold, at which the given entity has an instance, and keep just the images of one instance under exchanges of the labels that make no difference there. *Truths and 5-necessities* are treated as in [[tagged-prefix-cuts]], the labels playing no part. *Infinity and analysis.* There is one individual, and there are infinitely many propositions. Countably many entities have a common support, so the finite cardinalities are the standard ones and all relations on the numbers and reals of a real number structure are actual extensions. Such structures exist, on propositions, but no infinite property is rigid. *Self-Atomicity (type $t$).* A proposition that is true at $W$ or $V$ is true at every plain arrow of high threshold from that object to itself that leaves the points it depends on alone, so it is divided by the proposition true at just one of these; and one that is true at the exit is true at every arrow there, and is divided in the same way. So nothing is an atom where it is true.

*Write-up: [tagged-prefix-cuts](tagged-prefix-cuts.html). Address: `delayed-labels-sites-recurrent#shared-construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds Mathematical Possibilism. Fails Possible Infinity (type e), Intensional Choice, Relational Choice, Transversal.

Write *plain* for arrows without a column. *Choice principles.* For $b$ in $I$, $c>b$ and a label $d$ of $b$ let $q_{c,d}$ be the proposition true just at the plain arrow with threshold $(c,b)$ and label $d$, and let $U_d$ be the set of the $q_{c,d}$ for all $c>b$. Exchanging the two labels of $b$ exchanges the two sets $U_d$. Suppose $Z$ is fixed by the automorphisms of $I$ that fix everything up to $b$. If $Z$ has extension $U_d$ now, it has it after plain arrows of high threshold $(c,b)$, hence, by an automorphism, also after ones with $c$ close to $b$; but there the sets of a table are not changed by exchanging the labels of $b$. So no such $Z$ has extension $U_d$. A property that picks out exactly one property from each coextension class has a countable support, and for $b$ above it would pick out such a $Z$: so Transversal fails. A functional relation that chooses one from each pair $q_{c,d},q_{c,d^{\prime}}$ is ruled out in the same way: so Relational Choice fails. The property that holds of all the $q_{c,d}$ at every arrow to $W$ or $V$ (or from the one object to itself), and of everything at an exit, is necessarily instantiated, but after an arrow of least threshold every extension is unchanged by all exchanges of labels, so none contains exactly one of them: so Intensional Choice fails. *Mathematical Possibilism.* There is one individual. Only a few ordinals can be defined on one individual, and every finite Boolean algebra is found below a join of atoms.

*Write-up: [delayed-labels](delayed-labels.html). Address: `delayed-labels-sites-recurrent#labels-exchanged`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Holds B for sentences of Σ. Fails McKinsey.

The only objects are $W$ and $V$, and from each both can be reached, by arrows without a column, which are never omitted in testing necessity. *B for sentences of the signature.* The constants denote the same entities after every arrow, so a closed sentence is true at an arrow just when it is true at its target; if it is true now, it can be true after any arrow. *McKinsey.* The proposition that the arrow goes to $W$ can be made true and made false after every arrow, so it is never settled.

*Write-up: [tagged-prefix-cuts](tagged-prefix-cuts.html). Address: `delayed-labels-sites-recurrent#case-recurrent`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Fails Countable Boolean Completeness (type t), Irrecoverability.

*Countable Boolean Completeness (type $t$)* fails at $W$ and at $V$. Let $z_0,z_1,\dots$ be distinct points of $W$ in pairs, and let $p_k$ be true just at the arrows to $W$ that have the least threshold and a column and send the points to $z_k$. This is a countable set, and it is an actual extension. Let $u$ be an upper bound. In column $n$ let $k(n)\le n$ be the greatest $k$ such that $u$ is true there for all of $z_0,\dots,z_k$, if there is one. For each $k$, $k(n)$ exceeds $k$ in almost all columns. Make $u$ false, in each column $n$, at the arrow that sends the points to $z_{k(n)}$: the result is an upper bound strictly below $u$. *Irrecoverability.* Let $p$ be the truth that the arrow goes to the object of evaluation. Wherever it is true, let $q$ say that the pair at the least threshold is fixed by an arrow back to the same object. An arrow of least threshold to the other object makes $p$ false and collapses that pair, and an arrow back makes $p$ true again while $q$ is impossible.

*Write-up: [tagged-prefix-cuts](tagged-prefix-cuts.html). Address: `delayed-labels-sites-recurrent#case-paired-recurrent-singleton`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.*

### Fails No Pure Contingency.

Consider the pure sentence that every truth is two-hat necessary. It is true at $V$ but false at $W$, since there every truth is 5-necessary and some 5-necessary proposition is not two-hat necessary. For the first, let $p$ be true at the identity of $V$, let $N$ consist of $*$ and finitely many whole pairs of points that include those on which $p$ depends and a pair at or above its bound, and let $q$ say that the arrow goes to $V$ and fixes $N$. Suppose $q$ is ND-possible after an arrow $a$: for every proposition $r$ true there, some later arrow makes $q$ true and leaves $r$ possible. Then $a$ keeps the pairs in $N$ distinct, so it fixes them and its threshold is above theirs. If $a$ sent $*$ to a member of a pair, let $r$ say that this pair is fixed by an arrow back to the same object; a later arrow that brings $*$ back to $*$ collapses the pair, and leaves $r$ impossible. So $a$ fixes $N$ and goes to $V$, and $p$ is true at $a$. So the negation of the sentence is true at $W$ and is not necessary.

*Write-up: [tagged-prefix-cuts](tagged-prefix-cuts.html). Address: `delayed-labels-sites-recurrent#truths-at-the-two-objects`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi (truths at V), and Claude Opus 5.6 (Anthropic), prompted by Cian Dorr (the conclusion), 2026-12-26.*

### Holds □.3.

Suppose that after one arrow $p$ is necessary and $q$ false, and that after another $q$ is necessary and $p$ false. Take the one that preserves fewer pairs, and reproduce it after the other, on the pin of the proposition that is false there. That proposition is then both true and false. The arrows to other objects can be reproduced after any arrow between $W$ and $V$, and are comparable among themselves.

*Write-up: [paired-prefix-cuts](paired-prefix-cuts.html). From the group *Cuts with a fresh point*, shared argument `cuts-with-a-fresh-point#comparable-prefixes`. It requires that Of two cuts from one object, the one that preserves fewer pairs can be reproduced after the other, exactly or on any set of index points allowed as a pin. If cuts have tags, it can be reproduced after almost every tagged copy of the other; and of two cuts at one place with the same tag, either can be reproduced after the other. The arrows to other objects, if any, can be reproduced after any arrow between $W$ and $V$, and are comparable among themselves. Here: Of two arrows with different thresholds the lower one is the other followed by a copy of itself. At the same threshold and with columns, take a column common to the two sets concerned: either arrow is the other followed by one with the label, output and target required. In the version with one object there are no index points, and the reasoning is the same. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Two-hat necessities are ND-necessary. Fails 5-necessities are two-hat necessary.

For a true proposition $z$ at $W$, let $u_z$ say that the arrow goes to $W$ and keeps distinct the pairs of a pin of $z$, enlarged to whole pairs. (If entities also depend on a bound, include a pair at the bound.) Suppose $u_z$ is possible after an arrow $a$. Then $a$ keeps those pairs distinct. Let $r$ be true at the target of $a$, and follow $a$ by a cut to $W$ beyond all the pairs concerned. This makes $z$ true; and a further cut, back to $V$ if that is the target of $a$, makes $r$ true again. So $z$ is ND-possible wherever $u_z$ is possible.

*Two hats.* So if $z$ witnesses that a proposition is two-hat necessary, then $u_z$ witnesses that it is ND-necessary.

*5-necessity.* Let $Y$ be the property that holds of every proposition at $W$ and at the exits, and at $V$ of exactly the propositions with a pin that consists of paired points. That an extra point of $V$ goes to an extra point does not have $Y$. So the proposition $P$ that every proposition has $Y$ is false exactly at the arrows to $V$. For each $z$ at $W$ (true or not), wherever $u_z$ is possible the pin of $z$ has gone to paired points, so $z$ has $Y$; so $Yz$ is ND-necessary, and hence 5-necessary. Since the Barcan principle holds for 5-necessity, $P$ is 5-necessary. But it is not two-hat necessary: every $u_z$ is possible after the inclusion $W\to V$, so every truth $z$ is ND-possible there, though $P$ is false.

*Write-up: [paired-prefix-cuts](paired-prefix-cuts.html). From the group *Cuts with a fresh point*, shared argument `cuts-with-a-fresh-point#inclusion-at-w`. It requires that Evaluation is at $W$, where all index points come in pairs, and entities have pins of a limited size. A cut can be placed beyond the points of any two pins, and beyond any bounds on which the entities depend. An arrow to $W$ that keeps the pairs of a pin distinct agrees on that pin with the identity, or with a symmetry that the entities respect. No arrow leads from an object other than $W$ and $V$ to either of them. Here: Pins are finite, every countable set of thresholds has an upper bound, and no table may ignore an arrow without a column. Include in each pin the pair at the bound. The propositions used do not depend on labels, and that a proposition has a pin of paired points is unaffected by the symmetries. Nothing leads back from the exit, if there is one. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Finite Weak Inextensibility.

Let $F$ be a relation at an object $V$ that can be reached whose actual extension $E$ is infinite, and take $b_n$, $h_n$ and $X$ as the condition provides. By (c) every present instance of $F$ necessarily has $X$. But after each $h_n$ something, namely the tuple $b_n$ itself (not its image), has $F$ and lacks $X$; so by (d) it is not necessary that whatever has $F$ has $X$, that is, not $F\le X$. Hence $F$ is not weakly inextensible. So a weakly inextensible relation has a finite actual extension, and is therefore [[finite-relations|finite]].

The work lies in checking (c), and it is done in one of two ways. In both, $X$ is given by a table that is full except that after $h_n$ it omits $b_n$ alone (or $b_n$ with its finitely many images under the symmetries that $X$ must respect, in which case the $b_n$ are chosen from different orbits, and 'is $b_n$' below means 'is one of those images'); and the filter makes failure after only finitely many of the $h_n$ harmless, so it is enough that a given tuple becomes $b_n$ after $h_n$ for only finitely many $n$. This is applied anew at each point where $X$ is still, or again, in its initial state, to what the tuple has become there; so finitely many moves are discarded at each such point.

*Lower priority.* Moves have a priority and a column, and a move of lower priority overrides those of higher priority. $F$ and all the $b_n$ are unchanged by moves of priority at or above some $k$, and $h_n$ is the move of priority $j>k$ and column $n$. Suppose $a$ becomes $b_n$ after $h_n$ and $b_{n'}$ after $h_{n'}$. Apply next a move of priority $k$ and column $m$. It leaves $b_n$ and $b_{n'}$ as they are, but its effect after $h_n$ is the same as after $h_{n'}$. So for almost all $m$ the results are the same, and $b_n=b_{n'}$. So $a$ meets at most one omission.

*Return.* The move $h_n$, of index $j$ above the bound of $F$, is undone by a return $R_j$ that may follow it. If $R_j$ takes the members of $E$ to infinitely many tuples, choose the $b_n$ to have different images; a tuple $a$ that becomes $b_n$ after $h_n$ is the image of $b_n$ under $R_j$, which fixes $n$. Otherwise $R_j$ takes infinitely many members of $E$ to one tuple $u$, and only $u$ can become one of them after an $h_n$; choose the $b_n$ among them so that $b_n$ is not what $u$ becomes after $h_n$. The table of $X$ omits $b_n$ just when $h_n$ is the only entrance not yet undone, letters of index above $j$ being ignored, and it is full for good after any other letter; so $X$ satisfies the restrictions on tables. Since $V$ was any object that can be reached, Finite Weak Inextensibility is necessary.

*General argument `arguments/finite-weak-inextensibility-by-fresh-moves`. It requires that At every object $V$ that can be reached from the evaluation object, either every type has finitely many entities, or the following holds. Let $F$ be an entity of relational type at $V$ and $E$ an infinite set of members of its actual extension. Then there are distinct members $b_0,b_1,\dots$ of $E$, moves $h_0,h_1,\dots$ from $V$ to itself (each $h_n$ may be a family of moves), and an entity $X$ at $V$, such that: (a) after $h_n$, $F$ holds of $b_n$ itself; (b) after $h_n$, $X$ does not hold of $b_n$ itself; (c) $X$ necessarily holds of every tuple of $V$; (d) nothing that is false after every $h_n$ is necessary at $V$. (Since $h_n$ leads back to $V$, $b_n$ is also a tuple of the object it leads to. In (a) and (b) that tuple is meant, and not what $b_n$ becomes after $h_n$, of which $X$ does hold, by (c).) A single $h_n$ need only act on the tables that represent entities, not on the entities themselves. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: Lower priority: a countable set of thresholds has a bound $k$. The moves are the arrows with one threshold above $k$, taken with both of its labels, in column $n$ (at $V$, those that send $*$ to $*$); $X$ omits $b_n$ there. After an arrow with a lower threshold still above $k$ the column is forgotten, while $b_n$ is unchanged. $X$ is top at the exit, where the argument is that of [[ordinal-priority-cofinite-full]]. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: Every object, exits included, has one individual. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: Every object, exits included, has one individual. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/delayed-labels.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
