# Paired cuts with hidden real coordinates [exit to a line]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the version with an exit to a line, 25 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical check of the paired terminal settings, including support, the finite and arithmetic tests and the two-hat calculation, 26 December 2026.</p>

## Package

- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **□Finite Weak Inextensibility.** Necessarily, every weakly inextensible relation, including a proposition, is finite.
- **Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

There are two main objects, $W$ and $V$. Each has a set of [[words-and-coefficients|index points]], which are not individuals. At $W$ they come in pairs $\{b_i,b'_i\}$, for $i$ in a linearly ordered set. $V$ has the same pairs and one or more extra unpaired points. An arrow between these objects acts on the index points as a function, and a composite arrow as the composite function; unless the text below mentions copies of an arrow, this function determines it. A *cut* keeps the pairs in some initial segment of the order distinct and collapses each of the others. There are cuts from either object to either, and an inclusion $W\to V$.

The pairs are indexed by the countable ordinals, and $V$ has one extra point $*$. A cut at $i$ fixes the pairs below $i$ and sends every other point to a single point at or above $i$, or to $*$. As in [[tagged-prefix-cuts]], each cut occurs in a plain copy and in copies tagged by natural numbers. A composite has the lesser index, plain counting as less than tagged at the same index, and the first tag met at that index.

There is one individual at each object. This is a [[large-set-model|large-set model]], not literally an [[action-model|action model]]. An entity assigns to each arrow an extension with values in a complete Boolean algebra $B$, and entities are identified when they agree at every plain arrow and, at each index, at almost all tags in the sense of a fixed free ultrafilter. A sentence with Boolean value one or zero has the corresponding verdict, and passing to an ordinary two-valued model preserves these verdicts.

$B$ is the forcing algebra adding a map $\pi$ from a set $A$ of labels to a set $J$, and a Cohen real $c_j$ for each $j\in J$, with $A$ and $J$ of size $\aleph_1$. An entity must be invariant under all permutations of $J$, and have a countable [[external-support|support]] in $A$. So the bits of $c_{\pi(i)}$ are available Boolean values, but which $j$ is $\pi(i)$ is not. At arrows into $W$ and $V$ its extensions must also have a finite [[pinning|pin]] and ignore cuts beyond some countable bound. One arrow leads from $W$ and one from $V$ to a third object $T$, whose loops are plain and tagged cuts without any index points, under the same rule. No arrow leads back from $T$. At the arrows into $T$ the extensions must be invariant under permutations of $A$ too, and at $T$ they are constant from some index on. Relational constants denote top. Evaluate at $W$.

*A member of the group Cuts with a fresh point, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Second-Order Analytic Necessitism, McKinsey. Fails 5-necessities are two-hat necessary.

Symmetry prevents real structures at every site, while tagged cuts exclude infinite weakly inextensible relations and the compulsory exit gives McKinsey without eliminating the two-hat obstruction.

*Write-up: [paired-cuts-with-an-exit-to-a-line](paired-cuts-with-an-exit-to-a-line.html). Address: `paired-cuts-with-hidden-real-coordinates-exit-line#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Finite Weak Inextensibility.

The two cuts above all the tuple bounds give the stronger finiteness test on the full local domains at W, V and the exit. At V both cuts must send the tail to the singleton to preserve a pin containing it.

*Write-up: [paired-cuts-with-an-exit-to-a-line](paired-cuts-with-an-exit-to-a-line.html). Address: `paired-cuts-with-hidden-real-coordinates-exit-line#omissions-at-every-site`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails □McKinsey.

At $T$, fix a label $i\in A$ and let $p$ be the proposition whose extension at every arrow is the Boolean value that the first bit of $c_{\pi(i)}$ is $1$. It is supported by $i$ and invariant under the permutations of $J$, so it is admitted, and its value is neither zero nor one. A proposition is necessary with value one if it is $\top$, and with value zero otherwise. Every arrow out of $T$ sends $p$ to itself, so $\Box p$ and $\Box\neg p$ have value zero at every arrow; hence $\Box\Diamond p$ has value one and $\Diamond\Box p$ value zero, and McKinsey fails at $T$. So □McKinsey fails at $W$.

*Address: `paired-cuts-with-hidden-real-coordinates-exit-line#undecided-value-at-the-exit`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Two-hat necessities are ND-necessary. Fails 5-necessities are two-hat necessary.

For a true proposition $z$ at $W$, let $u_z$ say that the arrow goes to $W$ and keeps distinct the pairs of a pin of $z$, enlarged to whole pairs. (If entities also depend on a bound, include a pair at the bound.) Suppose $u_z$ is possible after an arrow $a$. Then $a$ keeps those pairs distinct. Let $r$ be true at the target of $a$, and follow $a$ by a cut to $W$ beyond all the pairs concerned. This makes $z$ true; and a further cut, back to $V$ if that is the target of $a$, makes $r$ true again. So $z$ is ND-possible wherever $u_z$ is possible.

*Two hats.* So if $z$ witnesses that a proposition is two-hat necessary, then $u_z$ witnesses that it is ND-necessary.

*5-necessity.* Let $Y$ be the property that holds of every proposition at $W$ and at the exits, and at $V$ of exactly the propositions with a pin that consists of paired points. That an extra point of $V$ goes to an extra point does not have $Y$. So the proposition $P$ that every proposition has $Y$ is false exactly at the arrows to $V$. For each $z$ at $W$ (true or not), wherever $u_z$ is possible the pin of $z$ has gone to paired points, so $z$ has $Y$; so $Yz$ is ND-necessary, and hence 5-necessary. Since the Barcan principle holds for 5-necessity, $P$ is 5-necessary. But it is not two-hat necessary: every $u_z$ is possible after the inclusion $W\to V$, so every truth $z$ is ND-possible there, though $P$ is false.

*Write-up: [paired-prefix-cuts](paired-prefix-cuts.html). From the group *Cuts with a fresh point*, shared argument `cuts-with-a-fresh-point#inclusion-at-w`. It requires that Evaluation is at $W$, where all index points come in pairs, and entities have pins of a limited size. A cut can be placed beyond the points of any two pins, and beyond any bounds on which the entities depend. An arrow to $W$ that keeps the pairs of a pin distinct agrees on that pin with the identity, or with a symmetry that the entities respect. No arrow leads from an object other than $W$ and $V$ to either of them. Here: As in [[tagged-prefix-cuts]]: pins are finite and bounds countable, there is a plain cut at every countable ordinal, and nothing leads back from the exits. Truth values in $B$ make no difference: the propositions $u_z$ have value zero or one at each arrow, and a proposition with a value other than zero is possible with value one. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each object, and identity is literal, with values zero and one. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each object, and identity is literal, with values zero and one. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Paired cuts with hidden real coordinates, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two hats and finite inextensibility, 25 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Hidden real coordinates and combined terminal settings, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/paired-cuts-with-hidden-real-coordinates.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
