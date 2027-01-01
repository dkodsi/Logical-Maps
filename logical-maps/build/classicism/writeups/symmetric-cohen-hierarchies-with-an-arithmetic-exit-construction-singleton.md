# Symmetric Cohen hierarchies with an arithmetic exit [one individual]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, review of the original constant projection, 25 December 2026.</p>

## Package

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Second-Order Analytic Necessitism.** If there could be a real number structure, there is a rigid one, necessarily a real number structure, together with represented powers of every arity up to $n$: rigid properties of rigid relations among the structure's numbers and reals that necessarily represent every relation on them. One sentence for each type $\sigma$ and each $n\ge1$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **Atoms are strong atoms.** At each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Weakly Rigid Weak Rigidity.** Necessarily, being weakly rigid is a weakly rigid property of relations, including propositions.
- **□Vicinity.** Necessarily, there is a true proposition that entails the possibility of each true proposition.
- **Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ B for pure sentences.** The B instance for every closed sentence in the pure language.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

The source and the target have one individual, which every constant of type $e$ denotes.

**One hierarchy.** Let $B$ be the complete Boolean algebra of the forcing that adds one independent generic bit $d_i$ for each set $i$ of natural numbers, a condition specifying finitely many of the bits. Consider the group of automorphisms of $B$ generated by two kinds of map: permuting finitely many of the bits, and flipping one bit provided that another has the value one. The propositions are the elements of $B$. A relational entity is a function from tuples of arguments to $B$ that is fixed by all the automorphisms fixing each bit in some countable set. Identities have the value top or bottom.

**Two hierarchies.** The *target* is this hierarchy as built inside a countable model of Zermelo set theory with Choice in which that theory is said to be inconsistent; so it has nonstandard numbers. The *source* is built in the ground universe, except that each relational entity of the source is a pair: a function to $B$ as above, and an arbitrary entity of the target, to which the arrows into the target carry it. Constants of type $e$ denote a fixed individual, and relational constants denote the top element of their type.

**The worlds.** To obtain ordinary truth values, pass to a countable elementary substructure of the whole structure, and take as worlds the ultrafilters on the two resulting algebras that contain, with each existential statement, some instance of it. The source worlds all see one another and all see every target world. The target worlds see one another only. The model is evaluated at a source world.

*A member of the group Boolean-valued hierarchies without real number structures, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Analytic Necessitism, Second-Order Analytic Necessitism, Necessity of Second-Order Analysis, □Intensional Choice, Intensional Choice, □.3, Atoms are strong atoms, □Weakly Rigid Weak Rigidity, □Vicinity, Vicinity. Fails Necessity of Arithmetic, Arithmetic Necessitism.

A conditional flip forces any unique code to be fixed where the bit is unchanged and to differ where it flips. Countable antichains still let us choose a varying witness. The projection admits every inverse-image lift needed for weak rigidity, yet the standard numerals project only onto the standard part of the terminal number field.

*Write-up: [symmetric-cohen-hierarchies-with-an-arithmetic-exit](symmetric-cohen-hierarchies-with-an-arithmetic-exit.html). Address: `symmetric-cohen-hierarchies-with-an-arithmetic-exit-construction-singleton#clusters`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, combining the symmetric cluster constructions of GPT-6.3 Astra, 2026-12-25.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: The propositions of the target are infinite and countable in number. Take infinitely many pairwise incompatible ones, and let $a_0,a_1,\dots$ be the propositions of the evaluation object that have these as their components there and are false elsewhere. There are only countably many propositions at the target, so some infinite set $E$ of numbers is, for no proposition $z$ of the evaluation object, the set of all $n$ for which $a_n$ entails $z$. Let the $p$'s be the $a_n$ with $n\in E$. If they all entail $z$, then some $a_n$ with $n\notin E$ entails $z$ too, and $r$ may be that $a_n$. The target is built in a countable model, and the enumeration and $E$ are taken in the universe in which the source is constructed; what is shown there passes to the elementary substructure, and the loops and symmetries of the evaluation object do not change components at the target, so they leave any set of the $a_n$ as it is; so the property and the pairing with numerals are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Atomlessness, □Atoms are self-atoms, □Atoms are strong atoms, □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

An atom of a relational type at a reachable object would give, by existential projection, an atom of type $t$ there (as in the argument no-actuality-no-self-atoms), which the condition excludes; so no reachable object has an atom of any relational type, nor a self-atom, since a self-atom is an atom where it is instantiated. All four bridge principles therefore hold vacuously at every type and every reachable object, and Self-Atomicity (type t) fails at the evaluation point.

*General argument `arguments/no-atoms-no-self-atoms`. It requires that At every object reachable from the evaluation point, no proposition in the domain is an atom. Here: In each algebra a nonzero value is divided by a bit on which it does not depend. At a target world this divides every possible proposition. At a source world a proposition possible in the source is divided in its first component, and one possible only in the target is divided in its second. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also gives □Atomlessness, which the condition states: a reachable object with no atom of type $t$ satisfies Atomlessness. The bridge verdicts and the failure of Self-Atomicity are now also consequences of □Atomlessness by recorded results.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every world. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every world. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails B for pure sentences.

Let $\varphi$ be the sentence. It is true, and at the world in question $\Box\neg\varphi$ is true, so $\Diamond\varphi$ is possibly false: $\varphi\land\neg\Box\Diamond\varphi$. This contradicts B for pure sentences. The argument fewer-propositions-after is the case in which $\varphi$ says that there are at least $n$ propositions.

*General argument `arguments/pure-truth-lost-pure-b`. It requires that Some closed pure sentence is true at the evaluation point, while at some world seen from there it is false for ever: false there and at every world seen from there. For example, there is exactly one individual at the evaluation object, and there are always several at some later object. (The model need not be an action model.) Here: The pure sentence that says, with numerals at the type of properties of propositions, that Zermelo set theory with Choice is consistent. It is true in the source and false at every target world, and there are infinitely many propositions at both. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: The proposition paired with the generic bit $d_i$ of the target, for some set $i$ of numbers of the target, and true throughout the source. After every arrow there are later target worlds at which $d_i$ is true and later ones at which it is false. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds □Irrecoverability.

Let $p$ be true at a world $u$ that can be reached. Among the ranks of $u$ and of the worlds seen from it at which $p$ is true there is a least one, $r$; let $w$ be such a world of rank $r$. Let $q$ be any proposition true at $w$. If from $w$ one sees a world at which $p$ is false, and from there a world $x$ at which $p$ is true, then $x$ has at most the rank of $w$, and at least the rank $r$; so it has the same rank as $w$, and $q$ is possible at $x$. Thus every truth $q$ at $w$ is such that $\Box(\neg p\to\Box(p\to\Diamond q))$. So Irrecoverability holds for $p$ at $u$. As $u$ was arbitrary, it is necessary. In an ultraproduct, each factor satisfies this sentence, and so the ultraproduct does.

*General argument `arguments/well-founded-layers-irrecoverability`. It requires that The evaluation point and the worlds that can be reached from it have ordinals as ranks. A world never sees one of higher rank. And if a world $w$ sees a world $v$ of the same rank, then every proposition true at $w$ is possible at $v$, as it is if the arrow from $w$ to $v$ has a left inverse. The usual case: finitely many objects, or clusters of objects, passed in one order, with invertible loops. (The model need not be an action model. If it is an ultraproduct, this is required of each factor.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Give the source worlds rank 1 and the target worlds rank 0. All worlds of the source see one another, and so do all worlds of the target. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Symmetric Cohen hierarchies with an arithmetic exit, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Numerical rigidity can fail under invariant signature theory or necessary intensional choice, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Arithmetic exits, finite vetoes and reversible classes, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Cohen classes, choice and arithmetic rigidity, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Generic blocks separating arithmetic from both analysis schemas, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-cohen-hierarchies-with-an-arithmetic-exit.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
