# Growing stages with ordered loops [growing individual domains]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **□Vanishing Actuality.** Necessarily, there is an actual-world proposition that is, necessarily, impossible if false.
- **□McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Weakly Rigid Power.** Necessarily, if a relation is weakly rigid, so is the property of being a weakly rigid relation that entails it.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Possible Infinity (type t).** Possibly there are not finitely many propositions: the Axiom of Infinity at this type, under a diamond.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Each stage has a universe of sets and a size $k$, a positive integer of that universe. All sets mentioned are sets of that universe.

The domains at the stages are defined by recursion on type, for every positive size $y$ at once. An extension at $y$ is any set of tuples from the argument domains at $y$. At size $k$ a relational entity consists of a table, giving an extension at $k$ for each loop of the stage, and one or more [[reduced-returns|germs]] $[f]$, where $f(y)$ is an extension at size $y$. Two functions have the same germ when they agree on a large set of sizes. The extension of an entity is the entry of its table at the identity.

An arrow to a stage of larger size $l$ evaluates the germ at $l$: the image of the entity has the extension $f(l)$ at every loop and keeps the same germ throughout. The size $l$ belongs to every earlier large set, so the choice of $f$ does not matter. Conversely, if two germs differ, some next stage reveals it. A term is evaluated at each loop on the shifted parameters, and its germ at size $y$ is found by evaluating it on the images the parameters would have at size $y$.

Fix a free ultrafilter $U$ on the positive integers in the universe $V_{\omega+\omega}$; its members are the large sets of sizes. Take successive elementary extensions of the universe, the size at each new stage being an integer that belongs to every $U$-large set of the preceding universe. Start at the first such extension, whose size is already nonstandard. The individuals at size $y$ are the integers from $0$ to $y-1$.

The loops at size $k$ are the integers from $0$ to $k-1$, composed by taking the maximum, so that $0$ is the identity. A table assigns an arbitrary extension to each, and a loop $m$ replaces the entry at $n$ by the entry at $\max(m,n)$. The single germ is left unchanged. Loops fix the individuals. There is one arrow to each later stage, acting on individuals by inclusion; when parameters are evaluated at a size too small to contain an individual, zero is used instead. Individual constants denote zero and relational constants top.

*A member of the group Stages of growing finite size, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Potential Infinity (type e). Fails Possible Infinity (type e).

Let the property of having $m$ instances have the same extension at every loop, and let its germ be given by the same property at each size. Later stages then give the same count, even where the loops identify individuals, since every individual of the stage is considered. The set of these properties is the extension of an entity, and by induction in the universe of the stage it is included in every property that contains zero and is closed under successor. Different counts differ at all sufficiently large sizes, enough even for cofinite germs. The total is counted by $k$, and every old number is realized on a child. For free words both pure verdicts pass to the compactness model.

*Write-up: [growth-with-cyclic-and-priority-returns](growth-with-cyclic-and-priority-returns.html). Address: `growing-ordered-stages-individuals-segment#unbounded-individual-counts`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds No Contingency (signature Σ).

The interpretations of the constants are uniform and preserved by all arrows. Each fixed closed sentence defines a truth set of sizes in the starting universe. The ultrafilter decides it once for all generic stages.

*Write-up: [increasing-hyperfinite-stages](increasing-hyperfinite-stages.html). Address: `growing-ordered-stages-individuals-segment#homogeneous-signature`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, extended to ordered loops by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Truths are ND-necessary, □.3, □Irrecoverability, □Grz, □Vanishing Actuality, □McKinsey, □Self-atoms are strong atoms. Fails Atoms are self-atoms (type t).

The true proposition supported only at loop zero vanishes under each proper move. Hence its possibility entails every current truth, witnessing ND-necessity. Any two arrows from a stage compare by postcomposition, giving .3. A truth with germ one becomes necessary on a strict move. With germ zero move to its last occupied loop, which exists by internal finiteness. Any subsequent loss is permanent, giving Grz and hence Irrecoverability throughout. Strict moves settle every proposition. An occupied germ repeats its extension at every loop after a strict move, and an occupied positive loop repeats its extension at zero and there after shifting to it. A self-atom must therefore consist of one tuple at zero, which is strong. The scalar atom confined to the germ becomes top on a strict move.

*Write-up: [growing-ordered-stages](growing-ordered-stages.html). Address: `growing-ordered-stages-individuals-segment#maximum-loops`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Potential Infinity (type t). Fails Possible Infinity (type t).

A proposition is given by $k$ truth values, one for each loop, and one more for its germ, so there are $2^{k+1}$ of them. For each internal $m$ repeat the test for $m$ current instances on every loop and use that family of tests at variable sizes in the germ. Leaving out one instance shows that each of these properties is the successor of the one before. The set of them is the extension of an entity, and by induction in the universe of the stage every property that contains zero and is closed under successor contains all of them. The germs distinguish the counts at sufficiently large sizes. One number counts all the propositions here, yet every number here counts a property at the next stage.

*Write-up: [increasing-hyperfinite-stages](increasing-hyperfinite-stages.html). From the group *Stages of growing finite size*, shared argument `growing-domains-along-elementary-extensions#finite-everywhere-unbounded-at-each-stage`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, extended to ordered loops by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Atomicity, □Boolean Completeness (type t).

At any stage take a tuple from an occupied loop entry and use it alone at that loop, with everything else empty. This gives an atom. In a nonzero germ choose one tuple at each occupied size by internal Choice. Every subgerm of this singleton germ is zero or the whole germ by the ultrafilter law. Every admitted current family of propositions is internal and has a join in the internally finite scalar algebra.

*Write-up: [increasing-hyperfinite-stages](increasing-hyperfinite-stages.html). From the group *Stages of growing finite size*, shared argument `growing-domains-along-elementary-extensions#atomic-extensions`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, extended to ordered loops by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Inextensible Comprehension.

For a given actual extension use its transported images at the loops and an empty germ. At each loop the subsequent extensions at the loops are exact images of the current members by composition of direct images, and every extension after a strict entrance is empty. This gives inextensibility at every stage.

*Write-up: [hyperfinite-stage-rigid-powers](hyperfinite-stage-rigid-powers.html). From the group *Stages of growing finite size*, shared argument `growing-domains-along-elementary-extensions#inextensible-loop-extensions`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, extended to ordered loops by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Modal Well-Ordering.

Internally choose a well-order of the given sort at every positive integer. Use the selected order for the actual extensions at the loops and the function of all these orders for the germ. At every subsequent stage the extension well-orders the internal domain, and every admitted nonempty property has an internal extension.

*Write-up: [hyperfinite-stage-rigid-powers](hyperfinite-stage-rigid-powers.html). From the group *Stages of growing finite size*, shared argument `growing-domains-along-elementary-extensions#well-ordered-extensions`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, extended to ordered loops by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-11-27.*

### Holds □Tame Rigidity, □Weakly Rigid Power, □Rigid Power.

In the internal ultrapower a tester can exclude any first-target tuple outside the image of the current members of a weakly rigid relation. Project the resulting exact image to the individuals and retained germs. These data are diagonal and internal, hence come from an internally finite family. They determine all strict images. Any internal subfamily lifts, since subsets of an internally finite set stay diagonal. For a subrelation after a loop take the full preimage within the current members. Its strict data still lie in the same finite family, so its exact images are admitted even when the loop has no inverse.

*Write-up: [hyperfinite-stage-rigid-powers](hyperfinite-stage-rigid-powers.html). From the group *Stages of growing finite size*, shared argument `growing-domains-along-elementary-extensions#rigid-lifts-through-a-single-germ`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, extended to ordered loops by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: At each stage $M_v$ is the universe of that stage, an elementary extension of $V_{\omega+\omega}$. A table assigns an arbitrary extension to each loop, so every set of tuples in $M_v$ is an actual extension, and the group is trivial. Elementary extensions verify the same analytical sentences. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Arithmetic Necessitism.

The property of being a number is defined by a closed term, so it is the same property at every object. At $V$ every present number necessarily has the property $X$ given by the condition. But after a further move something is a number and lacks $X$, so being a number does not entail $X$ at $V$, and is not weakly inextensible there. A rigid property is weakly inextensible at every object that can be reached. So the numbers of type $\sigma$ do not form a rigid property, although the hypothesis of Arithmetic Necessitism holds for $\sigma$.

In the models to which this applies, the property is found by omission. After a move with index $n$ (an entrance, or an increase to size $n$) it holds of everything except the number $n$. Any number present at $V$ is then omitted at one index at most, and so necessarily has the property. But the move that is given by the ultrafilter leads to a number that is not the image of any number at $V$, the class of the sequence $0,1,2,\dots$, and this is omitted.

*General argument `arguments/new-numbers-arithmetic-necessitism`. It requires that For some type $\sigma$ it is necessary that zero is not a successor and that successor is injective on the numbers of type $\sigma$. At some object $V$ that can be reached from the evaluation object some property necessarily holds of every number of that type at $V$, but after some further move there is a number of which it does not hold. Here: Take individuals to be counted, and let their number at each size be that size. The size $k$ of a stage counts all its individuals, every number of a stage counts a property at the next one, and different numbers stay different at almost all sizes, so the condition on zero and successor is necessary. Let $X$ have a full table at the present size and, at each size $y$, omit the number $y$. A number present at $V$ is smaller than the size of the next stage, so it is never omitted; but the size of the next stage is a number there and is omitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Growing stages with ordered loops, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Unbounded finite individual domains, including returns, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/growing-ordered-stages.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
