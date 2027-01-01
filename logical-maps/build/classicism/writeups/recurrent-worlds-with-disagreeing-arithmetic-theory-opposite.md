# Recurrent worlds with disagreeing arithmetic [opposite continua]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; checked by Independent OpenAI Codex (GPT-6) researchers, prompted by Daniel Kodsi, checked the set-theoretic construction, higher-type admission, arithmetic guards and local choice., GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the opposite-continua setting, 24 December 2026., GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent checks of the homogeneous diagram, term operations, local orders, arithmetic, enumeration obstruction and stack extension, 26 December 2026..</p>

## Package

- **□Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Truths are 5-necessary.** Necessarily, every truth is 5-necessary: necessary under every S5 operator. In C this is the identity $\Box_5=\lambda p\, .\,p$.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Weakly Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with a weakly inextensible one.
- **□Self-atoms are strong atoms (type t).** Necessarily, every self-atom is a strong atom.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **5.** Every possible proposition is necessarily possible.
- **□Well-Ordering.** Necessarily, every type, including e, is well-ordered by some relation.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **□Tame Rigidity.** Necessarily, every weakly rigid relation, including a proposition, is rigid.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ □Two-hat necessities are ND-necessary.** Necessarily, whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat. In C this is the identity $\hat{\hat\Box}=\Box_{\ne}$.
- **¬ □Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ Plenitude.** Every total single-valued binary relation is represented by an operation. Its output type is relational, as required by the type system.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The basic construction, which each member uses or modifies as described below, is this. There are two kinds of world, positive and negative, and each can see the other. $A$ is a set universe; $B$ is another, a set structure in $A$, which denies an arithmetical sentence true in $A$; and $T$ is an elementary copy of $A$, a set structure in $B$ that $B$ regards as countably saturated. The individuals are the natural numbers of $A$ at a positive world and those of $B$ at a negative one, except where another domain is specified. A relation at a negative world consists of an extension there, from $B$, and an entire relation of $T$, its *return part*. The arrow back to a positive world identifies $T$ with $A$ and reads the return part. A relation at a positive world consists of an extension there and enough information to compute its extension at the negative worlds, coded by reals of $B$; its return part there is its own image in $T$. So going to a negative world and back acts as an elementary map of $A$, and saturation makes the interpretation of every term denote. Names are interpreted by zero and by relations true of everything at every world.

Start with $H_\lambda$, for a sufficiently large regular $\lambda$, as the set universe $A$ (or an elementary substructure of it), and with the recursive theory $S$ of the arithmetic excursion. Let $\theta$ assert the consistency of the chosen theory with all true universal arithmetic sentences with recursive tests. This is the sentence about which the worlds disagree: $B$ satisfies the chosen theory and those arithmetic sentences, and denies $\theta$. The universe $T$, which $B$ presents, is required to satisfy the theory of $H_\lambda$. Use $S+\chi$, where $\chi$ is the opposite of the CH verdict in $H_\lambda$, and $S$ also says that certain further ranks exist. The universe $B$ regards $T$ as countable, and as so homogeneous that any two finite sequences which satisfy the same formulas with parameters of bounded rank are exchanged by an automorphism that fixes everything of a somewhat lower rank. A relation at the negative world may have any set of tuples in $B$ as its extension there. A relation at the positive world has an extension there and a label for its extension at the negative world. The extensions that have labels are those definable in $B$ from members of the image of $A$ in a way that respects the automorphisms, and the automorphisms ensure that there are few enough of them for a set of labels in $A$. There is no fold, but by elementarity what is true at every world is as if $T$ were $A$. A relation at the negative world has a single extension. Evaluate at the positive world.

*A member of the group Recurrent worlds with changing arithmetic, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails Necessity of Arithmetic.

The consistency of each finite fragment of the positive theory is a true universal arithmetic assertion available at negative. At both worlds local induction holds for every admitted numerical extension. The mixed successor relation identifies each local Peano presentation with Frege arithmetic at counting type $e$. Both guards hold, and either verdict on $\theta$ remains reachable after every move.

*Write-up: [recurrent-worlds-with-disagreeing-arithmetic](recurrent-worlds-with-disagreeing-arithmetic.html). Address: `recurrent-worlds-with-disagreeing-arithmetic-theory-opposite#recurrent-arithmetic-disagreement`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-28.*

### Holds □Atomicity (type t), □Boolean Completeness (type t), □.3, □Truths are 5-necessary, □Axiom of Infinity (type e), □Weakly Inextensible Comprehension, □Self-atoms are strong atoms (type t), B for sentences of Σ. Fails □Two-hat necessities are ND-necessary, □Irrecoverability.

In either theory the two recurrent bits at positive acquire one independent initial bit at negative. Thus the scalar algebras have four and eight elements respectively. A true atom masks a current extension for weak inextensibility. Recurrence gives Signature B. At positive the current atom returns unchanged and fails ND necessity, while at negative the initial atom dies on departure. Neither test uses a continuum verdict.

*Write-up: [recurrent-opposite-continua](recurrent-opposite-continua.html). Address: `recurrent-worlds-with-disagreeing-arithmetic-theory-opposite#alternating-bits`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Non-contingency of the Continuum Hypothesis.

Adding $\chi$ changes the negative theory without changing the finite consistency tests for the positive return. Local sets of numbers and relations on their reals have admitted presentations in each universe, so the CH disagreement survives.

*Write-up: [recurrent-opposite-continua](recurrent-opposite-continua.html). Address: `recurrent-worlds-with-disagreeing-arithmetic-theory-opposite#opposite-continua`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds 5.

Both positive and negative readings of any current proposition recur indefinitely.

*Write-up: [recurrent-opposite-continua](recurrent-opposite-continua.html). Address: `recurrent-worlds-with-disagreeing-arithmetic-theory-opposite#case-positive`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Well-Ordering.

At each of the two worlds every set of tuples that belongs to the world's own universe is an extension. So a well-ordering, in that universe, of the domain of any type is an extension there. For the version with a stack at the negative world, see the section on the stack in the write-up [Rigidity in the recurrent arithmetic model](recurrent-arithmetic-with-a-negative-stack.html#a-stack-at-the-negative-point).

*Write-up: [homogeneous-arithmetic-returns](homogeneous-arithmetic-returns.html). Address: `recurrent-worlds-with-disagreeing-arithmetic-theory-opposite#orders-at-both-worlds`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Gallin Extensional Comprehension, B for sentences of Σ.

Given an extension at the positive world, let a relation have it there, and hold at the negative world of the tuples whose return parts are in its image. It and its negation are persistent. A closed sentence true at either world is possible at both. For the version with a stack at the negative world, see the section on the stack in the write-up [Rigidity in the recurrent arithmetic model](recurrent-arithmetic-with-a-negative-stack.html#a-stack-at-the-negative-point).

*Write-up: [homogeneous-arithmetic-returns](homogeneous-arithmetic-returns.html). Address: `recurrent-worlds-with-disagreeing-arithmetic-theory-opposite#projected-extensions`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails Intensional Choice, Modal Well-Ordering, Plenitude.

Let $q$ be the arithmetical sentence, true at the positive world and false at the negative one. At the negative world a property entailing $q$ is determined by its return part, so there are only countably many. If Intensional Choice held, one enumeration of them could be chosen, necessarily an enumeration wherever there is one, and it would map the properties of a type at the positive world one-to-one into the type, against Cantor's theorem. Modal Well-Ordering would let us choose the least enumeration. Plenitude would give an operation taking each conjunction of $q$ with the property of being identical to $Y$ to $Y$, but at the negative world there are uncountably many $Y$ to be reached, one for each countable order type. For the version with a stack at the negative world, see the section on the stack in the write-up [Rigidity in the recurrent arithmetic model](recurrent-arithmetic-with-a-negative-stack.html#a-stack-at-the-negative-point).

*Write-up: [homogeneous-arithmetic-returns](homogeneous-arithmetic-returns.html). Address: `recurrent-worlds-with-disagreeing-arithmetic-theory-opposite#countable-return`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Finite Weak Rigidity, Finite Inextensibility, □Tame Rigidity, □Rigid Power.

At the positive world weakly rigid and inextensible relations are finite, for the reason just given. At the negative world, a weakly rigid relation has a weakly rigid, and so rigid, return part, and all that happens after leaving is settled by it. Each rigid relation that entails the return part comes from a rigid one that entails the relation itself.

*Write-up: [recurrent-arithmetic-with-a-negative-stack](recurrent-arithmetic-with-a-negative-stack.html). Address: `recurrent-worlds-with-disagreeing-arithmetic-theory-opposite#projected-rigidity`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the universal relation of its type, which is the top element. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Codex via Kodsi, 27–28 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, recurrent two-world arithmetic countermodel and independent mathematical review, 27–28 November 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Recurrent arithmetic with opposite continua, 24 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI) in New R-to-T and API Caller, prompted by Daniel Kodsi, homogeneous arithmetic returns and the negative stack, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/recurrent-worlds-with-disagreeing-arithmetic.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix E, action-model semantics.
- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
