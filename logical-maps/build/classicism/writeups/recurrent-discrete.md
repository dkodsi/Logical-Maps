# Recurrent arithmetic with shifting arrays

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **5.** Every possible proposition is necessarily possible.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **□Atomicity.** Necessarily, every non-bottom entity of each relational type has an atom below it.
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Strong Actuality.** Necessarily, there is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **¬ □Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

The basic construction, which each member uses or modifies as described below, is this. There are two kinds of world, positive and negative, and each can see the other. $A$ is a set universe; $B$ is another, a set structure in $A$, which denies an arithmetical sentence true in $A$; and $T$ is an elementary copy of $A$, a set structure in $B$ that $B$ regards as countably saturated. The individuals are the natural numbers of $A$ at a positive world and those of $B$ at a negative one, except where another domain is specified. A relation at a negative world consists of an extension there, from $B$, and an entire relation of $T$, its *return part*. The arrow back to a positive world identifies $T$ with $A$ and reads the return part. A relation at a positive world consists of an extension there and enough information to compute its extension at the negative worlds, coded by reals of $B$; its return part there is its own image in $T$. So going to a negative world and back acts as an elementary map of $A$, and saturation makes the interpretation of every term denote. Names are interpreted by zero and by relations true of everything at every world.

$B$ is chosen to disagree with $A$ about the Continuum Hypothesis too. The model is evaluated at a positive world.

A positive relation is an array indexed by the integers of $A$. Each entry is an arbitrary extension together with a code for the extension at the negative world. The integers act by translation, and the entry at $0$ is the actual one. The arrow to the negative world reads the entry at $0$, and the return part is the image of the whole array. A negative relation has just one extension, and the identity is the only loop there.

*A member of the group Recurrent worlds with changing arithmetic, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Axiom of Infinity (type t), □.3, □Intensional Choice. Fails □Relational Choice.

At negative a singleton current choice or one per position of a period combines with a choice in the positive tail. A selector for all extensions of negative reals to return reals would instead code each negative real by a finite determining block. At positive compare events in order of the shifts, or translate back to the starting position. The scalar indicators at successive indices or periods distinguish the numbers.

*Write-up: [array-shift](array-shift.html). Address: `recurrent-discrete#local-choices`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Finite Weak Rigidity, 5.

An infinite weakly rigid extension sends an injective list into a single forecast. The mixed test finds an index outside the original list of numbers. A tester omits that tuple without omitting any original image. The inverse shifts and elementary return give 5.

*Write-up: [recurrent-translations](recurrent-translations.html). Address: `recurrent-discrete#invertible`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds Gallin Extensional Comprehension.

Undo each integer translation on the argument of the chosen extension. Read its elementary image on negative arguments via their tails, which stay fixed under negative shifts.

*Write-up: [recurrent-translations](recurrent-translations.html). Address: `recurrent-discrete#inverse-translation`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Atomicity.

A single occupied entry with one quotient tuple isolates an atom.

*Write-up: [recurrent-translations](recurrent-translations.html). Address: `recurrent-discrete#discrete`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds B for sentences of Σ, □Axiom of Infinity (type e), Well-Ordering. Fails Necessity of Arithmetic, Necessity of Analysis, Non-contingency of the Continuum Hypothesis.

Constant local numerical extensions with empty future readings code the reals. All local sets of tuples of these codes occur by positive fullness or by the mixed test of a local numerical extension and empty return. Conversely restriction to canonical codes gives local sets. Thus arithmetic and continuum disagreement survive. Repeated visits with the same names give Signature B. Arbitrary positive current extensions give well-orders on the quotient.

*Write-up: [array-shift](array-shift.html). From the group *Recurrent worlds with changing arithmetic*, shared argument `recurrent-worlds-with-changing-arithmetic#comparison-on-local-codes`. It requires that The opposite-CH excursion has numerical individuals, unrestricted positive current extensions and the two sets of parameters of the mixed witness lemma. Constant local numerical tables with empty forecast or tail are available at both kinds of site. Here: Use the opposite-CH fold and the two sets of parameters of the array construction. Constant rows respect every shift and period condition. Arbitrary current extensions lift by constant arrays. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Intensional Choice.

In each inhabited forecast use the mixed witness lemma to isolate a single quotient tuple. Choose the codes jointly for the entries of one given property. Choose once per period in the periodic case and repeat the current choice beyond a cutoff in the priority case. The tests for necessity at the positive point inspect exactly these local and forecast readings, including their specified repetitions.

*Write-up: [array-shift](array-shift.html). From the group *Recurrent worlds with changing arithmetic*, shared argument `recurrent-worlds-with-changing-arithmetic#singleton-forecasts`. It requires that The opposite-CH excursion has numerical individuals, unrestricted positive current extensions and the two sets of parameters of the mixed witness lemma. Constant local numerical tables with empty forecast or tail are available at both kinds of site. Here: Use the opposite-CH fold and the two sets of parameters of the array construction. Constant rows respect every shift and period condition. Arbitrary current extensions lift by constant arrays. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Truths are 5-necessary.

Let $X$ be the operator of the condition. We check that, at every arrow $k$, it is N, K and B, as an S5 operator must be. If $k$ is in the class on which $X$ holds just of the true propositions, all three are trivial, since each $X$-claim is evaluated at $k$ alone. Otherwise $X$ holds at $k$ of the propositions true at every invertible arrow out of the target $U$. If $m$ out of $U$ is invertible, $m\circ k$ is not in the class either, since $k=m^{-1}\circ(m\circ k)$ and the class is closed under following by invertible arrows. $X$ holds at $k$ of whatever is necessary, distributes over the conditional, and holds only of truths, identities being invertible. Suppose $X$ does not hold of $q$ at $k$, because $q$ is false at an invertible $n$. For invertible $m$ out of $U$, $n\circ m^{-1}$ is invertible and $q$ is false at $(n\circ m^{-1})\circ m$, so $X$ does not hold of $q$ at $m\circ k$; thus $X$ holds of $\neg Xq$. Now if $r$ is true at $k$, $X$ does not hold of $\neg r$, so it holds of $\neg X\neg r$: this is B. So $X$ is an S5 operator, necessarily. Now let $p$ be true at the identity and false at an invertible arrow. Then $X$ does not hold of $p$ at the identity, so the truth $p$ is not necessary under every S5 operator.

*General argument `arguments/five-necessity-isomorphism`. It requires that Some proposition in the domain at the evaluation object is true at the identity and false at an invertible arrow, and the domain there contains the operator that holds, at each arrow $k$, of the propositions at the target $U$ of $k$ that are true at every invertible arrow out of $U$. (On some class of arrows that is closed under following by invertible arrows and does not contain the identity, it may instead hold just of the true propositions.) Where the model is an ultraproduct or is obtained by compactness, this is asked of the models it is obtained from; in other models that are not literally action models, the invertible arrows are those that act on entities and have an inverse. Here: The integers act invertibly on arrays by translation. The proposition whose entry at $0$ is true and whose other entries are false is false after a translation. The operator at a positive world is the constant array whose entries hold of the propositions with every entry true; at the negative worlds let it hold of the true propositions there, which every entity can do uniformly, and its return part is its own image. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the universal relation of its type, which is the top element. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Strong Actuality.

At any object in question let $a$ be the proposition of the condition, let $h$ be an arrow out of that object and $q$ any proposition in the domain at the target of $h$. The later arrows at which $a$ is true are not separated by $q$: it is true at all of them or false at all of them. So at $h$ (in a model that is not literally an action model, by the condition directly) the proposition $a$ necessarily entails $q$ or necessarily entails $\neg q$. As $h$ and $q$ were arbitrary, $a$ is a true strong atom. So Strong Actuality holds at the target of every arrow out of the evaluation object, and is necessary.

*General argument `arguments/undivided-actual-world`. It requires that At the evaluation object, and at the target $V$ of every arrow out of it, some proposition $a$ in the domain is true, and after no arrow $h$ out of $V$ does a proposition in the domain at the target of $h$ separate two arrows $k,k^{\prime}$ for which $a$ is true at both $k\circ h$ and $k^{\prime}\circ h$. In a model that is not literally an action model, the second clause says that, for every world $h$ seen (sets of worlds that necessity disregards left out) and every proposition $q$ in the domain there, $a$ necessarily entails $q$ or necessarily entails $\neg q$. Here: At a positive world let $a$ be the array whose entry at $0$ is true, with empty extension at the negative world, and whose other entries are empty. The integers act by translation, so after an integer $n$, and after any excursions to the negative world, which return the image of the whole array, $a$ is true again only at the translation by $-n$, and every proposition has one truth value there. At a negative world take the proposition true there, at the entry in question when there is a table, with empty return part; after the loops, which are invertible, it is true only at the inverse loop, and after a return never. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Recurrent arithmetic with invertible translations, 24 December 2026.
- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Recurrent arithmetic with array shifts, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/recurrent-discrete.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
