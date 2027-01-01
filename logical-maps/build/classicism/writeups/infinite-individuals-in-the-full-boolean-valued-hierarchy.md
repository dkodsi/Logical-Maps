# Reversing the Continuum Hypothesis at the type of individuals

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Work in the indicated universe. If CH holds, take $A=\operatorname{RO}(\operatorname{Add}(\omega,\omega_2))$. If CH fails, take the Boolean completion of the countable partial functions from $\omega_1$ to the ground reals, ordered by extension. Take $D_e=K$ for an infinite ground ordinal $K$ of cardinality at least $|A^\omega|$. Set $B=\mathbf 2\times A$, and evaluate at the atom $a=(1,0_A)$, so truth means that the first coordinate is $1$. Set $D_t=B$ and $D_{\sigma\tau}=D_\tau^{D_\sigma}$ for each admitted type $\sigma\tau$ with $\tau\ne e$. Use ordinary application and abstraction, Boolean connectives, meets and joins for the quantifiers, and crisp identity at every type. Thus $\Box p$ has value $\top$ if $p=\top$ and $\bot$ otherwise. Interpret all individual constants of Σ by zero and all relational constants by top.

Universe, fixed for this record: the construction is carried out in an arbitrary model of ZFC.

*A member of the group Full Boolean-valued models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possible Infinity (type e).

The group's necessary Axiom of Infinity at $e$ applies since $K$ is infinite. In particular the axiom is possible by reflexivity. The size bound on $K$ makes the CH argument apply at this same type in both forcing cases.

*Write-up: [split-forcing-evaluations-with-finite-proposition-algebras](split-forcing-evaluations-with-finite-proposition-algebras.html). Address: `infinite-individuals-in-the-full-boolean-valued-hierarchy#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### 

The record is built in an arbitrary model $V$ of ZFC, and the algebra is chosen by cases on CH in $V$. Suppose first that CH fails in $V$. Then the forcing is countably closed, and so adds no countable sequence of ground elements and no reals. So a real number structure whose numbers and reals are labelled by fixed entities, with relations that have only the values $\top$ and $\bot$, is rigid and is necessarily a real number structure. There are enough entities for this at type $e$, where the domain $K$ has at least continuum many members, and at every relational type, as in [[boolean-valued-collapse-without-new-reals]]. This gives Analytic Necessitism, and with it Necessity of Analysis. Necessary Countable Boolean Completeness holds by the group's argument necessary-countable-boolean-completeness-no-new-sequences, which uses only that the forcing adds no countable sequences. Now suppose that CH holds in $V$. Then the forcing adds $\aleph_2$ Cohen reals, and the group's arguments new-real-and-rigidity and necessary-countable-boolean-completeness-t-new-real, which use only that a real is added, refute Analytic Necessitism and necessary Countable Boolean Completeness at type $t$. If moreover $V=L$, the sentence that every real is constructible is true at the atom and false throughout $A$, so Necessity of Analysis fails, by the group's argument necessity-of-analysis-constructible.

*Address: `infinite-individuals-in-the-full-boolean-valued-hierarchy#new-reals-depend-on-the-universe`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □ND, □BF.

At any type $\sigma$, the value of $x\ne y$ is $\bot$ or $\top$ and is therefore fixed by $\Box$. For a predicate $X$ on $D_\sigma$, both $\bigwedge_x\Box X(x)$ and $\Box\bigwedge_x X(x)$ are $\top$ if all the $X(x)$ are $\top$, and $\bot$ otherwise. So each universally closed instance of ND and BF has value $\top$, as does its box.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#crisp-identity-and-barcan`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, combining the Boolean calculations in the members, 2026-12-25.*

### Holds Functional Choice.

Projection $\pi$ onto the first coordinate preserves arbitrary meets and joins. If $\forall x^\sigma\,.\,\exists y^\tau\,.\,Uxy$ is true there, each $x$ has a $y$ with $\pi(Uxy)=1$. Choose such a $y=f(x)$ simultaneously in the universe of construction. For $\tau\ne e$, fullness puts $f$ in $D_{\sigma\tau}$, so it selects actual values of the required type and $\pi(\bigwedge_x U(x,f(x)))=1$. This proves Functional Choice at the designated atom alone.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#functional-choice-at-the-atom`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, after the specializations by GPT-6 for Zachary Goodsell and GPT-6 Astra for Daniel Kodsi, 2026-12-25.*

### Holds □Intensional Choice.

Here $\Box p$ is $p=\top$, so $\Box\exists x\, .\,Fx$ says $\bigvee_{x\in D_\sigma}F(x)=1_B$. Well-order $D_\sigma$ and put $G(x):=F(x)\land\neg\bigvee_{y<x}F(y)$. Then $G\le F$ pointwise, the $G(x)$ are pairwise disjoint, and $\bigvee_xG(x)=\bigvee_xF(x)=1_B$. With crisp equality $\exists x\, .\,(Gx\land\forall y\, .\,(Gy\to y=x))$ has value $\bigvee_x(G(x)\land\bigwedge_{y\ne x}\neg G(y))=\bigvee_xG(x)=1_B$, and so does its box. The function domains are full, so $G$ is in the domain. Every closed instance has value $1_B$, so Intensional Choice holds necessarily.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#disjoint-refinement`. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, at Cian Dorr's suggestion, 2026-10-03.*

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Transferred from full-boolean-valued-atom-and-atomless. The argument uses only complete Boolean values, full domains, crisp equality and a ground well-order.

### Holds Modal Well-Ordering, □Transversal Choice.

Give $D_\sigma$ a ground well-order, interpreted by its crisp characteristic function (reflexive for the order, strict for $<$). For any predicate $P$, the values $P(y)\land\neg\bigvee_{z<y}P(z)$ are disjoint with join $\bigvee_y P(y)$, by induction on the initial segments of the order. These are exactly the values of being the least instance of $P$. Hence the order is necessarily a well-order.

For a binary relation $R$ let $b$ be the Boolean value of its being an equivalence relation. Fullness supplies the single predicate $F(y)=\neg\bigvee_{z<y}R(z,y)$. On $b\land R(x,y)$ we have $R(z,y)\leftrightarrow R(x,z)$ for every $z$, by symmetry and transitivity. Thus $b\land R(x,y)\land F(y)$ is the preceding disjoint refinement for $P(y)=b\land R(x,y)$. Its join over $y$ is $b$ by reflexivity. With crisp identity this gives exactly one selected member in each class throughout $b$. The closed implication therefore has value $\top$, as does its box.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#first-in-each-class`. By Claude Fable 5.1 (Anthropic), at Cian Dorr's request, 2026-10-03.*

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Transferred the least-member argument from full-boolean-valued-atom-and-atomless and included the well-order calculation used by the two countably closed members. The calculation works directly below the equivalence value, avoiding any transfer claim for arbitrary box-free formulas with identity between relations.

### Holds Strong Actuality. Fails Atomicity (type t), Mathematical Possibilism.

Each forcing in the family has two incompatible refinements below every condition, obtained by deciding a fresh coordinate in different ways. Hence $A$ is atomless. The true atom $(1,0_A)$ decides every proposition in the crisp Boolean order, giving Strong Actuality, whereas $(0,1_A)$ is nonzero with no atom below it. The interval below $(i,a)$ has one or two elements if $a=0_A$ and infinitely many otherwise.

At the designated atom, full relations on any four propositions present the four-element complete Boolean algebra. It meets the smallness test for Mathematical Possibilism. Indeed, a nonempty subcollection of size $m$ cannot be power-closed, since the subsets of $m-1$ of its elements require $2^{m-1}\ge m$ codes, too many for a strictly smaller subcollection. The empty subcollection cannot exceed the ordinal benchmark. An isomorphism would therefore require a four-element interval, which the calculation excludes.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#intervals-under-propositions`. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Transferred from full-boolean-valued-atom-and-atomless, including its atomicity calculation by OpenAI Codex (GPT-6), prompted by Zachary Goodsell. The argument allows the representing proposition to be top and makes finite smallness explicit.

### Fails Non-contingency of the Continuum Hypothesis.

If CH holds, adding $\aleph_2$ Cohen reals preserves cardinals by the countable chain condition and forces its failure. If CH fails, the countably closed collapse preserves $\omega_1$ and adds no reals, so it forces CH. A subsequent single Cohen real preserves CH by the countable name bound. Here one may take the product since the Cohen poset of finite conditions is unchanged by the collapse.

Fix the carrier $D_\sigma$ in the hypothesis. The box-free tests for real number structures and CH use equality only on carrier elements and use relation variables only by application to tuples of such elements. Projection to the first coordinate gives the ordinary ground interpretation. Projection to $A$ gives the forcing interpretation on the checked carrier. Indeed, for a name of a subset of a ground tuple domain, its membership values on the ground tuples are the second coordinates of a single relation in the full domain. Conversely each such table gives a name. Thus the quantified joins and meets range over all relations needed, including graphs for the cardinal comparisons. This transfer would fail for identity between relations, which is crisp even when their extensions agree only on part of $B$.

Real number structures exist on both sides and are unique up to isomorphism on each. Hence the assertions that all these structures satisfy CH and that all satisfy its negation have values $(1,0_A)$ and $(0,1_A)$ in some order. Both boxes are $\bot$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#ch-reversal`. It requires that At the specified type the same ground carrier has room for a real number structure on a subset in the ground universe and, with Boolean value one, in the forcing extension. Here: Use $D_e=K$. It contains enough ground labels for all sequences of membership values in $A^\omega$. Such sequences include the constant truth values coding each ground real and provide a name for every real in the forcing extension. The ground enumeration evaluated in that extension thus surjects onto its reals. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, adapting ch-contingent by Cian Dorr with Claude Opus 5.5 (Anthropic), after Bacon’s §B.2, 2026-12-25.*

### Holds □Axiom of Infinity (type t).

As $\Box p$ is $p=\top$, it suffices that the Axiom of Infinity at type $t$ has value $\top$. Let $\Phi\in D_{(tt)t}$ send $X\in B^{B}$ to $\bigvee_F\bigwedge_{b\notin F}\neg X(b)$, the join over the finite sets $F\subseteq B$: the value of the claim that $X$ holds of only finitely many propositions. It is in the domain, which holds every function, and so is $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, whose value at $Y$ is $\bigwedge_X(Y(X)\to\Phi(X))$. $W\mathbf 0_t$ has value $\top$, since $\mathbf 0_t(X)=\bigwedge_b\neg X(b)\le\Phi(X)$, taking $F=\varnothing$. And $WY\le W(\operatorname{Suc}_tY)$: $\operatorname{Suc}_tY(X)=\bigvee_y X(y)\land Y(X_y)$, where $X_y$, the value of $\lambda u\, .\,Xu\land u\ne y$, agrees with $X$ except that $X_y(y)=0$, equality being crisp; so $\Phi(X_y)\le\Phi(X)$, each $F$ for $X_y$ giving $F\cup\{y\}$ for $X$. Hence the value of $\operatorname{FiniteCardinality}_t(Z)$ is at most that of $WZ$, and that of $\operatorname{FiniteCardinality}_t(Z)\land Z(\lambda u\, .\,\top)$ is at most $\Phi(\lambda u\, .\,\top)=\bigvee_F\bigwedge_{b\notin F}\bot=\bot$, $B$ being infinite, as $A$ is in every member. So the existential has value $\bot$ and the Axiom value $\top$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-axiom-of-infinity-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Axiom of Infinity (type e).

As for necessary-axiom-of-infinity-t, at type $e$: with $\Phi(X):=\bigvee_F\bigwedge_{n\notin F}\neg X(n)$ for $X\in B^{D_e}$, the Axiom of Infinity at $e$ has value $\top$, since $\Phi(\lambda u\, .\,\top)=\bot$ when $D_e$ is infinite.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-axiom-of-infinity-e`. It requires that There are infinitely many individuals at the evaluation world. Here: $K$ is infinite. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Contingent CH with finite proposition algebras or necessary distinctness, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/infinite-individuals-in-the-full-boolean-valued-hierarchy.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
