# Full Boolean-valued model: one atom and an atomless component [built in L]

<p class='cert'>Model — Source: Could the truths of mathematics have been different? (2026); produced by Andrew Bacon (underlying Boolean-valued construction); OpenAI Codex (GPT-6), prompted by Zachary Goodsell, 27 September 2026 (singleton-base specialization and verification of the recorded choice and atomicity claims); recorded by OpenAI Codex (GPT-6), prompted by Zachary Goodsell, 27 September 2026.</p>

## Package

- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ □Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **¬ Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Work in the indicated universe. If CH holds, take $A=\operatorname{RO}(\operatorname{Add}(\omega,\omega_2))$, adding $\aleph_2$ Cohen reals as in Bacon's §B.2. If CH fails, take $A=\operatorname{RO}(\operatorname{Col}(\omega_1,2^{\aleph_0})\times \operatorname{Add}(\omega,1))$, collapsing the ground continuum to $\aleph_1$ by countable partial functions and adding one Cohen real. Take $D_e=\{*\}$. Set $B=\mathbf 2\times A$, and evaluate at the atom $a=(1,0_A)$, so truth means that the first coordinate is $1$. Set $D_t=B$ and $D_{\sigma\tau}=D_\tau^{D_\sigma}$ for each admitted type $\sigma\tau$ with $\tau\ne e$. Use ordinary application and abstraction, Boolean connectives, meets and joins for the quantifiers, and crisp identity at every type. Thus $\Box p$ has value $\top$ if $p=\top$ and $\bot$ otherwise. Every constant of Σ is relational and denotes the top element of its type.

Universe, fixed for this record: the construction is carried out inside Gödel's constructible universe $L$, which ZFC proves to be a model of ZFC + $V=L$. Read in the ambient universe, the result is still a Boolean-valued model of the same kind, with the same values: every element of the algebra lies in $L$, and every clause of the semantics takes the meet or join of a family that lies in $L$ (by induction on formulas), whose meet or join in $L$ is its meet or join outright, since every candidate bound is itself an element of the algebra, hence in $L$. Its domains are full in the sense of $L$, and every argument for the member, being a proof in ZFC about the model's values, holds of it. In particular $L\models\mathrm{CH}$, so an algebra chosen by cases on CH is the one for CH.

*A member of the group Full Boolean-valued models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Countable Boolean Completeness.

*Withdrawn 2026-10-16 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction: Countable Boolean Completeness now measures countability at every type. The argument covers only the instances counting at $e$; at type $t$, where $B$ is infinite and the numerals are the standard ones, it says nothing.*

An effect of the single individual. The type-$e$ numerals are crisply three entities, $\mathbf 0_e$, $\mathbf 1_e$, and the empty cardinality, which is its own successor, so $\operatorname{Ctbl}(X)$ makes $X$ have at most three members internally; a finite subset of a ground set is a ground set, and finite families have joins in the complete pointwise order. So every closed instance has value $1_B$.

*By Claude Fable 5.1 (Anthropic), at Cian Dorr's request, 2026-10-03.*

### Holds Axiom of Infinity (type t).

$B$ is infinite and identity is crisp. The crisp characteristic function of the standard numerals is inductive, so finite cardinality has value $0_B$ off the standard numerals, and the $n$th numeral holds of the universal property of propositions with the value of "$B$ has exactly $n$ elements", $0_B$.

*By Claude Fable 5.1 (Anthropic), at Cian Dorr's request, 2026-10-03.*

### Fails □Boolean Completeness (type t).

For the algebra fixed in the definition. Take a countable maximal antichain $(a_n)$ in $A$, put $w_n:=(0,\neg a_n)$, choose $c_n\in A$, and let $X$ of type $t\to t$ have $\rho X(w_n)=c_n$ and $0$ elsewhere. With $s$ the fuzzy subset of $\omega$ given by the $c_n$, a direct computation gives $\rho[\![\exists y\, .\,\operatorname{GLB}_t(y,X)]\!]=\bigvee_{U\subseteq\omega}[\![s=\check U]\!]$, the value of "$s$ is a ground set". Forcing with $A$ adds a Cohen real; taking the $c_n$ to be its coordinates, $[\![s=\check U]\!]=0_A$ for every $U$, so the closed instance of Boolean Completeness (type $t$) has value exactly $a$: true, and not necessary. For a comparison with forcing that adds no reals, [[boolean-valued-cohen-with-fixed-analysis-universe-constructible]] uses countably closed forcing adding a subset of $\omega_1$. Necessary propositional Boolean Completeness fails there as well, although necessary Countable Boolean Completeness holds.

*By Claude Fable 5.1 (Anthropic), at Cian Dorr's request, 2026-10-03.*

*Revised 2026-10-24 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* The argument used only that forcing with $A$ adds a Cohen real, which the algebras now fixed by cases on CH both do; the text names that property instead of the regular open algebra of the real line.

### Fails □Countable Boolean Completeness.

At $\sigma=\tau=t$, for the property $X$ of type $t\to t$ in the argument for the failure of $\Box$Boolean Completeness (type $t$). The crisp relation pairing $w_n$ with the $n$-th numeral, and nothing else, is in the full domain; the numerals at $t$ are crisply the standard ones (the argument for the Axiom of Infinity (type $t$)), so $\operatorname{Ctbl}_{t,t}(X)$ has value $1_B$. The instance of Countable Boolean Completeness at $X$ in its greatest-lower-bound form then has the value of $\exists y\, .\,\operatorname{GLB}_t(y,X)$, whose $A$-coordinate is $0_A$, so the closed instance is not necessary.

*By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-16.*

### Fails Non-contingency of the Continuum Hypothesis.

At type $t$, the same ground carrier $B$ suffices for real number structures on both sides. In the Cohen case the coordinate tests give $\aleph_2$ labels, and in the collapse case a ground copy of $\omega_1$ suffices in the extension. Apply the group's ch-reversal argument to relations on this carrier, with equality only between its elements.

*Source: Could the truths of mathematics have been different?, Online appendix §B.2, Lemmas B.1–B.4, pp. 7–9. [Paper](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf) Write-up: [full-boolean-valued-atom-and-atomless](full-boolean-valued-atom-and-atomless.html). Address: `full-boolean-valued-atom-and-atomless-universe-constructible#ch-contingent`. By Cian Dorr (the choice of algebra by cases on CH, after Bacon's §B.2), with Claude Opus 5.5 (Anthropic), 2026-10-24.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, from a correction by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 25 October 2026, in Daniel Kodsi's pull request:* The first sentence claimed the transfer for every box-free sentence. That is false: with crisp identity of entities, take $F(*)=\bot$ and $G(*)=(1,0_A)$ at type $et$; coextension has value $(0,1_A)$ and identity $\bot$, so box-free Extensionality has value $\bot$. The transfer is now stated for formulas whose relation variables are only applied to carrier elements, with identity only on those; the real number structure and CH sentences are in that fragment, and the verdict is unchanged.

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* The transfer argument with the corrected restriction is now shared with the two infinite-base cases in the group's ch-reversal argument. This member retains the original carrier and the same verdict.

### Holds Arithmetic Necessitism.

At every type. The numerals are crisp entities, and the crisp characteristic function of the set of numerals at $\sigma$ is in the full domain and inductive with value $\top$, so $\mathbb N_\sigma$ is crisp, with the numerals as its instances. Here $\Box p$ is $p=\top$, so persistence, $\Box\forall n\,.\,\mathbb N_\sigma n\to\Box\mathbb N_\sigma n$, has value $\top$; inextensibility, $\Box\forall X\,.\,(\forall n\,.\,\mathbb N_\sigma n\to\Box Xn)\to\mathbb N_\sigma\le X$, has value $\top$, since for each $X$ both sides of the implication are $\bigwedge_n[\![Xn=\top]\!]$ over the numerals $n$; and distinct numerals are necessarily distinct, identity being crisp. So $\mathbb N_\sigma$ is rigid with necessarily distinct instances, whether or not $\Box I^*_\sigma$ holds.

*By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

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

### Fails Analytic Necessitism.

The atomless algebra $A$ has a countably infinite antichain. Its subjoins put at least continuum many elements in $B$. Thus the numbers and all subsets of the numbers have ground labels in $D_t$. Full domains give their crisp predicates, successor and membership, so a real number structure exists at the designated atom. Its existence has nonzero value, making its possibility $\top$.

If a rigid structure satisfied $\Box\operatorname{Real}_t$ at the atom, every entry of each of its relations would be crisp. Indeed the boxed persistence test gives $u\le\Box u$ for every membership value $u$, and only $\top$ and $\bot$ satisfy that inequality. The number part is a standard copy of $\omega$ in the ground since every ground subset is available for induction. Every real label therefore codes a fixed ground subset of its numbers. On a nonzero condition forcing a new real, transport that real to the number part by the ground enumeration. Its membership values give a predicate in the full domain, yet no ground real label codes the predicate on any nonzero refinement. This contradicts the required value $\top$ of the real number structure assertion.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#new-real-and-rigidity`. It requires that Forcing with $A$ adds a real: some subset of $\omega$ in $V^A$ is not in the universe of the construction. Here: Both forcings add a Cohen real. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-10-24 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* The argument used only that forcing with $A$ adds a real and that $B$ has at least continuum many elements, true of the algebras now fixed by cases on CH; the text says so instead of naming the regular open algebra of the real line.

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. The new real is a set of the structure's numbers with no real for it, where it was a cut with no least upper bound.

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Moved from full-boolean-valued-atom-and-atomless. The ground labels come from subjoins of a countable antichain and the obstruction needs only a nonzero condition adding a real.

### Fails Non-contingency of the Continuum Hypothesis.

If CH holds, adding $\aleph_2$ Cohen reals preserves cardinals by the countable chain condition and forces its failure. If CH fails, the countably closed collapse preserves $\omega_1$ and adds no reals, so it forces CH. A subsequent single Cohen real preserves CH by the countable name bound. Here one may take the product since the Cohen poset of finite conditions is unchanged by the collapse.

Fix the carrier $D_\sigma$ in the hypothesis. The box-free tests for real number structures and CH use equality only on carrier elements and use relation variables only by application to tuples of such elements. Projection to the first coordinate gives the ordinary ground interpretation. Projection to $A$ gives the forcing interpretation on the checked carrier. Indeed, for a name of a subset of a ground tuple domain, its membership values on the ground tuples are the second coordinates of a single relation in the full domain. Conversely each such table gives a name. Thus the quantified joins and meets range over all relations needed, including graphs for the cardinal comparisons. This transfer would fail for identity between relations, which is crisp even when their extensions agree only on part of $B$.

Real number structures exist on both sides and are unique up to isomorphism on each. Hence the assertions that all these structures satisfy CH and that all satisfy its negation have values $(1,0_A)$ and $(0,1_A)$ in some order. Both boxes are $\bot$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#ch-reversal`. It requires that At the specified type the same ground carrier has room for a real number structure on a subset in the ground universe and, with Boolean value one, in the forcing extension. Here: Use $D_t=B$. Completeness and a countably infinite antichain give at least continuum many ground elements. Under CH the algebra has at least $\aleph_2$ distinct coordinate tests and the countable name bound gives forced continuum at most $(\aleph_2)^{\aleph_0}=\aleph_2$. In the collapse case $B$ still contains a copy of the preserved $\omega_1$, now sufficient even after one Cohen real. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, adapting ch-contingent by Cian Dorr with Claude Opus 5.5 (Anthropic), after Bacon’s §B.2, 2026-12-25.*

### Holds □Axiom of Infinity (type t).

As $\Box p$ is $p=\top$, it suffices that the Axiom of Infinity at type $t$ has value $\top$. Let $\Phi\in D_{(tt)t}$ send $X\in B^{B}$ to $\bigvee_F\bigwedge_{b\notin F}\neg X(b)$, the join over the finite sets $F\subseteq B$: the value of the claim that $X$ holds of only finitely many propositions. It is in the domain, which holds every function, and so is $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, whose value at $Y$ is $\bigwedge_X(Y(X)\to\Phi(X))$. $W\mathbf 0_t$ has value $\top$, since $\mathbf 0_t(X)=\bigwedge_b\neg X(b)\le\Phi(X)$, taking $F=\varnothing$. And $WY\le W(\operatorname{Suc}_tY)$: $\operatorname{Suc}_tY(X)=\bigvee_y X(y)\land Y(X_y)$, where $X_y$, the value of $\lambda u\, .\,Xu\land u\ne y$, agrees with $X$ except that $X_y(y)=0$, equality being crisp; so $\Phi(X_y)\le\Phi(X)$, each $F$ for $X_y$ giving $F\cup\{y\}$ for $X$. Hence the value of $\operatorname{FiniteCardinality}_t(Z)$ is at most that of $WZ$, and that of $\operatorname{FiniteCardinality}_t(Z)\land Z(\lambda u\, .\,\top)$ is at most $\Phi(\lambda u\, .\,\top)=\bigvee_F\bigwedge_{b\notin F}\bot=\bot$, $B$ being infinite, as $A$ is in every member. So the existential has value $\bot$ and the Axiom value $\top$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-axiom-of-infinity-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Necessity of Analysis.

At type $t$, for the analytical sentence $\Phi$ saying that every real is constructible: membership of a real in $L$ is $\Sigma^1_2$ (Shoenfield), so $\Phi$ is $\Pi^1_3$, a first-order analytical sentence, the reals of a real number structure standing for the sets of its numbers. Write $\pi,\rho$ for the projections of $B=\mathbf 2\times A$ onto the atom's coordinate and $A$. As in the argument for the contingency of CH, the $\pi$-coordinate of a box-free sentence of the kind used there, whose relation variables are only applied to carrier elements, with identity only between those, is its truth in the full model over $L$ and the $\rho$-coordinate its value in $L^A$, and both have real number structures on subsets of $D_t=B$. $L\models\Phi$, while forcing with $A$ adds a Cohen real over $L$, not constructible, and Shoenfield absoluteness makes the $\Sigma^1_2$ definition of constructibility mean the same in $L^A$; so $\Phi$ has value $0_A$ there. Real number structures being isomorphic within each coordinate, $\forall\mathfrak R\, .\,\operatorname{Real}_t(\mathfrak R)\to\Phi(\mathfrak R)$ has value $(1,0_A)$ and $\forall\mathfrak R\, .\,\operatorname{Real}_t(\mathfrak R)\to\neg\Phi(\mathfrak R)$ has value $(0,1_A)$. As $\Box p$ is $p=\top$, both disjuncts of the instance are $\bot$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessity-of-analysis-constructible`. It requires that Forcing with $A$ adds a real: some subset of $\omega$ in $V^A$ is not in the universe of the construction. Here: Both forcings add a Cohen real. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, from a correction by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, in Daniel Kodsi's pull request:* The transfer is stated for the fragment the argument uses, as in the corrected argument ch-contingent of full-boolean-valued-atom-and-atomless; it does not hold for every box-free sentence. The verdict is unchanged.

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now requires adds-a-real: the argument uses a Cohen real over $L$, and the group's countably closed members add no reals.

### Fails □Countable Boolean Completeness (type t).

Write $\pi,\rho$ for the projections of $B=\mathbf 2\times A$. As $A$ adds a real there are $c_n\in A$ and a nonzero $d_0\in A$ such that no nonzero $d\le d_0$ lies below $c_n$ or $\neg c_n$ for every $n$. Take pairwise disjoint nonzero $a_n\in A$, put $w_n:=(0,a_n)$, and let $X\in D_{tt}$ send $w_n$ to $(0,c_n)$ and everything else to $\bot$. The crisp relation pairing $w_n$ with the $n$-th numeral at $t$ (the numerals at $t$ are crisply the standard ones, pairwise distinct) makes $\operatorname{Ctbl}_{t,t}(X)$ have value $\top$. With $S_q:=\{n:w_n\le q\}$, $q$ is an upper bound of $X$ with value $u(q)=(1,\bigwedge_{n\notin S_q}\neg c_n)$, and $\operatorname{LUB}_t(p,X)$ has value $u(p)\land\bigwedge_{q\not\ge p}\neg u(q)$, $\le$ being crisp. If its $\rho$-value met $d_0$ in a nonzero $d$, then $d\le\neg c_n$ for $n\notin S_p$, and for $m\in S_p$, taking $q:=p\land\neg w_m$, so that $S_q=S_p\setminus\{m\}$, $d\le c_m$: $d$ would decide every $c_n$. So $\rho[\![\exists p\,.\,\operatorname{LUB}_t(p,X)]\!]\land d_0=0_A$, the closed instance at $\sigma=t$ is not $\top$, and as $\Box p$ is $p=\top$ its box fails. In $V[G]$: for a new real $r$, $\{a_n:n\in r\}$ has no supremum in $\check A$, which would make $\{n:a_n\le p\}$ the least ground set containing $r$.

*Write-up: [countable-completeness-in-full-boolean-valued-models](countable-completeness-in-full-boolean-valued-models.html). From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-countable-boolean-completeness-t-new-real`. It requires that Forcing with $A$ adds a real: some subset of $\omega$ in $V^A$ is not in the universe of the construction. Here: Both forcings add a Cohen real. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-12.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation the definition fixes. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Notes

Full verification is in the write-up.

The source uses an infinite individual domain, ZFC + CH, and the algebra adding $\aleph_2$ Cohen reals, to make CH contingent. The record keeps that algebra when CH holds and uses its dual when CH fails, so it requires only ZFC; the singleton individual domain does no harm, the real number structures living at type $t$. For an extensionally full model in ZFC, Relational Choice follows by representing a set-theoretic functional subrelation, and Plenitude then gives Functional Choice. The qualitative-contrast model of Classicism does not meet this fullness condition: its finite-support and symmetry restrictions exclude the needed selector. In the present model, $R(p,q):=(p\land q=\top)\lor(\neg p\land q=\bot)$ has Seriality and Functionality of value $1_B$, but $\exists f\,\forall p\,R(p,f(p))$ has value exactly $a$. The write-up includes the atomless-component calculation and the comparison with the older model. The finite check tests the Boolean calculation, not the infinite construction.

## History

The record's revision log before it was written as arguments.

- **2026-09-27** (OpenAI Codex (GPT-6), prompted by Zachary Goodsell) — Identified Bacon’s earlier Boolean-valued construction at the user’s request, corrected the source attribution, and shortened the description to match the source-based model records. Distinguished the singleton-base specialization and the explicit choice calculation; added the extensional-fullness proof of Relational Choice and comparison with the qualitative-contrast model. Now satisfies: Relational Choice.

## Sources

- **Mathematical Contingency** — Andrew Bacon, Could the truths of mathematics have been different?, draft of 9 October 2025, online appendix §B.2, pp. 7–9 (PDF pp. 41–43), especially the construction on p. 7 and the extensional-fullness observation following Lemma B.3 on p. 9.
- **GPT-6 verification 27 Sep** — OpenAI Codex (GPT-6), prompted by Zachary Goodsell, 27 September 2026. Specialization to a singleton individual domain and an arbitrary complete atomless component; verification of Functional Choice, the failure of Atomicity, and the exact Boolean values of the choice counterinstance. Full proof in the write-up.
- **Classicism** — Andrew Bacon and Cian Dorr, Classicism, draft of 16 May 2023, §§1.1–1.3 and §§2.1–2.3 (background logic, choice decomposition, and definitions); Appendix D, p. 79 (the related qualitative-contrast model).

<p class='cert'>Record: <code>topics/classicism/models/full-boolean-valued-atom-and-atomless.yaml</code></p>

## Paper references

- **Proof: [Could the truths of mathematics have been different?](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf).** Bacon, Andrew (2025). Could the truths of mathematics have been different? Draft dated 9 October 2025, with online appendix; published in Philosophical Review 135(3), 2026, pp. 221–285, as cited by Barton and Goodsell. Locators refer to the draft. The full Boolean-valued construction is in appendix §B.2, pp. 7–9 of the separately paginated appendix (PDF pp. 41–43); Theorem 4.4 and its proof (Appendix C.1) and Lemma C.6 (Appendix C.2) were read directly on 19 October 2026. — Online appendix §B.2, pp. 7–9 (PDF pp. 41–43). Source of the full Boolean-valued construction with a designated atom and an atomless component. This record uses a singleton individual domain, and Bacon's algebra when CH holds and its evident dual when CH fails, so that CH is contingent without assuming CH. The explicit Functional Choice and boxed-choice calculations are supplied in the write-up.
- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §§1.1–1.3 and §§2.1–2.3. Definitions of C and the principles, including Functional Choice as Plenitude plus Relational Choice.
- **Related: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, p. 79, final construction (two copies of N). The recorded qualitative-contrast model satisfies C5 and Plenitude but fails Atomicity. Its additional symmetry condition prevents extensional fullness at the evaluation object and forces both choice principles to fail.
