# Full Boolean-valued model: one atom and the Cohen algebra, with infinitely many individuals [built in L]

<p class='cert'>Model — Source: Misc.; produced by Andrew Bacon (underlying Boolean-valued construction and analytical contingency); GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 25 October 2026 (the Cohen algebra over L, with the additional premises); recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 October 2026.</p>

## Package

- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Non-contingency of the Continuum Hypothesis.** Either necessarily every real number structure satisfies the continuum hypothesis, or necessarily every real number structure falsifies it: that every subproperty of the continuum either injects into the natural numbers or is in bijection with the continuum. One sentence for each type $\sigma$.
- **□ND.** Necessarily, distinct things of any type are necessarily distinct.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **¬ □Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **¬ □Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **¬ Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **¬ Necessity of Analysis.** Every first-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each first-order analytical sentence.
- **¬ □Countable Boolean Completeness (type t).** Necessarily, every countable property of propositions has a least upper bound, with countability relative to a type $\sigma$ as in Countable Boolean Completeness (type t); one instance for each $\sigma$.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Work in the indicated universe. Take $A=\operatorname{RO}(\operatorname{Add}(\omega,1))$, the algebra adding one Cohen real. Take $D_e=\omega$. Set $B=\mathbf 2\times A$, and evaluate at the atom $a=(1,0_A)$, so truth means that the first coordinate is $1$. Set $D_t=B$ and $D_{\sigma\tau}=D_\tau^{D_\sigma}$ for each admitted type $\sigma\tau$ with $\tau\ne e$. Use ordinary application and abstraction, Boolean connectives, meets and joins for the quantifiers, and crisp identity at every type. Thus $\Box p$ has value $\top$ if $p=\top$ and $\bot$ otherwise. Every constant of Σ is relational and denotes the top element of its type.

Universe, fixed for this record: the construction is carried out inside Gödel's constructible universe $L$, which ZFC proves to be a model of ZFC + $V=L$. Read in the ambient universe, the result is still a Boolean-valued model of the same kind, with the same values: every element of the algebra lies in $L$, and every clause of the semantics takes the meet or join of a family that lies in $L$ (by induction on formulas), whose meet or join in $L$ is its meet or join outright, since every candidate bound is itself an element of the algebra, hence in $L$. Its domains are full in the sense of $L$, and every argument for the member, being a proof in ZFC about the model's values, holds of it. In particular $L\models\mathrm{CH}$, so an algebra chosen by cases on CH is the one for CH.

*A member of the group Full Boolean-valued models, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Axiom of Infinity (type e), Axiom of Infinity (type t), Arithmetic Necessitism.

$D_e=\omega$ and $D_t=B$ are infinite with crisp identity. The crisp characteristic function of the standard numerals at a type is inductive, so the numerals are crisply the standard ones, rigid with necessarily distinct instances, and the $n$th holds of a universal property with the value of "the domain has exactly $n$ elements", $0_B$.

*By Andrew Bacon (underlying Boolean-valued construction and analytical contingency); GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 25 October 2026 (the Cohen algebra over L, with the additional premises), 2026-10-28.*

### Fails □Boolean Completeness (type t), □Countable Boolean Completeness.

The arguments of full-boolean-valued-atom-and-atomless for these verdicts use only that forcing with $A$ adds a Cohen real and that $B$ has at least continuum many elements, both true here.

*By Andrew Bacon (underlying Boolean-valued construction and analytical contingency); GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 25 October 2026 (the Cohen algebra over L, with the additional premises), 2026-10-28.*

### Holds Non-contingency of the Continuum Hypothesis.

At every type. Write $\pi,\rho$ for the projections of $B$ onto its coordinates. As in the argument ch-contingent of full-boolean-valued-atom-and-atomless, the real-structure and CH formulas use relations only by application and equality only on carrier elements. Their $\pi$-coordinate gives ground truth and their $\rho$-coordinate gives their value in $V^A$, real number structures being unique up to isomorphism in each. Adding one Cohen real preserves cardinals and the value of $2^{\aleph_0}$, there being $(2^{\aleph_0})^{\aleph_0}=2^{\aleph_0}$ nice names for reals; so CH has the same truth value in $V$ and $V^A$. Hence whichever of $\forall\mathfrak R\, .\,\operatorname{Real}_\sigma(\mathfrak R)\to\operatorname{CH}(\mathfrak R)$ and its counterpart with $\neg\operatorname{CH}$ is true in $V$ has value $\top$, and its box is true.

*Write-up: [full-boolean-valued-atom-and-cohen-real](full-boolean-valued-atom-and-cohen-real.html). Address: `full-boolean-valued-atom-and-cohen-real-universe-constructible#ch-non-contingent`. By Andrew Bacon (underlying Boolean-valued construction and analytical contingency); GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 25 October 2026 (the Cohen algebra over L, with the additional premises), 2026-10-28.*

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

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#new-real-and-rigidity`. It requires that Forcing with $A$ adds a real: some subset of $\omega$ in $V^A$ is not in the universe of the construction. Here: Forcing with $A$ adds a Cohen real. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-10-24 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* The argument used only that forcing with $A$ adds a real and that $B$ has at least continuum many elements, true of the algebras now fixed by cases on CH; the text says so instead of naming the regular open algebra of the real line.

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. The new real is a set of the structure's numbers with no real for it, where it was a cut with no least upper bound.

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Moved from full-boolean-valued-atom-and-atomless. The ground labels come from subjoins of a countable antichain and the obstruction needs only a nonzero condition adding a real.

### Holds □Axiom of Infinity (type t).

As $\Box p$ is $p=\top$, it suffices that the Axiom of Infinity at type $t$ has value $\top$. Let $\Phi\in D_{(tt)t}$ send $X\in B^{B}$ to $\bigvee_F\bigwedge_{b\notin F}\neg X(b)$, the join over the finite sets $F\subseteq B$: the value of the claim that $X$ holds of only finitely many propositions. It is in the domain, which holds every function, and so is $W:=\lambda Y\, .\,\forall X\, .\,YX\to\Phi X$, whose value at $Y$ is $\bigwedge_X(Y(X)\to\Phi(X))$. $W\mathbf 0_t$ has value $\top$, since $\mathbf 0_t(X)=\bigwedge_b\neg X(b)\le\Phi(X)$, taking $F=\varnothing$. And $WY\le W(\operatorname{Suc}_tY)$: $\operatorname{Suc}_tY(X)=\bigvee_y X(y)\land Y(X_y)$, where $X_y$, the value of $\lambda u\, .\,Xu\land u\ne y$, agrees with $X$ except that $X_y(y)=0$, equality being crisp; so $\Phi(X_y)\le\Phi(X)$, each $F$ for $X_y$ giving $F\cup\{y\}$ for $X$. Hence the value of $\operatorname{FiniteCardinality}_t(Z)$ is at most that of $WZ$, and that of $\operatorname{FiniteCardinality}_t(Z)\land Z(\lambda u\, .\,\top)$ is at most $\Phi(\lambda u\, .\,\top)=\bigvee_F\bigwedge_{b\notin F}\bot=\bot$, $B$ being infinite, as $A$ is in every member. So the existential has value $\bot$ and the Axiom value $\top$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-axiom-of-infinity-t`. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Axiom of Infinity (type e).

As for necessary-axiom-of-infinity-t, at type $e$: with $\Phi(X):=\bigvee_F\bigwedge_{n\notin F}\neg X(n)$ for $X\in B^{D_e}$, the Axiom of Infinity at $e$ has value $\top$, since $\Phi(\lambda u\, .\,\top)=\bot$ when $D_e$ is infinite.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-axiom-of-infinity-e`. It requires that There are infinitely many individuals at the evaluation world. Here: $D_e=\omega$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Necessity of Analysis.

At type $t$, for the analytical sentence $\Phi$ saying that every real is constructible: membership of a real in $L$ is $\Sigma^1_2$ (Shoenfield), so $\Phi$ is $\Pi^1_3$, a first-order analytical sentence, the reals of a real number structure standing for the sets of its numbers. Write $\pi,\rho$ for the projections of $B=\mathbf 2\times A$ onto the atom's coordinate and $A$. As in the argument for the contingency of CH, the $\pi$-coordinate of a box-free sentence of the kind used there, whose relation variables are only applied to carrier elements, with identity only between those, is its truth in the full model over $L$ and the $\rho$-coordinate its value in $L^A$, and both have real number structures on subsets of $D_t=B$. $L\models\Phi$, while forcing with $A$ adds a Cohen real over $L$, not constructible, and Shoenfield absoluteness makes the $\Sigma^1_2$ definition of constructibility mean the same in $L^A$; so $\Phi$ has value $0_A$ there. Real number structures being isomorphic within each coordinate, $\forall\mathfrak R\, .\,\operatorname{Real}_t(\mathfrak R)\to\Phi(\mathfrak R)$ has value $(1,0_A)$ and $\forall\mathfrak R\, .\,\operatorname{Real}_t(\mathfrak R)\to\neg\Phi(\mathfrak R)$ has value $(0,1_A)$. As $\Box p$ is $p=\top$, both disjuncts of the instance are $\bot$.

*From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessity-of-analysis-constructible`. It requires that Forcing with $A$ adds a real: some subset of $\omega$ in $V^A$ is not in the universe of the construction. Here: Forcing with $A$ adds a Cohen real. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-25.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, from a correction by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, in Daniel Kodsi's pull request:* The transfer is stated for the fragment the argument uses, as in the corrected argument ch-contingent of full-boolean-valued-atom-and-atomless; it does not hold for every box-free sentence. The verdict is unchanged.

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged.

*Revised 2026-12-01 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now requires adds-a-real: the argument uses a Cohen real over $L$, and the group's countably closed members add no reals.

### Fails □Countable Boolean Completeness (type t).

Write $\pi,\rho$ for the projections of $B=\mathbf 2\times A$. As $A$ adds a real there are $c_n\in A$ and a nonzero $d_0\in A$ such that no nonzero $d\le d_0$ lies below $c_n$ or $\neg c_n$ for every $n$. Take pairwise disjoint nonzero $a_n\in A$, put $w_n:=(0,a_n)$, and let $X\in D_{tt}$ send $w_n$ to $(0,c_n)$ and everything else to $\bot$. The crisp relation pairing $w_n$ with the $n$-th numeral at $t$ (the numerals at $t$ are crisply the standard ones, pairwise distinct) makes $\operatorname{Ctbl}_{t,t}(X)$ have value $\top$. With $S_q:=\{n:w_n\le q\}$, $q$ is an upper bound of $X$ with value $u(q)=(1,\bigwedge_{n\notin S_q}\neg c_n)$, and $\operatorname{LUB}_t(p,X)$ has value $u(p)\land\bigwedge_{q\not\ge p}\neg u(q)$, $\le$ being crisp. If its $\rho$-value met $d_0$ in a nonzero $d$, then $d\le\neg c_n$ for $n\notin S_p$, and for $m\in S_p$, taking $q:=p\land\neg w_m$, so that $S_q=S_p\setminus\{m\}$, $d\le c_m$: $d$ would decide every $c_n$. So $\rho[\![\exists p\,.\,\operatorname{LUB}_t(p,X)]\!]\land d_0=0_A$, the closed instance at $\sigma=t$ is not $\top$, and as $\Box p$ is $p=\top$ its box fails. In $V[G]$: for a new real $r$, $\{a_n:n\in r\}$ has no supremum in $\check A$, which would make $\{n:a_n\le p\}$ the least ground set containing $r$.

*Write-up: [countable-completeness-in-full-boolean-valued-models](countable-completeness-in-full-boolean-valued-models.html). From the group *Full Boolean-valued models*, shared argument `full-boolean-valued#necessary-countable-boolean-completeness-t-new-real`. It requires that Forcing with $A$ adds a real: some subset of $\omega$ in $V^A$ is not in the universe of the construction. Here: Forcing with $A$ adds a Cohen real. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-12.*

### Fails Witnessed Possibility, Separated Structure, Independence (signature Σ), Maximalism (signature Σ).

Let $c\in\Sigma$ have relational type $\tau$, so $c=\top_\tau$ necessarily. Witnessed Possibility fails for the pure formula $x\ne\top_\tau$, witnessed by $\bot_\tau$ but impossible of $c$; Separated Structure fails since $\lambda x\, .\,x$ and $\lambda x\, .\,\top_\tau$ agree on $c$ and differ; Independence (signature Σ) fails since $c$ denotes what the closed pure term $\top_\tau$ denotes; Distinctness Maximalism (signature Σ) fails since $c=\top_\tau$ is a true identity that C(Σ) does not prove.

*General argument `arguments/sigma-top`. It requires that Every constant of Σ is relational, and each denotes the top element of its type. Here: This is the interpretation the definition fixes. By Claude Fable 5.1 (Anthropic), at Cian Dorr’s request, 2026-09-22.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic; it uses nothing about the model.


## Notes

Recorded for the variant built in $L$, generated by the group: there the group's argument necessity-of-analysis-constructible refutes Necessity of Analysis, since one Cohen real over $L$ is not constructible, while CH holds, and so is non-contingent, in both coordinates. So C5, Functional Choice, Intensional and Transversal Choice, both Axioms of Infinity and Non-contingency of CH do not give Necessity of Analysis. Unlike full-boolean-valued-atom-and-atomless, whose algebra is chosen by cases on CH so as to make CH contingent, the algebra here is fixed, and it leaves CH unchanged. Bacon already reports that C5 alone does not give Necessity of Analysis (pp. 22–23, note 55); the contribution of Astra's note is the stronger package, with CH non-contingent. In ZFC alone, whether Necessity of Analysis holds here depends on whether one Cohen real preserves the analytical truths of the ground.

## Sources

- **Mathematical Contingency** — Andrew Bacon, Could the truths of mathematics have been different?, draft of 9 October 2025, pp. 22–23 and note 55; online appendix §B.2, pp. 7–9 (PDF pp. 41–43).
- **Astra via Kodsi 25 Oct** — GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, C5 and Functional Choice do not entail Necessity of Analysis, research note of 25 October 2026, §§2–7 (unpaginated), item 03 of the next-update batch in Daniel Kodsi's pull request #18 of 26 October 2026 (branch classicism-integration-2026-10-26 of github.com/dkodsi/Logical-Maps).

<p class='cert'>Record: <code>topics/classicism/models/full-boolean-valued-atom-and-cohen-real.yaml</code></p>

## Paper references

- **Proof: [Could the truths of mathematics have been different?](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf).** Bacon, Andrew (2025). Could the truths of mathematics have been different? Draft dated 9 October 2025, with online appendix; published in Philosophical Review 135(3), 2026, pp. 221–285, as cited by Barton and Goodsell. Locators refer to the draft. The full Boolean-valued construction is in appendix §B.2, pp. 7–9 of the separately paginated appendix (PDF pp. 41–43); Theorem 4.4 and its proof (Appendix C.1) and Lemma C.6 (Appendix C.2) were read directly on 19 October 2026. — pp. 22–23, note 55; online appendix §B.2, pp. 7–9 (PDF pp. 41–43). The full Boolean-valued construction, and the observation that a nonconstructible real makes an analytical truth contingent.
