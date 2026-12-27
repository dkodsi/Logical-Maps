# Necessity of analysis from Boolean joins and Rigid Power

We prove two implications in C.

* □Countable Boolean Completeness and Rigid Power imply the Necessity of Analysis.
* □Boolean Completeness and Rigid Power imply the Necessity of Second-Order Analysis.

Rigid Power is not necessitated. The proof adapts the
[argument with □Rigid Comprehension](necessary-rigid-comprehension-and-rigid-power-imply-necessity-of-second-order-analysis.html)
of GPT-6.3 Astra (OpenAI), prompted by Andrew Bacon, 18 December 2026, which extends Cian Dorr's argument using
Neil Barton and Zachary Goodsell. The new step is Section 1, where two least upper bounds do the work of rigid
representatives.

Throughout, $H$ is a proposition with $\Box(\neg H\to\Box\neg H)$.

## 1. Two joins

Call a property $D$ with an instance $d$ *good* if it is rigid and
$$
\begin{aligned}
&\Box(\neg H\to\forall x\, .\,Dx\to x=d),\\
&\Box\bigl(H\to\forall x\,y\, .\,Dx\land Dy\land x\ne y\to\Box(H\to x\ne y)\bigr).
\end{aligned}
\tag{1}
$$
A good $D$ is necessarily good, by 4.

**Lemma 1.** Let $D$, with $d$, be good, and suppose $H$. Let $S$ and $T$ partition the instances of $D$ other than $d$, and
suppose that the haecceities of the instances of $S$ have a least upper bound, and so do those of $T$. Then some
rigid $P\le D$ holds of just $d$ and the instances of $S$.

*Proof.* Let $P$ be the disjunction of the least upper bound for $S$ with the haecceity of $d$, and $Q$ that of the least upper bound
for $T$ with the haecceity of $d$. So $P$ is the least upper bound of the haecceities of $d$ and the instances of $S$, and similarly $Q$.

* $P,Q\le D$, since $D$ is persistent, and hence an upper bound.
* $P$ is persistent. If $x$ is $d$ or $Sx$, then $\Box Px$, so $\Box\Box Px$. So $\lambda x\, .\,\Box Px$ is an upper bound, and $P$
  entails it. The same goes for $Q$.
* If $Sx$, then $\Box(H\to\neg Qx)$. For $\lambda y\, .\,H\to y\ne x$ is an upper bound of the haecceities of $d$ and the instances of
  $T$, by (1). Likewise, if $Tx$ then $\Box(H\to\neg Px)$. So $P$ holds of just $d$ and the instances of $S$.
* $\Box\forall x\, .\,Dx\to(Px\lor Qx)\land(Px\land Qx\to x=d)$. By weak inextensibility of $D$ it is enough that each $x$ with
  $Dx$ necessarily has the condition on the right. The first conjunct is necessary, as $P$ and $Q$ are persistent. The second is necessary given $H$ by the
  last point, and given $\neg H$ by (1).
* $P$ is inextensible. What has been shown is necessary, so it is enough to derive the weak inextensibility of $P$ from it.
  Suppose $\forall x\, .\,Px\to\Box Zx$. Each $x$ with $Dx$ has $\Box(Qx\lor Zx)$, because $Px$ or $\Box Qx$. So
  $D\le\lambda x\, .\,Qx\lor Zx$. Necessarily, if $Px$, then $Qx$ or $Zx$, and if $Qx$ then $x=d$; and $\Box Zd$ because $Pd$. So
  $P\le Z$. $\square$

## 2. A property of representatives

Let $D$, with $d$, be good, and put
$$
D^+:=\lambda X\, .\,\operatorname{Rigid}(X)\land X\le D\land Xd,\qquad d^+:=\lambda y\, .\,y=d .
$$

**Lemma 2.** Rigid Power implies that $D^+$, with $d^+$, is good. Moreover, necessarily, if $H$, $D^+X$ and $Dx$, then
$Xx\to\Box Xx$ and $\neg Xx\to\Box(H\to\neg Xx)$.

*Proof.* $D^+$ is the direct image of the rigid power of $D$ under $X\mapsto X\lor d^+$, because a binary union of rigid properties is
rigid, so it is rigid ([[rigid-direct-image]]). Necessarily, if $\neg H$ and $D^+X$, then $\Box\neg H$, so necessarily $d$ is the only
instance of $X$, and $X=d^+$.

Now argue under the box, and suppose $H$, $D^+X$, $Dx$ and $\neg Xx$. Each $y$ with $Xy$ is an instance of $D$ other than $x$, so
$\Box(H\to y\ne x)$. By weak inextensibility of $X$, $\Box(H\to\neg Xx)$. Finally let $D^+X$, $D^+Y$ and $X\ne Y$. Then $X$ and $Y$ are not
coextensive ([[coextensive-weakly-rigid-identical]]). Say $Xx$ and $\neg Yx$. Then $\Box Xx$ and $\Box(H\to\neg Yx)$, so
$\Box(H\to X\ne Y)$. $\square$

So necessarily, if $H$ and the least upper bounds in Lemma 1 exist, then for every property $S$ exactly one $X$ with $D^+X$ holds of
just those instances of $D$ other than $d$ that have $S$. If none do, $X$ is $d^+$.

## 3. Numbers and reals

Fix a type $\sigma$. Put $\nu=\nu_\sigma$ and $N=\mathbb N_\sigma$, and let $H:=\Diamond\operatorname{AxInf}_\sigma$. By 4,
$\Box(\neg H\to\Box\neg H)$. $N$ is persistent, and □Countable Boolean Completeness makes it necessarily weakly inextensible
([[weakly-inextensible-numbers]]), so it is rigid. And $\Box(H\to I^*_\sigma)$ ([[potential-infinity-forms]]), so necessarily, given
$H$, the numbers satisfy the Peano conditions. Define
$$
d:=\bot_{(\sigma t)t},\qquad L_n:=\lambda F^{\sigma t}\, .\,H\land nF,\qquad
D:=\lambda x^\nu\, .\,x=d\lor\exists n\, .\,Nn\land x=L_n .
$$

*$D$, with $d$, is good.* It is rigid, by [[rigid-direct-image]] and binary union with a haecceity. Necessarily, if $\neg H$ then
$\Box\neg H$, so $L_n=d$. Necessarily, for numbers $m,n$: if $\Diamond(H\land L_m=L_n)$, then it is possible that
$\operatorname{AxInf}_\sigma$, $H$ and $L_m=L_n$. Given that, every number holds of some property ([[potential-infinity-forms]]), so
$m$ and $n$ have a common instance. So $m=n$ ([[numbers-with-a-common-instance]]). For the same reason $\Box(H\to L_n\ne d)$. This gives (1), and also that
necessarily, given $H$, different numbers $n$ have different $L_n$, none of them $d$.

Put $R:=D^+$. By Lemma 2 and Rigid Power it is good. Necessarily, given $H$, the haecceities of the instances of $D$ other than $d$ are in
one-one correspondence with the numbers, so any property of them is countable relative to $\sigma$, and the least upper bounds in Lemma 1 exist by □Countable
Boolean Completeness. So necessarily, given $H$, for every property of numbers there is exactly one $X$ with $RX$ such that $X(L_n)$ for just
the numbers $n$ with the property.

## 4. First-order analysis

Real number structures at $\sigma$ imply the Axiom of Infinity at $\sigma$, since their numbers have an injection into themselves that omits
zero ([[finite-subrelations-and-minimal-instances]]). So if $H$ is false, there could not be one, and there is nothing to prove. Suppose $H$.

Translate first-order analytical sentences by reading the numbers as $N$, the reals as $R$, membership as $X(L_n)$, and sum and product as in the
[[arithmetic|Background]]. For every formula $\varphi$ of this translation, with values for its variables from $N$ and $R$,
$$
\varphi\to\Box(H\to\varphi)\qquad\text{and}\qquad\neg\varphi\to\Box(H\to\neg\varphi).
\tag{2}
$$
This is shown by induction, as in Sections 2 and 3 of the
[proof with □Rigid Comprehension](necessary-rigid-comprehension-and-rigid-power-imply-necessity-of-second-order-analysis.html).

* *Identity and membership.* These are (1) for $D$ and $R$, and Lemma 2.
* *Sum and product.* If true of given numbers they are necessarily so (Lemma 3 of [the C5 proof](c5-implies-necessity-of-arithmetic.html)).
  Given $H$, sums and products exist and are unique by the Peano conditions. So a false sum statement is necessarily false given $H$,
  because the correct value necessarily is one, and given $H$ is different from the value stated.
* *Quantifiers.* If $\varphi(x)$ is true of every $x$ in $N$, or in $R$, then $\Box(H\to\varphi(x))$ for each of them, and weak
  inextensibility gives $\Box\forall x\, .\,Nx\to(H\to\varphi(x))$, or the same with $R$. A counterexample necessarily remains in $N$, or in $R$, and
  necessarily remains a counterexample given $H$.

Necessarily, if $\operatorname{Real}_\sigma(\mathfrak R)$, then $H$, and $A(\mathfrak R)$ is equivalent to the translation of $A$: the
least relation that matches zeros and successors is a bijection between the numbers of $\mathfrak R$ and $N$, and reals with
corresponding members are matched one to one, by fullness and extensionality on one side and by Section 3 on the other (compare [[real-structures-isomorphic]]). With (2) for
sentences, this gives the Necessity of Analysis. $\square$

## 5. Second-order analysis

Assume □Boolean Completeness. Apply Section 2 again, to $R$ with $d^+$, which represents the empty set. Lemma 2 needs Rigid Power only for
$R$, and the least upper bounds in Lemma 1 exist by □Boolean Completeness. So $R^+$ is good, and necessarily, given $H$, for every property of the nonempty
reals exactly one $X$ with $R^+X$ holds of just $d^+$ and the reals with that property.

For each finite sequence of the two sorts, code tuples by nonempty reals, one to one and by a first-order analytical formula: replace a number by the real with it as
only member, interleave the finitely many reals using sum and product, and insert a leading one. Code the empty tuple by the real whose only
member is $0$. So necessarily, given $H$, every relation on tuples of the given sorts is represented by an instance of $R^+$, namely the one that holds of the
codes of its tuples, and every instance of $R^+$ represents one.

A relation variable occurs in an analytical sentence only applied to such tuples. So quantifiers over $R^+$ can represent the relation quantifiers, and the
induction for (2) extends to them, $R^+$ being good. The comparison with $\mathfrak R$ extends too, since relations can be carried along the two bijections by
abstraction. This gives the Necessity of Second-Order Analysis. $\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 25 December 2026.

## Paper references

- **Background: [Could the truths of mathematics have been different?](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf).** Bacon, Andrew (2025). Could the truths of mathematics have been different? Draft dated 9 October 2025, with online appendix; published in Philosophical Review 135(3), 2026, pp. 221–285, as cited by Barton and Goodsell. Locators refer to the draft. The full Boolean-valued construction is in appendix §B.2, pp. 7–9 of the separately paginated appendix (PDF pp. 41–43); Theorem 4.4 and its proof (Appendix C.1) and Lemma C.6 (Appendix C.2) were read directly on 19 October 2026. — Appendix C.2, Theorem C.2, Lemmas C.3–C.7. Restricting the points where distinctness must persist.
- **Background: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — §§5.6–5.9, Theorems 3–7. The representation of reals by rigid properties and the induction on analytical formulas.
