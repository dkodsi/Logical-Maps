# Finitude and a pure contingency: two-hat necessity and ND-necessity

Let $Q$ be the conjunction of [[strong-actuality|Strong Actuality]] with the principle that two-hat
necessities are ND-necessary, and put $D:=\neg Q$. We show in C that
$$
\text{Finitude}\land\Box(D\to\Box_{\ne}D)\ \to\ \Box Q .
$$
Everything Entails Its ND-Necessity gives $\Box(D\to\Box_{\ne}D)$ directly. So does No Pure Contingency.
$D$ is a closed pure sentence, so $\Box D$ or $\Box\neg D$. In the first case $\Box\Box D$, and
$\Box D\le\Box_{\ne}D$; in the second the conditional is vacuous.

Finitude implies its own necessitation ([[finitude-r]]) and Actuality, so necessarily there is a true atom
([[true-atoms]]).

**Strategy.** If $D$ is possible, then for each number $n$ it is possible that $D$ is true and some property
of propositions has exactly $n$ instances. That is Potential Infinity at type $t$, which is
incompatible with Finitude.

## 1. What a true atom makes necessary

Let $w$ be a true atom, and put
$$
\operatorname{Good}(x):=(w\le x\lor w\le\neg x)\land(x\to w\le\Diamond x).
$$

* (a) Every proposition $x$ has $\Box\operatorname{Good}(x)$. The first conjunct is true, and necessary by 4. For
  the second, either $\Box\neg x$, or $\Diamond x$ is true, so that $w\le\Diamond x$ and $\Box(w\le\Diamond x)$.
* (b) If $x\ne y$, then $\Box(\Diamond w\to x\ne y)$. For $w\le x\ne y$, and $x=y$ is necessary if true.

**Counting lemma.** Let $n$ be a number, let $A^{tt}$ have $nA$, and let $\Box Rx$ for every $x$ with $Ax$. Then
some $B^{tt}$ has
$$
\Box\bigl(\Diamond w\to nB\land\forall x\, .\,Bx\to Rx\bigr).
$$
*Proof.* By induction on $n$, for all $A$ and $R$. For $\mathbf 0$ take $B=\bot$. For
$\operatorname{Suc}n$, let $Aa$ and $n(A-a)$. By (b) the induction hypothesis applies to $A-a$ and
$\lambda x\, .\,Rx\land(\Diamond w\to x\ne a)$. Let $B$ be the property it gives. Necessarily, if $\Diamond w$,
then $\neg Ba$, so $\operatorname{Suc}n$ holds of $B$ with $a$ added
([[finite-cardinality-arithmetic]]), and $Ra$. $\square$

## 2. If $D$ is true, a proposition that is not good is possible

Suppose $D$, and let $w$ be a true atom. Then
$$
\Diamond\bigl(\Diamond w\land\exists x\, .\,\neg\operatorname{Good}(x)\bigr).
\tag{1}
$$

* *Strong Actuality fails.* Since $w$ is true, it is not a strong atom. So
  $\Diamond\exists q\, .\,\neg(w\le q)\land\neg(w\le\neg q)$. Necessarily, such a $q$ is not good, and
  $\Diamond w$, since otherwise $w\le q$.
* *Some $p$ is two-hat necessary but not ND-necessary.* So some truth $r$ has
  $\Box(\Diamond_{\ne}r\to p)$, and $w\le r$. Since $w$ is true and $\neg\Box_{\ne}p$,
  $\Diamond(\Diamond w\land\neg p)$. Necessarily, if $\Diamond w$ and $\neg p$, then $\neg\Diamond_{\ne}r$, so some
  truth $a$ has $\Box(\Diamond a\to\neg r)$. As $w\le r$, it follows that $w\le\neg\Diamond a$, so
  $w\not\le\Diamond a$, and the truth $a$ is not good.

If moreover $\Box_{\ne}D$, then some truth $g$ has $\Box(\Diamond g\to D)$. As $w\le g$,
$$
\Box(\Diamond w\to D).
\tag{2}
$$

## 3. The induction

Suppose $\Diamond D$. We show by induction on $n$ that
$\Diamond(D\land\exists A^{tt}\, .\,nA)$ for every number $n$. For $\mathbf 0$ use the empty property. For the
step, by 4 and the necessity of numberhood it is enough to show, from Finitude and $\Box(D\to\Box_{\ne}D)$, that if $D$ and $nA$, then
$\Diamond(D\land\exists A'\, .\,\operatorname{Suc}n\,A')$. Let $w$ be a true atom. By (a) and the counting
lemma, some $B$ has $\Box(\Diamond w\to nB\land\forall x\, .\,Bx\to\operatorname{Good}(x))$. By (1) and (2)
it is possible that $D$, $nB$, every instance of $B$ is good, and some $x$ is not good. Then
$\operatorname{Suc}n$ holds of $B$ with $x$ added.

So Potential Infinity holds at type $t$, contrary to Finitude
([[finitude-and-potential-infinity-t-incompatible]]). Hence $\neg\Diamond D$, that is, $\Box Q$. $\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 25 December 2026.
