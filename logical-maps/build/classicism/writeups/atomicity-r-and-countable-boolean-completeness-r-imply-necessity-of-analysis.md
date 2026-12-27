# Necessity of Analysis from Atomicity and joins of haecceities

* Atomicity and Countable Boolean Completeness imply the Necessity of Analysis.
* Atomicity and Boolean Completeness imply the Necessity of Second-Order Analysis.

Bacon's proof of the second uses Atomicity and □Rigid Comprehension. Here the second premise is not
necessitated, and it is only [[weak-rigid-comprehension-r-implies-boolean-completeness-r|a consequence]]
of Rigid Comprehension.

**Strategy.** Fix a type $\sigma$ and put $N=\mathbb N_\sigma$ and $\nu=\nu_\sigma$. Each analytical sentence $A$
has a translation $A^N$ about $N$ and properties of numbers. We show that if an atom $p$ entails
$\exists\mathfrak R\, .\,\operatorname{Real}_\sigma(\mathfrak R)$, then $A^N\to p\le A^N$. The rest is
short. Suppose $A^N$ is true. Then no such atom entails $\neg A^N$, so by Atomicity
$\Box(\exists\mathfrak R\, .\,\operatorname{Real}_\sigma(\mathfrak R)\to A^N)$, and so
$\Box\forall\mathfrak R\, .\,\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R)$ by (1) below. If $A^N$ is
false, the same holds of $\neg A$.

Since $p$ is an atom, $p\le q$ or $p\le\neg q$ for every $q$, and $p\le q$ if $\Diamond(p\land q)$.
We use this throughout.

## The translation

Read the number quantifiers of $A$ as quantifiers over $N$, with $0$, successor, sum and product as in
the [[arithmetic|Background]]. Read the real quantifiers as quantifiers over all properties $X^{\nu t}$,
membership as $Xn$, and identity of reals as agreement on $N$, written $X\equiv_N Y$. For second-order
sentences, read the relation quantifiers as quantifiers over relations of the corresponding types that
are *invariant*: whether $R$ holds of a tuple of numbers and properties is unchanged when a property is
replaced by one that agrees with it on $N$. Then every translated formula is invariant in its real
variables. This is a theorem, by induction on formulas. In C,
$$
\operatorname{Real}_\sigma(\mathfrak R)\to(A(\mathfrak R)\leftrightarrow A^N).
\tag{1}
$$
For the numbers of $\mathfrak R$ have an injection into themselves that omits zero, so the Axiom of
Infinity holds at $\sigma$ ([[finite-subrelations-and-minimal-instances]]), and $N$ with
$\mathbf 0_\sigma$ and $\operatorname{Suc}_\sigma$ satisfies the Peano conditions
([[potential-infinity-forms]]). The argument of [[real-structures-isomorphic]] then matches the numbers of
$\mathfrak R$ with $N$, and each real of $\mathfrak R$ with the properties that hold of just the
numbers matched with its members.

## Numbers

Let $p$ be an atom that entails $\exists\mathfrak R\, .\,\operatorname{Real}_\sigma(\mathfrak R)$. So $p$
entails the Axiom of Infinity at $\sigma$, which is therefore possible, and Potential Infinity
and $I^*_\sigma$ hold ([[potential-infinity-forms]]). Let $m,n$ range over numbers.

* (a) If $m\ne n$ then $p\le m\ne n$. Otherwise $p\le m=n$. Given the Axiom of Infinity every number holds
  of some property, so $\Diamond\exists X\, .\,mX\land nX$, and $m=n$ by
  [[numbers-with-a-common-instance]].
* (b) Sum and product, if true of given numbers, are necessarily so (Lemma 3 of
  [the C5 proof](c5-implies-necessity-of-arithmetic.html)). If $k$ is not the sum of $m$ and $n$, let $k'$ be
  the sum. Then $p$ entails that $k'$ is the sum, that sums are unique and, by (a), that $k\ne k'$. So
  $p$ entails that $k$ is not the sum. The same goes for products.
* (c) If $p\le\exists n\in N\, .\,\varphi(n)$, then $p\le\varphi(n)$ for some number $n$. Otherwise
  $\Box(p\to\neg\varphi(n))$ for each number $n$. The numbers are weakly inextensible
  ([[weakly-inextensible-numbers]]), so $\Box\forall n\in N\, .\,p\to\neg\varphi(n)$, which is impossible.

## Reals

For a property $X$ of numbers let $\hat X$ be the least upper bound of the haecceities of the numbers
that have $X$. It exists by Countable Boolean Completeness. Least upper bounds are unique, so
$\hat X$ is definable from $X$, and $\hat X=\hat Y$ if $X\equiv_N Y$.

* (d) If $Xn$ then $p\le\hat Xn$, and if $\neg Xn$ then $p\le\neg\hat Xn$, for every number $n$. The first
  holds because $\hat X$ is an upper bound. For the second, $\lambda m\, .\,p\to m\ne n$ is an upper bound by (a),
  so $\hat X$ entails it, and $\Box(\hat Xn\to\neg p)$.
* (e) Let $\varphi(X)$ be a formula that $p$ entails to be invariant in $X$. If
  $p\le\exists X\, .\,\varphi(X)$, then $p\le\varphi(\hat S)$ for some property $S$ of numbers.

*Proof of (e).* Here Atomicity is used at the type of properties of properties of numbers. The property
$\lambda X\, .\,p\land\varphi(X)$ is not $\bot$. Let $W$ be an atom that entails it. The proposition
$\exists W$ is possible and entails $p$, so it is $p$. Put
$$
S:=\lambda n\, .\,\Diamond\exists X\, .\,WX\land Xn .
$$
For each number $n$, the atom $W$ entails $\lambda X\, .\,Xn$ or its negation, the first just in case $Sn$.
So by (d), $p$ entails $\forall X\, .\,WX\to(Xn\leftrightarrow\hat Sn)$. By (c), $p$ entails
$\forall n\in N\,\forall X\, .\,WX\to(Xn\leftrightarrow\hat Sn)$. Since $p\le\exists W$, $p$ entails that some
$X$ has $\varphi(X)$ and $X\equiv_N\hat S$, and hence $\varphi(\hat S)$. $\square$

## The induction for first-order sentences

For every translated first-order formula $\varphi$, numbers $\bar n$ and properties $\bar X$,
$$
\varphi(\bar n,\bar X)\ \leftrightarrow\ p\le\varphi(\bar n,\hat{\bar X}).
\tag{2}
$$
*Atomic formulas.* These are (a), (b) and (d). For $X\equiv_N Y$: if it is true, then $\hat X=\hat Y$, and if it
is false, (d) at a number on which they differ shows that $p\le\neg(\hat X\equiv_N\hat Y)$. *Boolean
operations.* These go through because $p$ is an atom. *Quantifiers.* A number that is a witness is
necessarily a number, and a property $X$ that is a witness gives the witness $\hat X$. Conversely, (c) and
(e) turn an existential that $p$ entails into an instance that $p$ entails.

For a sentence, (2) says that $A^N\leftrightarrow p\le A^N$, which is what we needed.

## Relation variables

Let $u,v$ range over tuples of numbers and properties, of the sorts of a given relation variable. Write
$u\equiv v$ when their numbers are identical and their properties agree on $N$, and $\hat u$ for $u$ with
each property $X$ replaced by $\hat X$. For an invariant $R$ let $J_R$ be the least upper bound of the
haecceities of the tuples $\hat v$ with $Rv$. It exists by Boolean Completeness. Put
$$
\hat R:=\lambda u\, .\,\exists v\, .\,v\equiv u\land J_Rv ,
$$
which is necessarily invariant.

* (d′) If $Ru$ then $p\le\hat R\hat u$, and if $\neg Ru$ then $p\le\neg\hat R\hat u$. The first is immediate.
  For the second, if $Rv$ then $v\not\equiv u$, as $R$ is invariant, so
  $p\le\hat v\not\equiv\hat u$ by (a) and (d). So $\lambda v\, .\,p\to v\not\equiv\hat u$ is an upper bound
  of the haecceities, and $J_R$ entails it.
* (e′) Let $\varphi(Q)$ be a formula that depends only on which tuples of the right sorts $Q$ holds of. If
  $p$ entails that some invariant $Q$ has $\varphi(Q)$, then $p\le\varphi(\hat R)$ for some invariant
  $R$.

*Proof of (e′).* Let $W$ be an atom that entails
$\lambda Q\, .\,p\land Q\text{ is invariant}\land\varphi(Q)$. As before, $\exists W$ is $p$. Put
$$
R:=\lambda u\, .\,\exists a\, .\,a=\hat u\land\Diamond\exists Q\, .\,WQ\land Qa .
$$
$R$ is invariant, since $\hat u=\hat v$ if $u\equiv v$. For each $u$, $W$ entails
$\lambda Q\, .\,Q\hat u$ or its negation, so by (d′) $p$ entails
$\forall Q\, .\,WQ\to(Q\hat u\leftrightarrow\hat R\hat u)$. Now suppose that $p$ does not entail that every
$Q$ with $WQ$ agrees with $\hat R$ on all tuples of the right sorts. Then $p$ entails that some tuple $v$ and some
$Q$ with $WQ$ have $\neg(Qv\leftrightarrow\hat Rv)$. This condition on $v$ is invariant, given $p$. So (c) and (e),
applied to one coordinate at a time, give a $u$ such that $p$ entails that some $Q$ with $WQ$ has
$\neg(Q\hat u\leftrightarrow\hat R\hat u)$, a contradiction. So $p$ entails that some $Q$ with
$\varphi(Q)$ agrees with $\hat R$, and hence $\varphi(\hat R)$. $\square$

With (d′) for atomic formulas and (e′) for quantifiers, the induction for (2) extends to second-order
sentences. $\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 25 December 2026.

## Paper references

- **Background: [Could the truths of mathematics have been different?](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf).** Bacon, Andrew (2025). Could the truths of mathematics have been different? Draft dated 9 October 2025, with online appendix; published in Philosophical Review 135(3), 2026, pp. 221–285, as cited by Barton and Goodsell. Locators refer to the draft. The full Boolean-valued construction is in appendix §B.2, pp. 7–9 of the separately paginated appendix (PDF pp. 41–43); Theorem 4.4 and its proof (Appendix C.1) and Lemma C.6 (Appendix C.2) were read directly on 19 October 2026.. The comparison with Atomicity and necessary Rigid Comprehension. The present argument uses local assumptions.
