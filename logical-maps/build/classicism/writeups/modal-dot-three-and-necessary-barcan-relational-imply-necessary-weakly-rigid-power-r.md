# .3 and □BF (relational types) imply □Tame Rigidity and □Weakly Rigid Power

BF is used at relational types and at $t$. Given BF at $t$, .3 implies □.3
([[barcan-t-and-modal-dot-three-imply-necessary-modal-dot-three]]), so both premises are necessary. It
is therefore enough to derive Tame Rigidity and Rigid Power without a box: the derivations can be
necessitated, and □Tame Rigidity and Rigid Power imply Weakly Rigid Power
([[necessary-tame-rigidity-and-rigid-power-imply-weakly-rigid-power]]).

.3 is used in two equivalent forms. For all propositions $p,q$, the possibilities
$$
\Diamond(\Box p\land\neg q)\quad\text{and}\quad\Diamond(\Box q\land\neg p)\quad\text{are not both true.}
\tag{1}
$$
Taking $\neg d$ for $q$: if some possible proposition entails both $d$ and $\Box p$, then
$$
\Box(\Box\neg d\to p).
\tag{2}
$$
Variables $x,y,z$ stand for tuples. For the empty tuple, "exactly one tuple" and the like are read in the
trivial way.

## 1. Tame Rigidity

Let $F$ be weakly rigid. It is persistent ([[weakly-rigid-persistent]]), so if it is not rigid, then it is
possible that it is not weakly inextensible. Put
$$
\begin{aligned}
r(Y)&:=\forall x\, .\,Fx\to\Box Yx,\\
v(Y,U)&:=(\exists!y\, .\,Uy)\land\exists y\, .\,Fy\land\neg Yy\land\Box Uy,\\
s(Y,U)&:=r(Y)\land\Diamond v(Y,U).
\end{aligned}
$$
It is possible that some $Y$ has $r(Y)\land\Diamond\exists y\, .\,Fy\land\neg Yy$. Necessarily, if $Fy\land\neg Yy$ then
$v(Y,H_y)$, where $H_y$ is the haecceity of $y$. So by □BF it is possible that some $Y$ and $U$ have
$s(Y,U)$. By BF, twice, there are $Y$ and $U$ with $\Diamond s(Y,U)$. Fix them, and write $s$ and $v$.

* $\Box(v\to\Box\neg s)$. Necessarily, if $v$, then some $y$ has $\Box Fy$ and $\Box\Box Uy$. Necessarily, given
  this and $s$, $\Box Yy$ by $r(Y)$, while possibly the one instance of $U$, which is $y$, is not an instance of
  $Y$: a contradiction.
* If $Fx$, then $\Box(v\to Yx)$. We have $\Box(s\to\Box Yx)$ by persistence, and $\Diamond s$, so
  $\Diamond(\Box Yx\land s)$. If also $\Diamond(v\land\neg Yx)$, then $\Diamond(\Box\neg s\land\neg Yx)$, contrary to (1).

So by weak inextensibility of $F$, $\Box\forall x\, .\,Fx\to(v\to Yx)$. But $\Diamond v$, and $v$ says that some instance of $F$ is
not one of $Y$: a contradiction. $\square$

## 2. Rigid Power: the strategy

Let $F$ be rigid, and put $\mathcal R:=\lambda X\, .\,\operatorname{Rigid}(X)\land X\le F$. This is
persistent. We show that it is weakly inextensible. It is then rigid by Tame Rigidity.

Suppose $\forall X\, .\,\mathcal RX\to\Box ZX$ but $\Diamond\exists X\, .\,\mathcal RX\land\neg ZX$. By BF, some $X$ has
$\Diamond s$, where now
$$
s:=\mathcal RX\land\neg ZX .
$$
We find a $Y$ with $\mathcal RY$ and $\Diamond(s\land Y=X)$. As $\Box ZY$, this is a contradiction. In both cases below $Y$
has the form
$$
Y:=\lambda x\, .\,Fx\land\Box(p\to Xx),
$$
which is persistent and entails $F$. To show that $\mathcal RY$ it is enough, by Tame Rigidity, to show that $Y$ is
weakly inextensible. We use:

(3) Let $\Diamond d$, and suppose that whenever $Fx$ and $\Diamond(Yx\land\Diamond d)$, then $Yx$. If
$\forall x\, .\,Yx\to\Box Tx$, then $\Box(\Diamond d\to\forall x\, .\,Yx\to\Box Tx)$.

For if $Fx$, then either $\Box\Box Tx$ or $\Box\neg(Yx\land\Diamond d)$, so $\Box(Yx\land\Diamond d\to\Box Tx)$. Apply
weak inextensibility of $F$.

## 3. First case: some $d$ has $\Diamond(s\land d)$ and $\Diamond(s\land\Box\neg d)$

Let $p:=\Box\neg d$.

*$\Box(p\to Y=X)$.* The possible proposition $s\land d$ entails $d$ and $\Box\mathcal RX$, so $\Box(p\to\mathcal RX)$ by (2).
Necessarily, if $p$, then $\Box p$ and $\Box\mathcal RX$, so necessarily $\Box(p\to Xx)$ iff $\Box Xx$ iff $Xx$, and
$X\le F$. So $X$ and $Y$ are necessarily coextensive.

*The condition of (3).* Let $Fx$ and $\Diamond(Yx\land\Diamond d)$. Then $\Diamond(d\land\Box(p\to Xx))$, so by (2)
$\Box(p\to(p\to Xx))$. So $Yx$.

*$Y$ is weakly inextensible.* Let $\forall x\, .\,Yx\to\Box Tx$. Necessarily, if $s\land d$, then every $x$ with $Xx$ has $Yx$,
because $X$ is persistent and entails $F$, so $\Box Tx$ by (3), and $X\le T$ because $X$ is rigid. So $\Box(p\to X\le T)$ by (2).
Now necessarily, $\Diamond d$ or $p$. In the first case $Y\subseteq T$ by (3), and in the second $Y=X\le T$. So $Y\le T$.

So $\mathcal RY$, and $\Diamond(s\land p)$ gives $\Diamond(s\land Y=X)$, as required.

## 4. Second case: there is no such $d$

So for every $d$,
$$
\Diamond(s\land d)\to\Box(s\to\Diamond d).
\tag{4}
$$
Let $p:=s\lor\Box\neg s$. Here $p$ need not be necessary if true.

*$\Box(p\to X\equiv Y)$.* We have $\Box(\Box\neg s\to\mathcal RX)$ by (2), since $s$ entails $s$ and $\Box\mathcal RX$. So
$\Box(p\to\mathcal RX)$. Necessarily, if $p$, then $Yx$ implies $Xx$ by T, and $Xx$ implies $Fx$ and $\Box Xx$, and so $Yx$.

*The condition of (3), with $s$ for $d$.* Let $Fx$ and $\Diamond(Yx\land\Diamond s)$. Then $\Diamond(s\land Xx)$, and since $s$
entails that $X$ is persistent, $\Diamond(s\land\Box Xx)$. So $\Box(s\to Xx)$: otherwise $\Diamond(s\land\neg Xx)$, and (4) gives
$\Box(s\to\Diamond\neg Xx)$. And $\Box(\Box\neg s\to Xx)$ by (2). So $\Box(p\to Xx)$, and $Yx$.

*$Y$ is weakly inextensible.* Let $\forall x\, .\,Yx\to\Box Tx$. Necessarily, if $s$, then every $x$ with $Xx$ has $Yx$, so
$\Box Tx$ by (3), and $X\le T$ because $X$ is rigid. So $\Box(\Box\neg s\to X\le T)$ by (2). Now necessarily, $\Diamond s$ or
$\Box\neg s$. In the first case $Y\subseteq T$ by (3), and in the second $Y\subseteq X\subseteq T$. So $Y\le T$.

*$\Box(s\to Y=X)$.* Coextensiveness given $s$ is not enough here, since $s$ may be true and $p$ possibly false. Suppose
$\Diamond(s\land Y\ne X)$. Necessarily, if $s$, then $X\le Y$, as $X$ is persistent and entails $F$. So if $s\land Y\ne X$, it is
possible that some $y$ has $Yy\land\neg Xy$. Given that, $\Diamond s$, since otherwise $\Box\neg s$ and $Y\subseteq X$. For a
relation $U$ of the type of $F$ put
$$
v(U):=\Diamond s\land\Box(\exists!z\, .\,Uz)\land\exists y\, .\,\Box Uy\land Yy\land\neg Xy .
$$
Then $v(H_y)$. So $\Diamond(s\land\Diamond\exists U\, .\,v(U))$, and by □BF and BF some $U$ has $\Diamond(s\land\Diamond v(U))$. By (4),
$\Box(s\to\Diamond v(U))$. But necessarily, if $v(U)$, then some $y$ has $\Box Uy$ and $\Box Yy$, and it is possible that $s$. Given
$s$, $Xy$ because $X\equiv Y$, so $\Box Xy$; and $y$ is necessarily the only instance of $U$, so $\Box\neg v(U)$. So
$\Diamond(s\land\Box\neg v(U))$, a contradiction.

So $\mathcal RY$, and $\Diamond s$ gives $\Diamond(s\land Y=X)$, as required. $\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 25 December 2026.
