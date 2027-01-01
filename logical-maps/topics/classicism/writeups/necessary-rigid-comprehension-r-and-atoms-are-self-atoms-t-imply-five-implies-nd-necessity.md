# □Rigid Comprehension and Atoms are self-atoms (type t) imply that 5-necessities are ND-necessary

It is enough to show that two-hat necessities are ND-necessary. For Rigid Comprehension implies Actuality
([[rigid-comprehension-r-implies-actuality]]), and by Actuality 5-necessities are two-hat necessary
([[actuality-implies-five-implies-two-hat]]). Strong Actuality follows as well
([[actuality-and-two-hat-implies-nd-imply-strong-actuality]]).

Let $u$ be a true atom. It entails every truth ([[true-atoms]]).

**Strategy.** We show that
$$
\Box\Bigl(\Diamond u\to\exists P\, .\,P\land\operatorname{Atom}(P)\land u\le\Diamond P\Bigr).
\tag{1}
$$
This suffices. Let $p$ be two-hat necessary. So some truth $q$ has $\Box(\Diamond_{\ne}q\to p)$, and $u\le q$. Necessarily, if
$\Diamond u$, take $P$ as in (1). Every truth $v$ has $P\le v$, so $u\le\Diamond v$, and $\Diamond(\Diamond v\land u)$. That is
$\Diamond_{\ne}u$. So $\Diamond_{\ne}q$, and $p$. So $\Box(\Diamond u\to p)$, and $p$ is ND-necessary, since $u$ is true.

**Testing pairs.** If $A,B$ are rigid and $\forall x\,y\, .\,Ax\land By\to\Box T(x,y)$, then
$\Box\forall x\,y\, .\,Ax\land By\to T(x,y)$. Apply weak inextensibility of $B$ for each $x$, and then that of $A$. Binary unions of
rigid properties are rigid (as in [[internally-finite-rigid-power]]), and coextensive rigid properties are identical
([[coextensive-weakly-rigid-identical]]).

## Partitions of the propositions

By Rigid Comprehension let $F^{tt}$ be rigid with $\forall x\, .\,Fx$. For all $x,y$, either $x=y$ or $\Box(u\to x\ne y)$, and
either is necessary if true. Testing pairs from $F$,
$$
\Box\forall x\,y\, .\,Fx\land Fy\land x\ne y\to\Box(u\to x\ne y).
\tag{2}
$$

A *partition* is a pair of rigid properties $C,D$ of propositions with $\forall x\, .\,Cx\leftrightarrow\neg Dx$. Let $G$ be a
rigid relation whose instances are exactly the partitions. The atom $u$ entails that $\forall x\, .\,Fx$ and that every partition is an
instance of $G$, since these are true. If $G(C,D)$, then $C\lor D=F$, since these are rigid and coextensive; and $u$ entails that $C$ and $D$ are
disjoint. By weak inextensibility of $G$,
$$
\Box\forall C\,D\, .\,G(C,D)\to\operatorname{Rigid}(C)\land\operatorname{Rigid}(D)\land C\lor D=F\land
\Box\bigl(u\to\neg\exists x\, .\,Cx\land Dx\bigr).
\tag{3}
$$
So necessarily, if $\Diamond u$ and $G(C,D)$, then $C$ and $D$ are disjoint, since a common instance would necessarily be one.

## Some partition separates the truths from the falsehoods in $F$

$$
\Box\Bigl(\Diamond u\to\exists C\,D\, .\,G(C,D)\land\forall x\, .\,Fx\to(Cx\leftrightarrow x)\Bigr).
\tag{4}
$$
*Proof.* Argue under the box, and suppose $\Diamond u$. By □Rigid Comprehension let $C_+$ and $C_-$ be rigid and coextensive with
$\lambda x\, .\,Fx\land x$ and $\lambda x\, .\,Fx\land\neg x$. Then $C_+\lor C_-=F$. If $C_+x$ and $C_-y$, then $x\ne y$, so
$\Box(u\to x\ne y)$ by (2). Testing pairs, $u$ entails that $C_+$ and $C_-$ are disjoint. As $u$ entails $\forall x\, .\,Fx$, it entails
that $C_+,C_-$ is a partition, and so that $G(C_+,C_-)$.

Suppose that no $C,D$ with $G(C,D)$ has $C$ coextensive with $C_+$. For any such $C,D$, by (3) and the disjointness
just noted, some $x$ has $Cx\land C_-x$ or $Dx\land C_+x$. This is necessary if true. So by disjointness given $u$, $\Box(u\to C\ne C_+)$. Weak
inextensibility of $G$ gives $\Box\forall C\,D\, .\,G(C,D)\to(u\to C\ne C_+)$. But it is possible that $u\land G(C_+,C_-)$: a contradiction. $\square$

## The true atom

For a property $C$ put $P_C:=\Diamond u\land\forall x\, .\,Fx\to(Cx\leftrightarrow x)$. Let $C,D$ be a partition. Then
$$
\Box\bigl(P_C\to\operatorname{Atom}(P_C)\land\Box(u\to\Diamond P_C)\bigr).
\tag{5}
$$
This is trivial if $P_C$ is impossible. If it is possible, it is an atom, because it entails $x$ or $\neg x$ for every $x$. We have
$\Box Fx$. If $Cx$, then $\Box Cx$, so $P_C\le x$. If $Dx$, then $\Box Dx$, and necessarily, if $\Diamond u$, then $\neg Cx$, so $P_C\le\neg x$. So $P_C$ is a
self-atom, by the premise that atoms are self-atoms. And $u\le\Diamond P_C$, since $\Diamond P_C$ is true.

By weak inextensibility of $G$, (5) without its outer box holds necessarily of every $C,D$ with $G(C,D)$. With (4) this gives (1): necessarily, if
$\Diamond u$, then the $C$ of (4) makes $P_C$ true. $\square$

It is not claimed that the partition in (4) is one of those that $G$ holds of actually.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Restated in the object language, with references to results
already on the map, by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 25 December 2026.
