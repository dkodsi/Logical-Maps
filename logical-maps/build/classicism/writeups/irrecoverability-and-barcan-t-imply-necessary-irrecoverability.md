# Irrecoverability and the loss of a truth

Write
$$
G(p):=\forall q\, .\,q\to\Box\bigl(\neg p\to\Box(p\to\Diamond q)\bigr),\qquad
J(p):=p\land G(p),\qquad L(p):=p\land\Box\neg J(p).
$$
So $L(p)$ says that $p$ is true but could not be true in the way [[irrecoverability|Irrecoverability]] asks for.
Irrecoverability says that no $p$ has $L(p)$. To refute $G(p)$ it is enough to find a truth $q$ with
$\Diamond(\neg p\land\Diamond(p\land\Box\neg q))$. By 4, $L(p)\to\Box(p\to L(p))$.

## Which truths can be lost?

**Lemma.** Irrecoverability is equivalent in C to
$$
\forall p\,\forall q\, .\,q\to\Box(L(p)\to\Diamond q). \tag{1}
$$

*Proof.* Assume Irrecoverability, and suppose that $q$ is true and $\Diamond v$, where $v:=L(p)\land\Box\neg q$. Consider the
truth
$$
r:=(q\land\Diamond v)\lor v .
$$
We show that $\Box(r\to\neg G(r))$, that is, $L(r)$, which contradicts Irrecoverability. Note first that
$\Box(v\to\Box(r\leftrightarrow p))$, since $\Box\neg J(p)$ and $\Box\neg q$ are necessary if true. Necessarily, suppose $r$.

* If $v$, then $\neg G(p)$, because $L(p)$. Since $\Box(r\leftrightarrow p)$, $\neg G(r)$.
* If $q\land\Diamond v$, it is possible that $v$. Given $v$, $\neg G(p)$, so $\Diamond(\neg p\land\Diamond p)$; and
  $\Box(r\leftrightarrow p)$ and $\Box\neg q$. So $\Diamond(\neg r\land\Diamond(r\land\Box\neg q))$. Hence the truth $q$ refutes $G(r)$.

Conversely, assume (1) and suppose $L(p)$. Then $\neg G(p)$, so some truth $q$ has $\Diamond(\neg p\land\Diamond(p\land\Box\neg q))$.
Since $\Box(p\to L(p))$, $\Diamond(L(p)\land\Box\neg q)$, contrary to (1). $\square$

## BF (type t) and Irrecoverability imply □Irrecoverability

Suppose that Irrecoverability is possibly false. Then
$$
\Diamond\exists p\,\exists q\, .\,L(p)\land q\land\Diamond\bigl(\neg p\land\Diamond(p\land\Box\neg q)\bigr).
$$
By two applications of [[barcan-t|BF at type t]] in its dual form, some $p$ and $q$ are such that this could be true of
them. So $\Diamond q$. Moreover $\Diamond(L(p)\land\Box\neg q)$, as in the last step of the lemma. But (1), for the truth
$\Diamond q$, gives $\Box(L(p)\to\Diamond\Diamond q)$, a contradiction. $\square$

BF is used only as a truth, not as a necessary one.

## An intermediate conclusion for ND-necessity

Put
$$
\Theta:=\forall p\, .\,\Box\neg L(p).
$$
This is weaker than □Irrecoverability, $\Box\forall p\, .\,\neg L(p)$, which also concerns propositions that there could be. Write
$N=\Box_{\ne}$ and $D=\Diamond_{\ne}$. Then
$$
\Theta\to\forall a\, .\,\Box(a\to NDa). \tag{2}
$$

*Proof.* Given $a$, put $h:=a\land\neg NDa$ and $u:=\neg Da\land\Diamond h$. Expanding $\neg NDa$, if $h$ is true then every truth $q$ has
$\Diamond(\Diamond q\land\neg Da)$; taking $h$ for $q$, $\Box(h\to\Diamond u)$.

Also $\Box(u\to\neg G(u))$. Necessarily, suppose $u$. Then $N\neg a$, so some truth $q$ has $\Box(\Diamond q\to\neg a)$, and so
$\Box(a\to\Box\neg q)$. It is possible that $h$. Given $h$, $a$ is true, so $\Box\neg q$; and $Da$ by T for $N$, so $\neg u$; and
$\Diamond u$. So $\Diamond(\neg u\land\Diamond(u\land\Box\neg q))$, and $q$ refutes $G(u)$.

So $\Box(u\to L(u))$. By $\Theta$, $\Box\neg u$, and so $\Box\neg h$. $\square$

The unboxed law $\forall a\, .\,a\to NDa$ is equivalent to [[two-hat-implies-nd-necessity]]. If $a$ is true, it witnesses that $Da$ is
two-hat necessary. Conversely, if $a$ is true and $\Box(Da\to b)$, then $NDa$ gives $Nb$.

[[necessary-irrecoverability|□Irrecoverability]] implies $\Box\Theta$, by 4. So by (2) it implies that $N$ is necessarily B. Since
$N$ is necessarily N and K, it is then an S5 operator ([[varieties]]), and necessarily $\Box_5b\to Nb$ for every $b$.

Two other results obtain $\Theta$ from Irrecoverability, using
[[witnessing-excludes-the-second-hat-gap|Witnessed Possibility]] and
[[irrecoverability-excludes-recurrent-splitting|a true strong atom]].

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; common proof using (1) and (2), 25 December 2026.
Restated in the object language by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 26 December 2026.
