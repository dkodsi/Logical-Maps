# Finitude and strong propositional atoms imply necessary Irrecoverability

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Only the local finitude of the domain of propositions and the local assumption that
every propositional atom is strong are needed. We prove the stronger conclusion

$$
\Box\forall p\,\bigl(p\to\Diamond(p\land
    \forall q\,(q\to\Box(p\to\Diamond q)))\bigr).
$$

## A finite cover

Write $D(w)=\forall z\,(w\le z\lor w\le\neg z)$, with variables of type $t$.
Every nonzero proposition has an atom below it. Indeed the nonzero propositions
below it form a nonempty finite property, so there is a minimal one under entailment.
By the background lemma on internally finite rigid power take a rigid $A^{tt}$
currently coextensive with the atoms together with bottom. In particular $A$ is
necessarily finite. As in [the stable cover lemma](strong-atomicity-and-rigid-comprehension-imply-necessary-strong-atomicity.html),
we have

$$
\Box\forall w\,(Aw\to D(w)),\qquad
\Box\exists w\,(Aw\land w).
$$

For the first claim each current member of $A$ necessarily satisfies $D$ by
the hypothesis on atoms or by being bottom. Apply weak inextensibility.
For the second, each current atom $w$ necessarily belongs to $A$ by persistence
and so entails $U=\exists w\,(Aw\land w)$. A nonzero $\neg U$ would have
an atom below it, which would also entail $U$.

## An extremal member

These facts and rigidity of $A$ hold at every accessible point. At such a point
take any truth $p$. The property

$$
E(y)=Ay\land y\ne\bot\land y\le p
$$

is finite and inhabited, since a true member of $A$ must entail $p$.
Put $xRy$ iff $x\le\Diamond y$. This is a preorder by T and 4. Choose an
$x$ in $E$ such that $xRy$ implies $yRx$ for all $y$ in $E$.

For this choice one can use the finite minimal instance lemma on the transitive,
asymmetric relation $y\prec x$ iff $xRy\land\neg yRx$. Equivalently,
induct on the Frege cardinality for all nonempty finite properties. In the
successor step remove a member $a$. Take $a$ if nothing remains. Otherwise
take an extremal member $b$ of the remainder. If $bRa$ and $\neg aRb$, use $a$,
since $aRy$ in the remainder gives $bRy$, hence $yRb$ and $yRa$.
In every other case $b$ still works.

## Passing to later members

We claim $x\le\Box(p\to\Diamond x)$. For every current $y$ in $A$ we first have

$$
\Box\bigl(x\to\Box((y\land p)\to\Diamond x)\bigr).
$$

If $y$ is bottom this is immediate. If $y\not\le p$, then $y\le\neg p$
by $D(y)$. Otherwise $y$ belongs to $E$. If $xRy$, extremality gives
$y\le\Diamond x$. If $\neg xRy$, then $D(x)$ applied to $\Diamond y$
gives $x\le\neg\Diamond y$. In each case the displayed formula follows by 4.

Apply weak inextensibility of $A$ to the test
$\lambda y.\,x\to\Box((y\land p)\to\Diamond x)$. Wherever $x$ holds,
we now have $\Box((y\land p)\to\Diamond x)$ for every member $y$ of $A$
there. Apply weak inextensibility there to the second test
$\lambda y.\,(y\land p)\to\Diamond x$. This gives

$$
\Box\forall y\,(Ay\to((y\land p)\to\Diamond x)).
$$

The necessary cover gives $\Box(p\to\Diamond x)$ there, proving the claim.
The second application allows the cover witness at a later $p$-point to be new.

Since $x\ne\bot$, it is possible that $x$. There we have $p$ and
$\Box(p\to\Diamond x)$, and persistence gives $Ax$ and hence $D(x)$.
For each truth $q$ there, $x\le q$, so $\Box(p\to\Diamond q)$.
This proves the stronger conclusion. By 4 the last box entails
$\Box(\neg p\to\Box(p\to\Diamond q))$, as required.
