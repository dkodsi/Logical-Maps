# Two applications of internally finite families of propositions

## 1. Finitude and Self-Atomicity (type t) imply □Irrecoverability

This follows from results already on the map. Finitude implies Rigid Comprehension
([[finitude-implies-necessary-rigid-comprehension]]), which with Self-Atomicity at $t$ gives □Self-Atomicity
at $t$ ([[rigid-comprehension-and-self-atomicity-t-imply-necessary-self-atomicity-t]]). So necessarily atoms are
self-atoms at $t$ ([[necessary-self-atomicity-t-implies-necessary-atoms-are-self-atoms-t]]). By Dorr's
theorem, Finitude and the principle that atoms are self-atoms at $t$ imply Irrecoverability
([[finitude-and-atoms-are-self-atoms-t-imply-irrecoverability]]). Necessitate that theorem. Both its premises are
necessary, since Finitude implies its own necessitation ([[finitude-r]]). $\square$

### A stronger form

It is enough that there are finitely many propositions and that Self-Atomicity holds at $t$. The argument above
does not show this, so here is a direct one. Put
$$
G(x)=\Box\bigl(x\to\forall q\, .\,q\to x\le\Diamond q\bigr),\qquad
C(F,p)=\forall b\, .\,\bigl(\forall x\, .\,Fx\to x\le b\bigr)\to p\le b .
$$
We show that if some finite $F^{tt}$ has $C(F,\top)$ and $\forall x\, .\,Fx\to G(x)$, then
$$
\Box\forall p\, .\,\Diamond p\to
\Diamond\bigl(p\land\forall q\, .\,q\to\Box(p\to\Diamond q)\bigr),
$$
which implies □Irrecoverability by 4. If there are finitely many propositions and Self-Atomicity holds,
the self-atoms are such an $F$. Each has $G$, because necessarily, if it is true, it entails every truth
([[true-atoms]]). And an upper bound $b\ne\top$ of the self-atoms would have a self-atom below $\neg b$.

*Without the box.* Induct on the cardinality of $F$, for all $F$ and $p$ such that $C(F,p)$, all instances of
$F$ have $G$, and $\Diamond p$. If $F$ is empty, $C(F,p)$ gives $p\le\bot$. Otherwise let $Fx$ and put
$p'=p\land\Box(p\to\neg x)$.

* If $\Diamond p'$, then $C(F-x,p')$. For if $b$ is an upper bound of $F-x$, then $b\lor x$ is one of $F$, so
  $p\le b\lor x$ and $p'\le b$. The induction hypothesis gives the conclusion for $p'$. Since
  $p'\to\Box(p\to p')$ by 4, it holds for $p$ too.
* Otherwise $\Box(p\to\Diamond(p\land x))$. Since $\Diamond p$, it is possible that $p\land x$ and
  $\Box(p\to\Diamond(p\land x))$. Necessarily, given these and $G(x)$, every truth $q$ has $x\le\Diamond q$, and
  so $\Box(p\to\Diamond q)$ by 4.

*With the box.* Let $A$ be rigid and coextensive with $F$, and necessarily finite
([[internally-finite-rigid-power]]). Since $G(x)\to\Box G(x)$, weak inextensibility gives
$\Box\forall x\, .\,Ax\to G(x)$. Every $x$ with $Fx$ entails $\exists x\, .\,Ax\land x$, by the persistence of
$A$, so $\Box\exists x\, .\,Ax\land x$ by $C(F,\top)$. It remains to see that $\Box C(A,\top)$. Necessarily, if
$b$ is an upper bound of $A$, then weak inextensibility, applied to $\lambda x\, .\,x\to b$, gives
$\Box\forall x\, .\,Ax\to(x\to b)$, and with $\Box\exists x\, .\,Ax\land x$ this gives $\Box b$. So the argument without
the box can be necessitated. $\square$

## 2. Potential Infinity forces infinitely many propositions under Finite Weak Inextensibility

For $\sigma=e$ and $\sigma=t$, Finite Weak Inextensibility and Potential Infinity at $\sigma$ imply the Axiom of
Infinity at $t$. Only the instance of Finite Weak Inextensibility for properties of type $\nu_\sigma t$ is
used. The same holds with a box on each premise and on the conclusion, by necessitation.

Suppose the Axiom of Infinity fails at $t$. Then there is a true atom $a$ ([[finitely-many-truths]]). For
any type $\nu$, the property $F=\lambda u^\nu\, .\,a$ is weakly inextensible. For if
$\forall u\, .\,\Box Zu$, then $\forall u\, .\,Zu$ is true, so $a$ entails it, and $F\le Z$. So $F$ is finite. Since
$a$ is true, $F$ is coextensive with $\lambda u^\nu\, .\,\top$, so there are finitely many entities of type
$\nu$.

Take $\nu=\nu_\sigma$. Then $\mathbb N_\sigma$ is finite. But by Potential Infinity successor is injective on
$\mathbb N_\sigma$ and omits zero ([[potential-infinity-forms]]), contrary to
[[finite-subrelations-and-minimal-instances]]. $\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Restated in the object language, with references to
results already on the map, by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 25 December 2026.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
