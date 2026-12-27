# From Finite Rigidity to Finite Inextensibility

* Vicinity and Finite Rigidity imply Finite Inextensibility.
* .3 and Finite Rigidity imply Finite Inextensibility.
* Atomicity at $t$ and Finite Rigidity imply Finite Inextensibility.

The three proofs share one argument. It shows that an inextensible relation is finite wherever a certain
proposition holds, provided that proposition decides equality between the relation's current instances. The
other premise is used only to find such a proposition.

## A common condition deciding equality

Fix an inextensible relation $X$ of type $\tau=\bar\sigma t$. Write $x,y$
for tuples of its argument types. Suppose a proposition $s$ decides equality
for each pair of **current** instances $x,y$ of $X$, that is,
$$
 Z_x(y):=\bigl(s\le(y=x)\bigr)\lor\bigl(s\le(y\ne x)\bigr)
$$
holds for each such pair. Finite Rigidity at $\tau t$ alone gives
$$
 s\le\operatorname{Finite}(X).
$$
Vicinity and .3 supply a true $s$, the latter with one further use of Finite Rigidity. For
Atomicity at $t$ we need this conclusion even when $s$ is false at the starting point.

Let $o$ be the empty relation of type $\tau$. Define
$$
 L_x=\lambda y.\,s\land Xx\land y=x,\qquad
 R=\lambda z^\tau.\,z=o\lor\exists x\,(Xx\land z=L_x).
$$
Wherever $s$ holds, the labels $L_x$ distinguish the local instances of $X$.
We show that the property $R$ of labels, including the empty label, is rigid.

**Inextensibility.** At any accessible point, take a test $T$ necessary of
every current member of $R$. Then $\Box T(o)$ and $\Box T(L_x)$ for every
current $X$-instance $x$ there. Weak inextensibility of $X$ at that point
applied to $\lambda x.T(L_x)$ gives $\Box\forall x\,(Xx\to T(L_x))$.
Thus $R\le T$. This works at every point because $X$ is inextensible.

**Persistence.** The empty label remains a member. Fix an original instance $x$
of $X$. Each disjunct of $Z_x(y)$ persists by 4. Weak inextensibility of $X$
at the starting point therefore gives
$$
 \Box\forall y\,(Xy\to Z_x(y)).
$$
Now consider any accessible point. If $s\land Xx$ is impossible there,
Intensionality gives $L_x=o$. Otherwise there is a local instance $y$ of
$X$ with $\Diamond(s\land y=x)$. Indeed, if there were none, the test
$\lambda y.\neg(s\land y=x)$ and weak inextensibility of $X$ there would
give $\Box\forall y\,(Xy\to\neg(s\land y=x))$, contradicting
$\Diamond(s\land Xx)$. For such a $y$ the transported $Z_x(y)$ gives
$s\le(y=x)$. Hence $L_x=L_y$ by Intensionality, so $R(L_x)$ holds.

This gives weak persistence of $R$ at the starting point. By 4, the
test $\lambda z.\Box Rz$ necessarily accepts each current member of $R$.
Weak inextensibility therefore gives [[weakly-rigid-persistent|full persistence]].
Thus $R$ is rigid.

**Finiteness on $s$.** Finite Rigidity makes $R$ finite here. In fact
$\Box\operatorname{Finite}(R)$ by [[internally-finite-rigid-power|preservation of finiteness for weakly rigid predicates]].
For the short argument, every finite predicate $B$ has a necessarily finite
predicate $D$ necessarily accepting each current member of $B$. Induct on
the internal count of $B$, starting with the empty predicate and adjoining
each new member $b$ by $\lambda z.(Dz\lor z=b)$. This adds at most one
member at every point. For $B=R$, weak inextensibility gives $R\le D$,
so $R$ is finite everywhere by [[finite-subrelations-and-minimal-instances|finiteness of subrelations]].

Wherever $s$ holds, the graph $Xx\land z=L_x$ now injects $X$ into $R$.
Indeed $L_x$ holds of $x$ there, so $L_x=L_y$ gives $x=y$ for local instances.
An injection into a finite field makes the source finite even across types.
Induct on the target count, removing at most one preimage at each step.
This proves $s\le\operatorname{Finite}(X)$. The empty tuple case also follows
immediately since [[finite-relations|every proposition is finite]].

## Vicinity

Let $s$ witness Vicinity, so $s$ holds and $s\le\Diamond q$ for every
current truth $q$. Identity persists. If $y\ne x$ then
$s\le\Diamond(y\ne x)\le(y\ne x)$ by Vicinity and Necessity of Identity.
Thus $s$ decides every required equality. Since $s$ is true, $X$ is finite.

## .3

Assume **local** .3 and **local** Finite Rigidity. Fix an inextensible
relation $X$, writing $x,y$ for tuples of its argument types. The empty
tuple case is immediate since every proposition is finite. We use the
full inextensibility of $X$, so weak inextensibility is available at
every accessible point. We do not assume persistence of $X$.

At every such point, the pairs of current members of $X$ pass the
weak inextensibility test together. Indeed, suppose $\Box T(u,v)$
for each current pair. Testing in $v$ gives
$\Box\forall v\,(Xv\to T(u,v))$ for each current member $u$. Testing
in $u$ gives $\Box\forall u\,v\,(Xu\land Xv\to T(u,v))$.

### A rigid field of propositions

Put
$$
 L(x,y)=\Diamond(Xx\land Xy\land x\ne y),\qquad
 H(p)=(p=\bot)\lor\exists u\,v\,(Xu\land Xv\land p=L(u,v)).
$$
The field $H$ is inextensible. At any accessible point a test necessary
of every current member accepts bottom necessarily and accepts all
present pair labels necessarily. Apply the pair test to the composite
with $L$ to conclude that $H$ entails the test.

For weak persistence, fix an original pair $Xx,Xy$. We show
$\Box H(L(x,y))$. Write
$$
 D(x,y;u,v)=(x=u\land y=v),\qquad
 C(d,p)=\Box(\Box d\to p)\lor\Box(\Box p\to d).
$$
For every original pair $Xu,Xv$, local .3 gives both
$C(D,\neg L(x,y))$ and $C(D,\neg L(u,v))$. Each assertion persists
by 4, being a disjunction of boxes. Apply the pair test in $u,v$ at
the source to their conjunction. These two comparisons therefore hold
at every visit for **every local pair** from $X$, with $x,y$ fixed.
This step needs no assumption of necessary .3.

Consider such a visit. If $L(x,y)$ is false then it is necessarily
false by 4, so it equals bottom. Otherwise there is a local pair
$Xu,Xv$ with
$$
 \Diamond(Xx\land Xy\land x\ne y\land D).
$$
Indeed, if none existed, testing the local pairs against the negation
of the displayed matrix would contradict $L(x,y)$ by taking $u=x,v=y$
at an occurrence of that matrix's first three conjuncts.

At the indicated possibility $D$ is settled by Necessity of Identity
and both labels hold. Thus the first disjunct of each comparison is
false at the visit. The second disjuncts give
$\Box(\Box\neg L(x,y)\to D)$ and $\Box(\Box\neg L(u,v)\to D)$.
Either label, when false, is settled false by 4. A disagreement would
therefore force $D$, impossible by substitution. The labels are
necessarily equivalent and hence identical at the visit. Thus
$H(L(x,y))$ holds there, as required. Bottom also remains a member.

This proves weak persistence at the source. Weak inextensibility
applied to $\lambda p.\Box H(p)$ gives full persistence, by 4.
Together with inextensibility this makes $H$ rigid.

### Deciding equality and counting

By Finite Rigidity, $H$ is finite. Its true part is finite and so
has a true common lower bound $s$, by finite induction starting at top
and taking binary meets. For distinct current members $x,y$ of $X$,
the true member $L(x,y)$ of $H$ entails $x\ne y$ by Necessity of
Identity. Thus $s$ decides equality for all current pairs in $X$.

Apply the common argument to this $s$ and $X$. Finite Rigidity for the property $R$ of labels
in that argument gives $s\le\operatorname{Finite}(X)$. Since $s$ is true,
$X$ is finite.

## Atomicity

Fix an inextensible $X$ of type $\tau=\bar\sigma t$. If $X$ is infinite now,
then $\neg\operatorname{Finite}(X)$ is nonzero. Choose a propositional atom
$a\le\neg\operatorname{Finite}(X)$. For any current instances $x,y$ of $X$,
the part $a\land(y=x)$ is either $a$ or bottom, so
$$
 a\le(y=x)\quad\text{or}\quad a\le(y\ne x).
$$

Apply the common argument with $s=a$. Finite Rigidity at $\tau t$ makes the property of the empty
relation and the slices $\lambda z.(a\land Xz\land z=x)$ finite.
These are the labels in that proof, since $Xz$ and $Xx$ agree whenever
$z=x$. Their property is necessarily finite, and wherever $a$ holds they
distinguish all local instances of $X$. Thus $a\le\operatorname{Finite}(X)$,
contradicting the choice of $a$.

We used atomicity of $a$ only at the starting point. The atom can be false
there and need not remain an atom later.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi: the proof from Vicinity, 24 December 2026; the common
argument, the proof from .3 and, in separate sessions, the proof from Atomicity, 25 December 2026.
