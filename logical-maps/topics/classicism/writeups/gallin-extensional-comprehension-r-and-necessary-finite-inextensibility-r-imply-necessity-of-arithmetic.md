# Actual truth, inextensibility and the arithmetic guard

Both implications follow from a common obstruction to infinity. In fact, in both results the necessary Finite Inextensibility premise can be weakened to its unboxed version. The argument uses no restriction on the nonlogical signature.

Write $u\le v$ for $\Box(u\to v)$ at proposition type. Call $u$ a **support for actual truth** if
$$
u\land\forall q^t\,(q\to u\le q).
$$
The useful feature of such a proposition is not merely that it is true, but that every current truth is a necessary consequence of it. No assumption that every possible point admits such a support is needed.

## 1. Finite induction and the Peano guard

We recall two elementary consequences of the Frege definitions. All the inductions below are internal: the inductive predicates used are given by formulas and hence by abstraction in C.

First, finite-extension induction is available for any predicate $P$ of properties which respects current coextension. It suffices to establish $P$ for the empty extension and to preserve it on adjoining one new member. Indeed, writing $N$ for the number predicate, $0$ for zero and $S$ for successor, apply number induction to
$$
Q(n):=\forall F\,(nF\to P(F)).
$$
The zero clause uses emptiness. The successor clause uses the defining witness $a$ for $Sn(F)$: $Fa$ and $n(F\setminus\{a\})$. Adjoining $a$ recovers an extension coextensive with $F$. The definition of finiteness now gives the assertion. Fixed parameters in $P$ cause no difficulty.

In particular, if the whole domain of a type is finite, no subproperty of that domain admits an injective self-map omitting a member. Here maps may be represented by their graphs. For completeness, use finite-extension induction on $F$ for the assertion that every injective self-map of every $G\subseteq F$ is onto $G$. The empty case is immediate. On adjoining $a$, only a $G$ containing $a$ needs consideration. Given an injection $f:G\to G$, compose on the output side with the transposition of $a$ and $f(a)$, obtaining an injection fixing $a$. Its restriction to $G\setminus\{a\}$ takes values there and is onto by induction. The composite is therefore onto $G$, as is $f$. Restriction, transposition and composition here are ordinary definable binary relations; no choice or operation-representation principle is required.

Second, at each fixed base type $\sigma$, let $I^*$ be the conjunction that zero is not a successor and successor is injective on numbers, so that the arithmetic guard is $I=\Diamond I^*$. We claim
$$
\Diamond I^*\longrightarrow I^* . \tag{1}
$$
We give the argument because merely ruling out the current Peano conditions would otherwise not settle the guard.

The number predicate is the least inductive property for $0,S$. Number induction first gives
$$
\forall n\,(Nn\to\Box Nn).
$$
For the inductive property use $\lambda n.\Box Nn$: zero necessarily belongs to $N$, and necessary membership is preserved by successor. These are applications of the defining inductiveness theorems under necessity. Also, by induction, every number is zero or the successor of a number. These facts concern the actual Frege terms, not a selection of representatives of their extensions.

We next prove by induction on $n$ that
$$
Nn\to\forall m\bigl(Nm\to
 (\Diamond(I^*\land n=m)\to n=m)\bigr). \tag{2}
$$
For zero, split $m$ into the zero and successor cases. In the latter case the indicated possibility contradicts the zero clause of $I^*$. For the step from $n$ to $Sn$, the case $m=0$ is excluded in the same way. If $m=Sk$ with $Nk$, necessary numberhood of $n,k$ and the injectivity clause give
$$
\Diamond(I^*\land Sn=Sk)\to\Diamond(I^*\land n=k).
$$
Apply the induction hypothesis and congruence of successor. This proves (2). The case splits use literal identities, which are necessary when true in C.

Now suppose $\Diamond I^*$. An actual equality of zero with a successor of a number would persist at the possible Peano point, contrary to its zero clause. Likewise, if $Nn,Nm$ and $Sn=Sm$, the equality persists, so $\Diamond(I^*\land n=m)$, whence $n=m$ by (2). This proves (1). If the zero clause is formulated without a number restriction, the same argument for it works directly for an arbitrary argument of successor.

Consequently, finiteness of the whole type of cardinalities at $\sigma$ rules out $I_\sigma$. Otherwise (1) supplies an injection of its number subproperty into itself omitting zero, contrary to finite-extension induction. Its graph is simply $Nn\land Nm\land m=Sn$.

## 2. A support makes all types finite

Assume Finite Inextensibility and let $u$ support actual truth. At an arbitrary type $\tau$, consider the property
$$
F:=\lambda x^\tau.u.
$$
This is currently universal. It is also inextensible. Indeed, let $X$ pass the inextensibility test, so that for every current member $x$ of $F$ we have $\Box Xx$. Since $u$ is true, it follows that $\forall x\,Xx$. Apply the support condition to this very proposition to obtain
$$
\Box(u\to\forall x\,Xx).
$$
This entails $F\le X$, as required. In particular the argument does not move a universal quantifier through a box.

Finite Inextensibility gives $\operatorname{Finite}(F)$. Finiteness respects current coextension by the Frege counting clauses, so the whole type $\tau$ is finite. Notice that the universally instantiated relation used for the inextensibility argument was $\lambda x.u$, not necessarily the literal universal relation $\lambda x.\top$.

Taking $\tau$ to be the cardinality type for each $\sigma$, Section 1 yields $\neg\Diamond I^*_\sigma$. Equivalently $\Box\neg I^*_\sigma$, and by the S4 laws of C also
$$
\Box\neg\Diamond I^*_\sigma=\Box\neg I_\sigma.
$$
Thus both $\Box(I_\sigma\to A)$ and $\Box(I_\sigma\to\neg A)$ hold for every arithmetical sentence $A$ at $\sigma$.

## 3. Gallin comprehension supplies a support

Apply Gallin Extensional Comprehension at argument type $t$ to the truth predicate $\lambda q^t.q$. Obtain $Y^{tt}$ currently coextensive with it, with $Y$ and its pointwise negation persistent. Only persistence of $Y$ is needed. Put
$$
u:=\forall q^t\,(Yq\to q).
$$
Current coextension gives $u$. For any current truth $q$, we have $Yq$ and hence $\Box Yq$ by persistence. The defining implication of $u$ gives $\Box(u\to(Yq\to q))$, so $\Box(u\to q)$. This is precisely the support condition.

Section 2 applies. In fact the only comprehension instance needed is the existence of a persistent relation currently coextensive with the truth predicate.

## 4. Propositional Barcan supplies a support under Finite Inextensibility

The universal property $T:=\lambda p^t.\top$ is inextensible under Barcan-t. For its test reduces to
$$
\forall p\,\Box Xp\quad\longrightarrow\quad\Box\forall p\,Xp,
$$
exactly the propositional Barcan instance for $X$. Finite Inextensibility therefore gives $\operatorname{Finite}(T)$.

Use finite-extension induction at proposition type on the following predicate of $F^{tt}$:
$$
P(F):=\exists u^t\bigl(u\land
 \forall q^t\,((Fq\land q)\to\Box(u\to q))\bigr).
$$
This predicate respects current coextension: the occurrence of $Fq$ is outside the box. For the empty extension use $u=\top$. Suppose $u$ witnesses $P(F)$ and adjoin $r$. If $r$ is false, keep $u$. If $r$ is true, use $u\land r$. This is true, necessarily entails $r$, and necessarily entails every proposition necessarily entailed by $u$. Thus the induction step holds in either case.

It follows that $P(T)$, which is exactly existence of a support for actual truth. Section 2 again finishes the proof.

Both arguments use necessary Finite Inextensibility only by its current consequence. Neither requires an external enumeration of a finite domain, an external intersection of truth sets, nor any inference that the Gallin or Barcan premise itself holds necessarily.
