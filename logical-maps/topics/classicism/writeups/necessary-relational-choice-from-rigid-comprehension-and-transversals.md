# Necessary rigid comprehension and the modal transfer of choice

## Stability under necessary rigid comprehension

Write $A$ for the schema of necessary rigid comprehension. We prove a general transfer result for the extensional second-order language of arbitrary object sorts. The distinction between the object sorts and the second-order variables is syntactic: an object sort may itself be a relational type. Its objects are compared by identity, not by coextension.

The modal arguments below are in C. In particular, necessity is persistent, identity implies necessary identity, and a witness to $\exists x\,\Box B(x)$ gives $\Box\exists x\,B(x)$. We do not initially assume the converse quantifier interchange, or the Barcan formula. Since the hypotheses in $A$ are boxed, the arguments from them can also be made necessarily. For any particular application only finitely many type instances are needed.

### Necessary distinctness and the modal principle 5

We use the rigidity clauses of persistence, necessary distinctness of distinct instances, and inextensibility. At any type $\rho$, apply rigid comprehension to the universal property $\lambda x^\rho.\top$. Its rigid copy contains every current object of type $\rho$. Necessary distinctness of its instances therefore gives

$$\forall x^\rho y^\rho\,(x\ne y\to\Box(x\ne y)).$$

The same reasoning applies necessarily, by $A$. In particular it applies to propositions. Since in C $p=\bot$ is equivalent to $\Box\neg p$, necessary distinctness at type $t$ gives

$$\Diamond p\to\Box\Diamond p.\tag{1}$$

This is a principle with propositional quantification, not merely a schema for closed sentences. We can consequently apply it to formulas containing parameters.

### The Barcan interchange

For clarity, we derive the quantifier interchange that will be used to control new objects. Fix a type $\rho$ and a rigid property $D$ coextensive with the universal property at the point of application. Put $P:=\forall x^\rho\,Dx$. Thus $P$ holds, and (1) gives $\Box\Diamond P$.

We claim that $\Box P$ holds. Necessarily, if $\neg Da$, then for every $z$ satisfying $Dz$ we have $z\ne a$, hence $\Box(z\ne a)$ by necessary distinctness at $\rho$. Apply the inextensibility clause for $D$ with the test $\lambda z.\,z\ne a$. Recall that this clause is

$$\Box\forall X\bigl((\forall z\,(Dz\to\Box Xz))\to D\le X\bigr).$$

The test is an admitted property by lambda abstraction, even when $a$ is an object quantified over at the later point. The result is $\Box\forall z\,(Dz\to z\ne a)$, and therefore $\Box\neg Da$. Consequently

$$\Box(\neg P\to\Box\neg P).$$

Together with $\Box\Diamond P$ this gives $\Box P$, as claimed.

Now suppose $\forall x\,\Box B(x)$. Inextensibility of this same $D$, with the test $\lambda x.B(x)$, gives $\Box\forall x\,(Dx\to B(x))$. Combining it with $\Box P$ yields

$$\forall x\,\Box B(x)\to\Box\forall x\,B(x).\tag{2}$$

This derivation works at every type and necessarily. In particular, the argument did not infer that the rigid copy of a currently universal property was necessarily universal just from its persistence.

### Stable representatives

For an $n$-ary relation $F$ write

$$L(F):=\forall\bar x\,(\Box F\bar x\lor\Box\neg F\bar x).$$

Use the evident nullary version for propositions. We establish two facts, both necessarily:

1. Every relation is currently coextensive with an $F$ satisfying $L(F)$.
2. $L(F)\to\Box L(F)$.

For the first fact take a rigid copy $F$. Persistence gives the positive half of the required pointwise stability. If $\neg F\bar a$, use the admitted test

$$X:=\lambda\bar z.\,\neg\bigwedge_i z_i=a_i.$$

Every current instance of $F$ differs from $\bar a$ in some coordinate, and the difference is necessary by necessary distinctness at that coordinate's type. Thus every current instance necessarily satisfies $X$. Inextensibility gives $F\le X$, whence $\Box\neg F\bar a$. In the nullary case use the false proposition as the test. This proves the first fact. For the second, each disjunct in the definition of $L$ is persistent, so their disjunction is persistent; apply (2) once for each argument.

### Extensional second-order transfer

Consider formulas built from object identities and applications of relation variables to object variables, using Boolean connectives, unrestricted object quantifiers and relation quantifiers. The relation variables in this description occur only in application position. In particular, there is no identity between such variables and no modal operator in these formulas. Object identities remain genuine identities, including at higher object sorts.

For such a formula $B$, form $B^*$ by restricting every relation quantifier to $L$: for example, translate $\exists F\,C$ as $\exists F\,(L(F)\land C^*)$. Leave the object quantifiers unrestricted.

At every point, a formula of the original language is invariant under replacement of a free relation variable by a currently coextensive relation. This follows by induction, since the atomic occurrences are applications and the quantifiers range over the same domains before and after replacement. The first stable-representative fact therefore gives, by induction through all the quantifiers,

$$B\leftrightarrow B^*.\tag{3}$$

This equivalence holds necessarily under $A$. It uses representatives individually, not a simultaneous operation assigning representatives to relations.

We next show that $B^*$ is stable whenever its free relation variables satisfy $L$. Here stability means that its truth implies its necessity and its falsity implies its necessary falsity. The assumptions on the free relation variables persist by the second stable-representative fact.

Object identities are stable by necessary identity and necessary distinctness. Applications are stable by $L$. Boolean combinations preserve stability. For unrestricted existential quantification a current witness to the translated matrix remains a witness necessarily, by the induction hypothesis. For restricted existential quantification the same argument works because the witness continues to satisfy $L$.

For completeness, the negative direction in these existential steps follows from (1). Under persistent assumptions, if $H\to\Box H$ holds necessarily, then $\neg H$ gives $\Box\Diamond\neg H$ by (1), whereas $\Box(H\to\Box H)$ gives $\Box(\Diamond\neg H\to\neg H)$. Hence $\Box\neg H$. Universal quantification follows by duality. This completes the induction without presuming that future relation quantifiers have only current witnesses.

In particular, for every sentence $B$ of this extensional second-order language, (3) yields

$$A\quad\Longrightarrow\quad B\to\Box B.\tag{4}$$

Every type instance of transversal choice is such a sentence: its relation variables are the equivalence relation and the proposed transversal, and the uniqueness condition uses object identity. Applying (4) instance by instance proves necessary transversal choice from the two stated premises.

## From transversals to relational choice

We give the reduction explicitly because choosing an element for each predicate representing an equivalence class would not by itself ensure agreement on coextensive predicates.

Fix types $\sigma,\tau$ and a serial $U^{\sigma\tau t}$. At the relational type $\pi=(\sigma\tau t)t$ use the pair code

$$c(x,y):=\lambda H^{\sigma\tau t}.\,(Hx)y.$$

These are literal injective codes. Indeed, equality of $c(x,y)$ and $c(x',y')$ allows application to $\lambda u v.\,(u=x\land v=y)$, giving $x'=x$ and $y'=y$. The converse follows by substitution.

Define a relation on the whole type $\pi$ by

$$Eab\ \leftrightarrow\ a=b\ \lor\ \exists x y z\,(Uxy\land Uxz\land a=c(x,y)\land b=c(x,z)).$$

This is a lambda-defined relation. It is reflexive and symmetric; transitivity in the nonidentity case follows from injectivity of the shared middle code, which forces agreement of the first coordinates. Objects that are not codes of admissible pairs have singleton cells.

Let $T$ be a transversal of $E$, and put

$$S:=\lambda x y.\,Uxy\land T(c(x,y)).$$

For each $x$, seriality supplies a $y$ with $Uxy$. The representative of the cell of $c(x,y)$ is a code $c(x,z)$ with $Uxz$, including when the representative is the original code. Hence $Sxz$. If $Sxz$ and $Sxz'$, the two codes belong to the same cell and both satisfy $T$. They are identical by the transversal condition, and injectivity gives $z=z'$. Thus $S$ is functional and is a subrelation of $U$.

This reduction is a theorem of C using the transversal instance at $\pi$; it uses no extensionality principle for relations. Necessitating the reduction and using necessary transversal choice already proved gives necessary relational choice at the arbitrary types $\sigma,\tau$. The coding works also when either or both are $e$. All constructions are pure lambda terms with the indicated parameters, so neither conclusion requires a restriction on the nonlogical signature.
