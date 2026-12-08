# Does Relational Choice imply Transversal Choice?

Christopher Sun observed that this implication is claimed in the literature
without proof. Zachary Goodsell passed the observation on and raised the
question here on 25 September 2026. The analysis below is by Claude Fable 5.1
(Anthropic) and has not been independently checked.

[December 2026 progress and proofs](#december-2026-progress-on-relational-choice-and-transversal-choice)

**Transversal Choice.** For every type $\sigma$ and every $R^{\sigma\sigma t}$
that is an equivalence relation,
$\exists F^{\sigma t}\, .\,\forall x\, .\,\exists y\, .\,(Rx)y\land Fy\land
\forall z\, .\,((Rx)z\land Fz)\to y=z$. Write $[x]$ for the cell
$\lambda z\, .\,(Rx)z$. Everything is unboxed and concerns the evaluation
point.

## The quotient argument and its gap

Apply Relational Choice at types $(\sigma t,\sigma)$ to the serial relation
$(UC)y:=Cy\lor\neg\exists z\, .\,Cz$, obtaining a functional $S$ below $U$, and
put $Fy:=\exists x\, .\,(S[x])y$.

Existence holds: the $y$ with $(S[x])y$ satisfies $[x]y$, because $[x]$ has
the instance $x$.

Uniqueness needs more. If $y$ and $y'$ are $F$-instances in the cell of $x$,
their witnesses $x_1,x_2$ lie in that cell, so $[x_1]$ and $[x_2]$ are
coextensive. Functionality of $S$ gives $y=y'$ only if $[x_1]=[x_2]$ as
properties. In C, identity of properties is necessary coextension
(Intensionality, *Classicism* §1.5), and the hypothesis supplies actual
coextension only. $R$ may be an equivalence relation contingently, and even a
necessary equivalence relation may relate $x_1$ and $x_2$ contingently. Then
$[x_1]\ne[x_2]$ and $S$ may choose differently from them.

No definable replacement for $[x]$ closes the gap. Any operation built by
$\lambda$-abstraction from $R$ and $x$ sends $x$ and $x'$ to the same value
only when the defining condition is necessarily equivalent for them, whereas
the hypothesis is actual indiscernibility with respect to $R$. The same
obstruction defeats a Zermelo-style well-ordering argument: the least family
closed under $A\mapsto A\setminus\{f(A)\}$ and under intersections contains
coextensive but distinct stages, which receive different chosen elements, so
the stages are not linearly ordered by inclusion.

## What does suffice

- **Extensionality** identifies $[x_1]$ with $[x_2]$ directly
  (`relational-choice-and-extensionality-imply-transversal-choice`).
- **Weak Rigid Comprehension** gives, for each cell, a weakly rigid
  coextensive property. Two weakly rigid coextensive properties are
  identical: weak inextensibility of one against weak persistence of the other
  gives necessary coextension, and Intensionality gives identity. Choosing from
  those canonical properties gives the transversal
  (`relational-choice-and-weak-rigid-comprehension-imply-transversal-choice`).
- Through recorded arrows, therefore also Gallin comprehension with BF, C5
  with Actuality, and boxed
  Functional Choice.

Conversely Transversal Choice implies Relational Choice over C, by rigid
pairs $\lambda uv\, .\,u=x\land v=y$
(`transversal-choice-r-implies-relational-choice-r`). So the question is
whether Transversal Choice is strictly stronger.

## Transversal (added 28 September 2026)

Christopher Sun isolated the missing ingredient on 26 September 2026 as the
principle Transversal: some $F^{(\sigma t)t}$ picks out exactly one property
from each coextension class. It is Transversal Choice for coextensiveness, and
with Relational Choice it gives Transversal Choice by running the quotient
argument on the $F$-representative of each cell
(`transversal-and-relational-choice-imply-transversal-choice`). The question
above is therefore equivalent to whether Relational Choice implies
Transversal. Actuality implies Transversal (Sun, `actuality-implies-transversal`),
and hence so does everything on the map that implies Actuality, including Weak
Rigid Comprehension; there weak rigidity itself also serves as $F$,
by the first paragraph of the proof of
`relational-choice-and-weak-rigid-comprehension-imply-transversal-choice`.

## Models

Every recorded model of Relational Choice is extensionally full at its
evaluation point: each set of tuples from the domains there is the extension
of a rigid element (full models, ideally full action models, full Henkin
models, and the free root components of the coalesced sums). That is how
Relational Choice is verified in them, by choice in the metatheory, and the
same choice of a transversal set verifies Transversal Choice. None separates
the two principles.

Symmetric Henkin models in the Fraenkel–Mostowski style cannot separate them
either. Let a group $G$ act on a set $W$ of worlds and on $D_e$, let
$\mathcal F$ be a normal filter of subgroups, and form the hereditarily
symmetric hierarchy: $D_t$ the symmetric subsets of $W$, and $D_{\sigma\tau}$
the symmetric functions $D_\sigma\to D_\tau$, where $(gf)(x)=g\,f(g^{-1}x)$
and symmetric means fixed by some member of $\mathcal F$. The value of a term
with symmetric parameters is symmetric, so this is a Henkin model of C.
Evaluate at $w_0$ with stabilizer $G_0$, and write $H_0:=H\cap G_0$.

Suppose Relational Choice holds at $w_0$, and let $S$, fixed by $K\in\mathcal
F$, be a functional subrelation of the relation $U$ above at types
$(\sigma t,\sigma)$. Take $H\in\mathcal F$ with $H\subseteq K$ and
$z_0\in D_\sigma$. Let $p$ be the orbit of $w_0$ under $H\cap\mathrm{Stab}(z_0)$,
a symmetric proposition, and let $f(z)$ be $gp$ for any $g\in H$ with
$gz_0=z$, and empty if there is none. This is well defined, $f$ is fixed by
$H$, each $f(z)$ is fixed by $H\cap\mathrm{Stab}(z)$, so $f\in D_{\sigma t}$,
and a short computation shows that the extension of $f$ at $w_0$ is the orbit
$H_0z_0$. The element $y$ chosen by $S$ from $f$ lies in that orbit and is
fixed by $K\cap\mathrm{Stab}(f)\cap G_0\supseteq H_0$. Hence
$H_0z_0=H_0y=\{y\}$, and $z_0$ is fixed by $H_0$. So $K_0$ acts trivially on
every domain. Then for an equivalence relation at $w_0$ take a transversal
$T$ of its extension there and put $F(z):=\{gw_0: g\in K,\ g^{-1}z\in T\}$:
$F$ is $K$-symmetric, each $F(z)$ is $(K\cap\mathrm{Stab}(z))$-symmetric, and
the extension of $F$ at $w_0$ is $K_0T=T$. Transversal Choice holds.

## What would settle the question

A proof must use the chosen relation $S$ itself to break the symmetry between
coextensive cells, not a canonical property definable from $R$. A countermodel
must be a model of C with Relational Choice that is not extensionally full at
its evaluation point and that escapes the symmetric-model argument above, for
example a Henkin model whose domains are the definable closure of a seed
relation, with definable choice for every definable serial relation but no
definable transversal. No construction of that kind is available in the
sources of the map. The expectation recorded here is that the implication
fails.

## A restriction on countermodels (26 November 2026)

Suppose Relational Choice holds from $\sigma t$ to $\sigma$ at the evaluation
point. If no finite Frege number at $\sigma$ counts the extension of a property
$A$, there is an admitted injection from the whole internal family
$\mathbb N_\sigma$ into $A$. In particular, $A$ admits an injective self-map
whose image omits one of its members. Here maps are represented by typed
relations that are total and single-valued on their stated domains at the
point. This includes $\sigma=e$.

Write $s$ for numerical successor. First, each $n\in\mathbb N_\sigma$ counts
some subproperty of $A$. The empty property witnesses zero. An $n$-counted
subproperty leaves an element of $A$ outside it, since counting respects
current coextension. Adjoin that element for the successor step. Impredicative
induction proves the claim. Every number and its successor therefore have an
instance. Zero differs from every successor. If $sn=sm$, remove one member
from an instance of their common successor. Both $n$ and $m$ count the
remainder, so they coincide by the common-instance lemma for finite numbers.

Apply the stated instance of Relational Choice to the serial relation

$$
U(B,a)\quad\leftrightarrow\quad (A(a)\land\neg B(a))\lor
                              \forall x\,(A(x)\to B(x)).
$$

Its chosen subrelation $G(B,a)$ determines a single update of each property
entity $B$, namely the entity $\lambda x\,(B(x)\lor x=a)$ for its selected
$a$. Define $T(n,B)$ by quantifying over all binary relations that contain
$(0,\lambda x\,\bot)$ and are closed under numerical successor paired with
this update. A pair belongs to $T$ just when it belongs to every such relation.
Every pair in $T$ is the base pair or an immediate image of a pair in $T$,
since that disjunction itself defines a closed relation containing the base.
The number indices of $T$ belong to $\mathbb N_\sigma$ by the same closure
argument. It follows by induction that each number $n$ occurs with exactly
one $B_n$. For uniqueness, use the decomposition, zero's disjointness from
successors, injectivity of $s$ on numbers, and functionality of the update
on property entities.

Induction gives $B_n\subseteq A$ and $n(B_n)$. Its chosen $a_n$ is therefore
in $A\setminus B_n$, and $B_{sn}$ contains both $a_n$ and $B_n$. For distinct
internal indices, one is $n+sr$ for the other $n$ and some number $r$.
Indeed, addition is defined by the same least-relation recursion with base
$n+0=n$ and step $n+sr=s(n+r)$. Induction gives $0+r=r$ and
$(sn)+r=s(n+r)$, and comparison follows by induction on one index, splitting
the other into zero or successor. Now $a_n\in B_{n+sr}$ by induction on $r$,
whereas $a_{n+sr}\notin B_{n+sr}$. Thus the admitted relation
$J(n,a)\leftrightarrow\mathbb N_\sigma(n)\land\exists B\,(T(n,B)\land G(B,a))$
is the claimed injection, including any nonstandard indices. Send $a_n$ to
$a_{sn}$ and fix the members of $A$ outside the image of $J$. This defines
an injective self-map of $A$ omitting $a_0$.

In particular, let $D$ be an admitted property meeting every equivalence
class of $R$. If each nonempty intersection $D\cap[x]$ has no such proper
self-injection, each intersection is Frege-finite. A finite property has a
rigid coextensive representative by induction on a count. At zero use the
empty property, and at a successor take the rigid representative after
removing one member and adjoin its rigid singleton. Two rigid coextensive
properties are identical. Hence equivalent $x$ determine the same representative
of $D\cap[x]$. Apply Relational Choice to pick a member of each nonempty
representative; their selected members form a transversal. Consequently, in
any separator **every admitted property meeting all classes meets at least one
class in a set containing a represented copy of the entire internal
$\mathbb N_\sigma$**. This leaves open whether such a separator exists.

At type $t$, Witnessed Possibility and No Pure Contingency yield the Axiom
of Infinity by the [necessary infinity result](witnessed-possibility-and-no-pure-contingency-imply-necessary-axiom-of-infinity-t.html).
With the current choice instance $(tt,t)$, the universal property of
propositions therefore admits the injection and the proper self-injection
above. A boxed choice instance gives the corresponding necessary conclusion.

This restriction and the represented iteration are due to OpenAI Codex
(GPT-6.2 Astra), prompted by Daniel Kodsi, 26 November 2026. A second OpenAI Codex
agent independently checked the argument. The finite representative argument
appears in the [October research notes, §13](https://github.com/dkodsi/Logical-Maps/blob/67b116acaf7cee286614307468f5361f6a195c6e/submissions/classicism-results-2026-10-24-v2/source/research/2026-10-22/notes/quotient-abstraction-lane.md).

### An internal family of infinite classes

Under full Relational Choice, the same argument gives a two-dimensional
restriction. Suppose $R$ has no transversal. Given any admitted cover $D$
meeting every class and any admitted partial transversal $T$, there is a
single admitted ternary graph assigning $d_{n,m}\in D$ to each
$n,m\in\mathbb N_\sigma$. Its entries are distinct, their classes avoid
all classes met by $T$, and $R(d_{n,m},d_{n',m'})$ holds exactly when
$n=n'$. Both coordinates range over the entire internal number family.

Indeed, let $U$ be any partial transversal extending $T$. Some class missed
by $U$ meets $D$ in an infinite property, i.e. one having no finite Frege
count. Otherwise the property containing $U$ together with the members of
$D$ in missed classes would meet each class in a nonempty finite property.
The preceding criterion would then provide a full transversal. In particular,
taking $U=T$ already supplies an infinite property and hence the realization
and successor-cancellation facts about $\mathbb N_\sigma$ used above.

Apply the same represented iteration, starting with $B_0=\varnothing$.
When $T\cup B$ is partial, the serial relation on $(B,a)$ asks for $a\in D$
in a missed class with $D\cap[a]$ infinite; for other $B$ allow any $a$.
Relational Choice from $\sigma t$ to $\sigma$ gives a deterministic update.
Induction and the comparison of internal indices proved above give a graph
of representatives $a_n$ in pairwise different classes missed by $T$, all
of whose $D$-intersections are infinite. For each $n$ the first theorem
therefore gives a represented injection from $\mathbb N_\sigma$ into
$D\cap[a_n]$. To choose these extension graphs simultaneously, use Relational
Choice again, now from $\nu_\sigma=(\sigma t)t$ to $\nu_\sigma\sigma t$.
On non-number inputs allow any graph. Applying the selected graph at $n$
to $m$ gives the claimed single ternary relation. This last step uses the
additional choice instance of full Relational Choice; the original
one-extension criterion uses only the instance from $\sigma t$ to $\sigma$.

The internal two-dimensional refinement was developed and independently
checked by two OpenAI Codex agents, prompted by Daniel Kodsi, 26 November 2026.

## Individual-map profiles with noninvertible arrows

The stabilizer-orbit argument for symmetric S5 models above also excludes a class of models with noninvertible arrows, several objects, or external coefficient sets. It needs only the instance of Relational Choice from properties of the sort in question to that sort.

Fix an object $o$ and a sort $\sigma$. At $o$ a group $G$ of coefficient permutations acts on the current entity domains. Suppose these permutations are allowed arrows, with the same auxiliary labels as the identity, and composition with them preserves the labels. A profile is pinned by a set $P$ of source coefficient labels if arrows into the same target, with the same labels and agreeing on $P$, have identical extensions. Assume every admissible profile has an allowed pin, commutes with the action of target permutations, and that every profile satisfying these two conditions is admitted. The group acts on whole entities by precomposition with its arrows. The coefficient labels can be separate from the actual individuals.

Apply the instance of Relational Choice to ordinary membership, permitting every output on the empty property. Let $S$ be the selector and $P$ one of its pins. The current graph of $S$ is invariant under $H$, the subgroup fixing $P$ pointwise. Indeed, an $h\in H$ agrees with the identity on $P$, and target equivariance sends the actual extension of $S$ to its extension at $h$.

For any $H$-invariant set $E\subseteq D_\sigma(o)$, construct a property $Y$ as follows. On an arrow $f$ ending at $o$ with the identity labels, assign the extension $g[E]$ when $f|_P=g|_P$ for some $g\in G$. Assign the empty extension if there is no match, or if the arrow has a different target or labels. Two matching permutations differ on the right by a member of $H$, so give the same extension. This profile is pinned by $P$, is equivariant under each target group, and has actual extension $E$. The whole property is fixed by $H$ because precomposing an arrow by $h\in H$ leaves its restriction to $P$ unchanged.

Apply this construction to $E=H\cdot x$, for any $x\in D_\sigma(o)$. The unique output selected at $Y$ lies in $E$ and is fixed by all of $H$. A transitive orbit with a fixed point is a singleton. Hence $H$ fixes every member of $D_\sigma(o)$. The same profile construction now represents every external subset of that sort, and works without change for tuples all of whose sorts $H$ fixes. In particular a transversal selected in the external set theory is represented at $o$. If $\sigma=e$ and the action of $G$ on the actual individuals is faithful, then $H$ is trivial, so every external actual extension at every type is represented already from the single choice instance $(et,e)$.

The full-profile admission hypothesis matters: a more restricted Henkin domain need not contain the property constructed on matching coefficient maps. The unrestricted implication remains open.

Proof by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, extending the symmetric-model argument earlier on this page, 26 November 2026. Two other OpenAI Codex agents independently checked the extension to noninvertible arrows.

A represented well-order on the quotient gives a further restriction. Relational Choice supplies a transversal whenever the quotient has computable external order type, and more generally when the same order type is represented on a domain of available labels. [Comparison of quotient orders and the standard Frege cut](#relational-choice-for-well-ordered-quotients)

## Relational Choice for well-ordered quotients

Suppose an equivalence relation $E$ on a represented set $X$ of type $\sigma$ has a represented strict ordering $<$ of its equivalence classes. If the actual ordered quotient has the order type of a computable well-order, local Relational Choice supplies a transversal. This covers every ordinal below the Church–Kleene ordinal $\omega_1^{\rm CK}$. The order type is an external hypothesis on this particular instance. The unrestricted [Relational Choice question](relational-choice-r-implies-transversal-choice-r.html) remains open.

### Comparing two well-orders

Suppose first that some represented subset $D$ of an admitted type $\tau$ carries an actual strict well-order $\prec$ isomorphic externally to $X/E$. Each point of $D$ is an individual entity of its type. There is an admitted relation that assigns each member of $X$ its unique point in the corresponding position of $D$.

To construct it, for an admitted relation $R$ define the following current condition on $x\in X$ and $d\in D$, taking it false off that product.

$$
\Phi(R)(x,d)\ \longleftrightarrow\
  \bigl(\forall y<x\,\exists b\prec d\,R(y,b)\bigr)
  \ \land\
  \bigl(\forall b\prec d\,\exists y<x\,R(y,b)\bigr).
$$

The variable $y$ ranges over $X$ and $b$ over $D$. This operation is monotone for inclusion of actual extensions. Comprehension gives $L(x,d)$ asserting that $R(x,d)$ holds for every admitted $R$ with $\Phi(R)\subseteq R$, using current inclusion. For each such $R$, monotonicity gives $\Phi(L)\subseteq \Phi(R)\subseteq R$. Hence $\Phi(L)\subseteq L$. Applying monotonicity again shows that the admitted relation $\Phi(L)$ itself qualifies in the definition of $L$. Thus $L$ and $\Phi(L)$ have the same actual extension.

Induct externally on the ordinal position of the class of $x$. The two clauses of $\Phi(L)$ say that the positions of the proper predecessors of $[x]$ and of $d$ form the same set. By the induction hypothesis, every match used in those clauses identifies equal predecessor positions. Two ordinals with precisely the same smaller ordinals are equal. This proves that $L(x,d)$ holds exactly when $[x]$ and $d$ occupy the same position.

Apply Relational Choice at $(\tau,\sigma)$ to select one $x$ for each $d\in D$ with $L(x,d)$, allowing arbitrary outputs off $D$. The range restricted to $D$ is an admitted property and contains exactly one member of every $E$-class. This argument uses the external isomorphism only to compare ordinal positions. The admissible relation $L$ was constructed within the model.

### When the comparison order can be represented in arithmetic

For a finite quotient, take one representative of each class and the finite disjunction of their haecceities. Now suppose $X/E$ is an externally infinite well-order. The classes that have only finitely many predecessors form its first segment of type $\omega$. This segment is definable on representatives. An $x$ belongs to it just if every nonleast class up to and including $[x]$ has an immediate predecessor. Every infinite closed initial segment contains the class in position $\omega$, which violates this test.

Let $N_\sigma$ be the Frege finite cardinalities. Define an admitted predicate $T$ of such cardinalities by requiring that, for some $x$ in this first segment, there be a property counted by $n$ whose extension consists of precisely one representative of each class strictly below $[x]$ and nothing else. Each of these finitely many representatives can be supplied by a finite disjunction of haecceities, including the empty property at the least class. If $[x]$ has precisely $j$ predecessors, every such choice has external size $j$, and hence is counted by the standard $j$th numeral. Two Frege finite cardinalities counting the same property coincide. Thus $T$ contains exactly the external standard numeral denotations. They are pairwise distinct since $X$ contains arbitrarily large finite sets. [Frege cardinality and arithmetic](../index.html#background/arithmetic)

The actual predicate $T$ contains zero and is closed under successor. The impredicative definition of $N_\sigma$ therefore gives $N_\sigma\subseteq T$. All the current numbers are standard. In particular the current sum and product have their ordinary values, by their defining recursion. Every computable presentation of a well-order on a subset of the natural numbers can now be represented at this point by its arithmetic definitions of the field and the order. Applying the comparison argument with $\tau=(\sigma t)t$ proves the result. It also applies to orderings computable relative to any admitted predicate of these numbers.

There is a related distinction in constructive type theory. Carlström proves that intensional choice, excluded middle and a weak extensionality principle yield extensional choice for setoids. The extensionality hypothesis concerns boolean-valued functions. His theorem is in a different theory from C. [Jesper Carlström, *EM + Ext⁻ + ACint ⇔ ACext*](https://www2.math.su.se/reports/2003/14/2003-14.pdf)

OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, obtained this restriction on 27 November 2026. Two other GPT-6 research agents independently checked the fixed-point construction, the standard-number argument and the use of local choice.

## Well-foundedness at a point with an unselectable well-ordered quotient

Suppose local Relational Choice holds and a represented equivalence relation on a domain $X$ of type $\sigma$ has no transversal. Suppose further that its quotient $Q$ has a represented ordering on the representatives which, externally, well-orders the classes. Let $\alpha$ be its order type. Then **every internally well-ordered linear order on a represented domain at any finite type is externally well-ordered**. At each type a single admitted tester recognizes the externally well-ordered inputs. In particular the numerical sets represented at this point form a $\beta$-model of full second-order arithmetic.

To prove this, first observe that every represented genuine well-order on labels of any type has order type strictly below $\alpha$. At equality, the preceding comparison lemma matches each class of $Q$ to its own label. Relational Choice then chooses a representative per label. In a longer order use the represented initial segment bounded by the label in position $\alpha$.

Fix any represented domain $D$ and any represented strict linear order $R$ on it. Use the preceding least pre-fixed-point definition of $L(x,i)$, with $x$ ranging over representatives of $Q$ and $i$ over $D$. In actual extension it satisfies

$$
 L(x,i)\quad\longleftrightarrow\quad
 (\forall y<x\,\exists jRi\,L(y,j))
 \land (\forall jRi\,\exists y<x\,L(y,j)).
$$

External induction on the position $\xi$ of $[x]$ shows that $L(x,i)$ holds precisely when the predecessors of $i$ are well-ordered with type $\xi$. This works even when $R$ is ill-founded. The second clause makes each predecessor of $i$ have a well-ordered lower segment of rank below $\xi$. The entire lower segment is then well-ordered. Given a nonempty subset, pick one member. If there is a smaller member, take the least such member in the chosen member's well-ordered lower segment. The first clause realizes every rank below $\xi$, which gives the exact order type. Conversely, two well-orders of the same type have the same predecessor positions, giving both clauses by the induction hypothesis.

Test the whole of $D$ by asking whether for some $x$,

$$
 (\forall y<x\,\exists i\in D\,L(y,i))
 \land (\forall i\in D\,\exists y<x\,L(y,i)).
$$

The test succeeds precisely when $D$ has the order type of the predecessors of $[x]$. Every represented genuine well-order has length below $\alpha$, so each passes. The formula with $D,R$ as arguments defines one admitted tester per type. Apply it to the lower segment at each element of a given order. This gives the externally well-founded part as a single represented current property. In an ill-founded linear order its nonempty complement has no least member. A least member there would have a well-ordered predecessor segment and belong to the well-founded part. This refutes the internal well-order condition on every externally ill-founded input.

At the counting type $\sigma$, the standard-cut argument above makes the Frege numbers standard. Take as reals the **current traces** of admitted number predicates. Ordinary second-order comprehension holds for these traces by typed abstraction. In translating set equality one compares membership at each number. For an admitted tree of finite sequences of natural numbers, its Kleene–Brouwer order is a represented linear order and is well-founded exactly when the tree has no branch in the ambient mathematics. Apply the tester to the subtree at each node. Starting in an ill-founded subtree, recursively take the least child whose subtree is ill-founded. The graph of the branch is represented by testing finite sequences for this deterministic rule. Hence each externally ill-founded represented tree has a represented branch. This is the tree characterization of a $\beta$-model.

For example, let $a$ be any represented numerical real. Its actual hyperjump, coded by the indices of well-founded $a$-recursive trees, is represented by the same tester. In fact there is a represented real coding the entire hyperjump hierarchy along any represented genuine well-order on a subset of the numbers. A history through a position assigns each column the hyperjump of the join of $a$ and all earlier columns with their numerical labels. External induction gives uniqueness of the columns as current sets. At a limit, comprehension of the pairs $(j,k)$ for which some history through $j$ has $k$ in its $j$th column assembles all earlier histories. The tester yields the next hyperjump. Applying the same comprehension over the entire ordering collects the hierarchy in one real. Thus the earlier ordinal restriction applies also to the ordinals computable from these iterated hyperjumps. It already applies beyond all ordinary computable ordinals.

There is a further cofinality restriction. In a given set-sized point, take an unselectable externally well-ordered quotient of **least** order type among all such represented quotients at all types. Each proper initial segment then has a transversal. The induced order on that transversal represents its ordinal on a subset of $X$. Every $\beta<\alpha$ is therefore represented in this one sort. The ordinal $\alpha$ is a limit, since one representative from a last class could be adjoined to a transversal for its predecessors.

There is no represented cofinal family of classes indexed by a represented well-order of labels. Such a family need only be functional modulo the equivalence relation. For each label $i$, the segment through its assigned class has a transversal. Apply Relational Choice to select one whole such predicate $T_i$ for each $i$, allowing arbitrary outputs off the label domain. For each class use the first index whose segment covers it, and retain the member of the class selected by this $T_i$. This defines an admitted transversal of $Q$, a contradiction.

The external well-order on the original quotient is an additional hypothesis. The unrestricted Relational Choice conjecture remains open. These restrictions were obtained by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, on 27 November 2026. Two additional GPT-6 researchers independently checked the order comparison on ill-founded inputs and the numerical tree argument. The hierarchy and cofinality refinements were checked separately.

## December 2026 progress on Relational Choice and Transversal Choice

Daniel Kodsi and GPT-6.2 Astra (OpenAI), December 2026. Separate checks of finite-menu lemmas on December 3 used
GPT-6.2 Sol and Lean.

The unrestricted implication remains open. Two reductions isolate what would decide it. If a proof exists, one
finite-type instance of Relational Choice (RC) already suffices for transversals on individuals. Alternatively, it
suffices to nominate finitely many people on each side of a request about two classes, provided every four
requests can be served together. A counterexample must give a single site with RC for all admitted relations at
every pair of types, including relations defined using the selectors themselves, and an admitted equivalence with
no transversal there. Throughout, choice is local and unboxed unless a stronger hypothesis is stated. The model
constructions use ordinary ZFC except for the example explicitly based on determinacy.

### One choice instance or one equivalence relation

Put $T_0=e$, $T_{n+1}=T_nt$, and $R_n=\mathrm{RC}(T_n,T_n)$. Write $\mathrm{TC}_e$ for Transversal Choice on
individuals. Then

$$
\mathrm{RC}\vdash_C\mathrm{TC}
\quad\Longleftrightarrow\quad
(\exists n<\omega)\ C\vdash R_n\to\mathrm{TC}_e .
$$

Here $n$ is an ordinary finite number. Equivalently, for a negative answer it suffices to produce, for each
ordinary $n$, a C point with $R_n$ and failure of $\mathrm{TC}_e$. The points may differ.

To see this, every finite collection of types embeds by pure terms into a common $T_n$. Lift an object by its
singleton, encode a proposition by a constant individual predicate, and encode a tuple by iterated ordered pairs.
For an injective tuple code $J$, encode a relation $F$ by the predicate
$z\mapsto\exists\bar x\,(z=J(\bar x)\land F(\bar x))$. Reading this predicate at $J(\bar x)$ recovers the original
truth value at every visit, including on new arguments. Intensionality recovers $F$ itself. Thus one $R_n$
supplies any prescribed finite list of RC instances by choosing on codes and reading back the chosen outputs. A
proof of $\mathrm{TC}_e$ uses only finitely many instances. Conversely, substitute any type for $e$ throughout a
pure proof of $R_n\to\mathrm{TC}_e$. The countermodel formulation follows by compactness and $R_{n+1}\to R_n$. The
paired-atoms example rules out $n=0$. No positive $n$ is known to suffice for this implication.
[Paired-atoms construction](https://github.com/dkodsi/Logical-Maps/blob/67b116acaf7cee286614307468f5361f6a195c6e/submissions/classicism-results-2026-10-24-v2/source/research/2026-10-22/followup/choice-paired-atoms-type-fragment.md)

There is also **one parameter-free equivalence to test**. On whole names for graphs from true propositions to
individuals let $\Gamma_e$ be eventual agreement. Two currently total, single-valued graphs agree eventually if
their outputs agree at every true $q\le p$ for some true $p$, where $\le$ is whole Boolean entailment. Give each
invalid graph a singleton class. For any individual equivalence $E$, fix a local membership selector $S$, write
$E_x=\lambda z.E(x,z)$, and send $x$ to the graph $G_x$ of $q\mapsto S(q\land E_x)$ on true $q$. Here $S(P)$
denotes the unique current answer to the literal predicate $P$. For $xEy$, the current coextension of $E_x$ and
$E_y$ is itself a true proposition $p$. At every $q\le p$ the two masked predicates are literally equal. People in
different classes have disjoint ranges of answers. Hence $xEy$ exactly when $G_x\mathrel{\Gamma_e}G_y$. For a
chosen representative $G$ of this germ, the predicate $\lambda z.(G\mathrel{\Gamma_e}G_z)$ presents the original
class. Applying $S$ to this one input returns the same member for all its presenters. A derivation from RC of
transversality for $\Gamma_e$ would therefore settle the full schema by type substitution.

Vicinity gives a sharp benchmark for this graph test. Under Vicinity, $R_3$ suffices. For true $q$ the individual
predicate $\lambda z.(q\land z=x)$ encodes $(q,x)$, so a $T_2$ predicate encodes the relevant part of a graph.
Apply the Vicinity theorem to equivalence of these codes, using the membership choice on $T_2$ supplied by $R_3$.
Relative to $\mathsf{ZF}+\mathsf{AD}_{\mathbb R}$, a Cantor-group action satisfies Vicinity and $R_2$ while
$\Gamma_e$ has no transversal. Use two individuals and locally constant profiles on $2^\omega$. The carriers
through $T_2$ are real-codeable, so real determinacy gives the required uniformizations. Write $p_n$ for the
cylinder of $n$ initial zeros. For a true clopen $q$, read the bit at the least $n$ with $p_n\le q$. At $p_n$ this
reads precisely bit $n$, and shrinking $q$ can only increase its index. Two resulting graphs agree on a tail
exactly when their sequences differ at finitely many bits. A transversal would select representatives for this
last equivalence, contradicting the Baire property under determinacy. Individual TC holds in this two-individual
example. The lower bound concerns $\Gamma_e$, whose elements have higher type.
[Vicinity proof](https://github.com/zwlgzwlg/Logical-Maps/blob/4ee7566427f6438f420a29688fc22f1eeefa3aec/logical-maps/topics/classicism/writeups/vicinity-and-relational-choice-imply-transversal-choice.md)
· [Kechris on determinacy and uniformization](https://doi.org/10.1007/BFb0084971)

### Four requests suffice

Fix an admitted equivalence $E$. A *request* is an ordered pair $(x,y)$ in distinct classes. Give it two nonempty
internally finite menus, one in $[x]$ and the other in $[y]$. A partial transversal serves the request if it
contains anyone in either menu.

**Under full local RC, $E$ has a transversal if and only if there are two admitted menu assignments such that
every four requests can be served by one partial transversal.** The menus are fixed before the four requests are
given. The marking can be chosen after all four are known. There is no common bound on menu size. A transversal
gives singleton menus, so the substantive direction is sufficiency.

Here is the finite fact that carries the proof. Let a family of nonempty finite packets have a bound on the number
of pairwise disjoint packets. A largest disjoint subfamily gives a finite hitting set by taking its union. The
union of **all** minimum-size hitting sets is still finite. Indeed, fix one packet. Every minimum hitting set
contains some member $b$ of it, and its remaining members form a minimum hitting set for the packets omitting $b$.
Induction on the minimum size proves the claim. This argument uses internal finite induction. For an inhabited
family determined by the current class, the resulting nonempty finite row has the same rigid finite name at every
presentation of that class. Membership choice on that name marks the class.

Suppose now that $E$ lacks a transversal. Call a collection of classes *small* if an admitted partial transversal
covers it. For a represented numerically indexed family of small collections, RC chooses a covering partial at
each index. Using the mark at the least successful index covers the union. The numerical field needed here is
available in a counterexample by iterating membership choice on the complement of a rigid finite history of
distinct individuals. Exhaustion at a finite stage would already give a well-order and a transversal.

In a class $C$, call a nonempty finite $K\subseteq C$ protected if, outside a small collection of opponents, every
request from $C$ has its first menu meeting $K$. For some internal $k$, the opponents admitting a request with
first menu of size at most $k$ form a nonsmall collection. If they were small at every $k$, combining their covers
and adding one member of $C$ would give a transversal. Given $k+1$ disjoint protected packets, pool their
exceptional covers and take one such request outside the pool. Its first menu would have to meet all $k+1$
packets, an impossibility. The finite fact therefore supplies one partial $M$ marking every class with a protected
packet.

Apply the original membership selector to the people in classes missed by $M$, and call its answer's class $C$.
For any finite $K\subseteq C$, the opponents admitting a request whose first menu avoids $K$ form a nonsmall
family. Otherwise $K$ would be protected (with $K=\varnothing$, the opponents themselves would be small). Among
these opponents, those whose second menus on such requests have a finite hitting set form a small collection. The
finite construction above marks them by one partial with $C,K$ as parameters. Choose an opponent $D$ among the
remainder and take two requests with disjoint second menus. Start with $K=\varnothing$, then repeat with $K$ the
union of the first two central menus, excluding $D$ as well. The resulting four requests go from $C$ to two
distinct opponents. Each opposing pair forces at least one of its requests to be served in $C$. The two sets of
possible marks in $C$ are disjoint. This contradicts the four-request condition.

For this three-class configuration there is an exact test. A marking exists if either opposing pair has
intersecting menus on its own side, or a central menu from the first pair intersects a central menu from the
second. A shared opposing mark serves its entire pair and leaves two requests that can be served at opposite ends.
A shared central mark leaves at most one request at each opponent. Conversely, disjoint opposing menus on both
sides force a common central mark. The open inference is constructing an assignment that passes on *every*
quadruple. One sufficient condition allows the requests themselves to have finite nonempty rows of labels. For
each label suppose one partial covers the first endpoint classes of all requests carrying it. Suppose also that
every four requests share a label when each may be read in either orientation. RC chooses a partial for each
literal label. Collect its marks at the corresponding endpoints to form the menus. The partial for a common label
serves the four. Obtaining the admitted labels and their coverage from RC remains open. A separate conditional
example allows a reporter comparing two inputs to avoid the finite lists that each input submitted before seeing
its partner, on all four pairings of two inputs per side. That obstruction concerns prediction of the reporter's
own class. The four-request condition allows any of the listed people to serve.

### Changing the model and testing counterexamples

**Guarded interpretation.** If the unrestricted implication fails, there is a model of Modalized RC with a single
individual equivalence lacking a transversal at every accessible site. Retype a failed equivalence on any sort as
one on individuals. For finitely many required selector laws take as a true guard $p$ their conjunction with the
assertion that $E$ is an equivalence lacking a transversal. Retain the addresses where $p$ holds. Normalize
individuals by the identity and relations recursively by

$$
N(F)(\bar x)=p\land F(N\bar x).
$$

Use the images as the new typed domains, including for arguments first available at later sites. The admitted
current rows on tuples of individuals are preserved at retained sites. Each of the chosen selectors works there on
normalized inputs after its output is projected by $N$. In detail, a normalized input $P$ has
$P(x)\leftrightarrow P(Nx)$ at every retained address, so projecting the selected member preserves membership.
Quantifiers in the interpretation range over the fixed points of $N$, and a box checks all retained continuations,
even when their arrows factor through a discarded address. Compactness supplies the full modalized schema with
persistent failure. Adjoining a predecessor whose current rows are unrestricted and whose future components are
supplied by this model gives a second root with Modalized RC and local TC from which the original failing site is
accessible. Together with the map's positive implications these constructions give the same **validity** to
seventeen Choice questions in the November 27 snapshot. For example, a proof that Modalized RC implies *possible*
individual well-ordering would settle the original local question.
[Map snapshot](https://github.com/dkodsi/Logical-Maps/tree/29780df0a4dbc970a96d79ef19cd112c2d1d2051/logical-maps/topics/classicism)

The November count comprises the following seventeen sequents. Each listed conclusion gives a separate sequent.
$\mathrm{Tr}$ is Sun's Transversal for current coextension, $\mathrm{IC}$ is Intensional Choice, $\mathrm{MRC}$ is
Modalized Relational Choice, and $\mathrm{MWO}$ is Modal Well-Ordering. A box on a schema boxes each instance.

| Premises | Conclusions |
| --- | --- |
| $\mathrm{RC}$ | $\mathrm{TC},\ \mathrm{Tr}$ |
| $\Box\mathrm{RC}$ | $\mathrm{TC},\ \mathrm{Tr},\ \Box\mathrm{TC},\ \Box\mathrm{Tr}$ |
| $\mathrm{MRC}$ | $\mathrm{TC},\ \mathrm{Tr},\ \Box\mathrm{TC},\ \Box\mathrm{Tr},\ \mathrm{MWO}$ |
| $\Box\mathrm{RC}+\mathrm{IC}$ | $\mathrm{MWO}$ |
| $\Box\mathrm{RC}+\Box\mathrm{IC}$ | $\mathrm{MWO}$ |
| $\mathrm{MRC}+\mathrm{TC}$ | $\mathrm{MWO}$ |
| $\mathrm{MRC}+\mathrm{Tr}$ | $\mathrm{MWO}$ |
| $\Box\mathrm{RC}+\mathrm{TC}$ | $\Box\mathrm{TC}$ |
| $\Box\mathrm{RC}+\mathrm{Tr}$ | $\Box\mathrm{TC}$ |

For the positive direction a proof of any TC instance uses finitely many RC instances. Discharge them and
necessitate the theorem to obtain the corresponding boxed implication. The map implications to Transversal and to
Well-Ordering, and the implication from necessary Well-Ordering plus Intensional Choice to Modal Well-Ordering,
then yield all the displayed conclusions. For the negative direction the necessarily failing model witnesses the
six implications with unboxed $\mathrm{TC}$ or $\mathrm{Tr}$ as conclusion. Its predecessor witnesses the four
implications with one of these principles as an extra premise. Both witness the other seven.

**Frames.** On a partially ordered frame (one arrow for each ordered pair of comparable sites), local membership
choice at $X$ and failure of TC at $X$ force either an infinite antichain or a chain of order type $\mathbb Q$. In
the guarded failing model, Vicinity fails on every further guarded region. Thus a true $q$ at its root becomes
impossible somewhere accessible. The $q$-true region and a region where $q$ is impossible can both be guarded
again, and no site in the second can reach the first. Repeated splitting gives markers indexed by $\mathbb Q$ with
no reversed comparisons. Colour a pair by whether its markers are incomparable. The Erdős–Rado partition theorem
gives the asserted antichain or rational chain. This excludes scattered partially ordered futures without infinite
antichains even when the higher domains are restricted.
[Erdős and Rado, Theorem 4](https://www.cs.umd.edu/users/gasarch/TOPICS/canramsey/ErdosRado2.pdf#page=11)

**A symmetry test.** Start with a sufficiently saturated elementary extension of the current typed structure of a
counterexample. Include the term operations, current truth, its bad individual equivalence $E$, and a named
membership selector at every output type. Some class $D$ has no element algebraic over these constants and the
class itself. Indeed, to say a formula over the class singles out between one and $k$ people in it is a
first-order test on a presenter, for each standard finite $k$. If such tests covered all classes, saturation would
give a finite subcover. At each class take the first applicable test. The rigid union of the haecceities of its
finitely many solutions is the same name at each presentation. Membership choice on these names would give a
transversal. Name $D$ as a unary predicate. Duby's theorem gives an elementary extension with an automorphism $s$
all of whose orbits on nonalgebraic elements are infinite. Naming $D$ adds precisely the definability of its class
parameter, and finite definable sets acquire no new solutions in an elementary extension. Hence $s$ preserves $D$
and acts on it with only infinite orbits. Take a countable elementary substructure in the language with
$s,s^{-1}$.
[Duby, *Automorphisms with only infinite orbits on non-algebraic elements*](https://doi.org/10.1007/s00153-002-0146-y)

To make $s$ an actual root arrow, embed the resulting fibre $H$ elementarily by $i$ into the root of a countable
action. This is compactness applied to the elementary diagram of $H$ and the original action theory over their
common root theory. Adjoin a fresh root with fibre $H$, loops $s^n$, and exits $h i s^n$ where $h$ ranges over old
continuations. Use the old action on all other objects. Each new arrow preserves the term operations. The
unshifted exits already distinguish every pair of unequal relation names, including distinctions witnessed on
fresh target tuples. Thus the category gives a C action by the intensional-category representation theorem.
Conjugation by $s$ at the new root and identity at the old objects acts on the whole category. Conversely, if such
a full-RC action had a transversal, applying the fixed higher membership selector to the invariant whole property
of transversals would yield a fixed transversal. Its unique member in $D$ would be fixed.
[Bacon and Dorr, *Classicism*, Proposition 3.22](https://andrew-bacon.github.io/papers/Classicism.pdf#page=72)

**Why a necessary selector forces growth.** Fix a necessarily correct membership selector $S$ for $X$ and call a
site bad if $X$ has no admitted well-order there. On bad sites consider all internal well-orders on fields in $Xt$
with these hereditary properties. Membership and strict order persist between bad sites. Each strict predecessor
segment is weakly inextensible there: any admitted test necessarily holding of each of its current elements holds
of every element of the segment at every later bad site. At a position $i$ enumerate a new $X$-member with $S$ on
the complement of the earlier outputs, masking that input to empty away from bad sites. Here is why this recursion
gives an admitted graph, even on new indices. Let $\Phi(A)$ be the successor rule on a proposed history $A$. Call
$A$ good through $i$ if it obeys the rule through $i$ at every later bad site, including the present one.
Induction on $i$ proves that any two good histories agree there: weak inextensibility of the strict cut promotes
agreement at its old positions to agreement throughout the later cut, so the two masked inputs are whole-equal.
Let $V(i,x)$ hold when some good history through $i$ outputs $x$ there. For existence induct on $i$ again. If each
earlier position has a good history throughout the bad cone, cut inextensibility gives this also at all fresh
earlier positions. Uniqueness shows $V=\Phi(V)$ on these earlier rows throughout the cone. Consequently $\Phi(V)$
is good through $i$, proving the step. Every prefix misses an $X$-member, since a surjection from a well-order
would well-order $X$ by least preimages.

Code each position by the whole $Xt$-predicate of its earlier outputs, again empty away from bad sites.
Initial-segment isomorphism between positions persists: induct through their matched predecessors and apply weak
inextensibility to the test “has a match in the other cut” on **both** cuts. At every bad continuation the
admitted matching then covers both cuts. The same induction applied to the recursion shows that matched positions
have whole-equal prefix codes, while strictly ordered positions have properly nested current rows. The field $W$
of all such codes, ordered by their represented cuts, is itself one of the admitted well-orders just considered.
Below any code presented by $i$, all codes are exactly those of its predecessors. This supplies least elements of
admitted subrows and proves weak inextensibility of that cut by pulling tests back along the coding map. If the
*entire* field of $W$ were weakly inextensible everywhere on the bad cone, adjoining the unused label $X$ as a top
would give another qualifying clock. The code of that top would identify all of $W$ with a proper initial segment
of itself. Hence at some bad site a test necessarily accepts every old position but fails at a position at a later
bad site. Weak inextensibility of each strict predecessor segment places this new position above the images of
**all** the old ones. Transport on positions, understood as initial segments up to admitted isomorphism, is an
increasing injection, independently of the selector used to code them. For a growth arrow $g$, an arrow $h$ with
$ghg=g$ would give $hg=1$ and then $gh=1$ on positions by injectivity, contradicting the new position. Thus
regular one-object monoids cannot realize this modalized countermodel.

**A purely propositional target.** It suffices to show that local RC at the purely propositional types gives an
admitted current well-order of $t$. In a phase interpretation, let old individuals index phases and let an old
unary predicate $P$ be a new proposition, true at phase $i$ just when $P(i)$. Abstracting over the extra phase
argument interprets the higher types. Old membership selection supplies local RC on the resulting inputs. The
ideal of predicates with empty old current extension identifies two literal predicates modulo their symmetric
difference exactly when they have the same extension here. A well-order of the new proposition names picks a least
presentation of each class row. Old membership choice on these presentations gives the missing transversal.
Conversely a counterexample to pure well-ordering under pure RC expands using a singleton individual type. Full TC
would well-order $t$ by the map's implications through Zorn's Lemma. Starting with an equivalence that holds
necessarily, a related interpretation retains only phase rows saturated under it. At a specified phase the old
selector can be applied to the relation specialized to that phase and extended constantly across phases. This
proves local RC at each chosen phase. Each old class then has a name that continues to denote an atom. One
admitted roster giving each current atom a nonempty internally finite fibre of *literal names* suffices by rigid
finite choice. An old transversal supplies a roster with singleton fibres.

The associated Boolean mixing question asks for one thin element of full support. Let $I$ be an admitted proper
Boolean ideal of scalar names and let an admitted operation induce a monadic Boolean closure $L$ on the current
quotient $t/I$. Assume that for each admitted scalar predicate $U$ the classes $[u]$ of its current members have a
supremum in the quotient. An element $a$ is thin if $L(a\wedge u)\wedge L(a\wedge\neg u)=0$ for all $u$. In the
partition interpretation this means that $a$ marks at most one member of each class, and $La$ describes the
classes it meets. Suppose the supports of thin elements are dense among nonzero $L$-closed elements. A covering
family of thin witnesses with an admitted well-order on its literal indices suffices. Remove the union of earlier
supports from each support in turn, restrict its thin witness to the resulting piece, and take the represented
join. It is thin on each piece and has support $1$. Producing a single full-support witness from local RC and the
density hypothesis alone remains an equivalent validity question.

**A limit on the tower argument.** For an equivalence $E$ and a membership policy $S$, advance a currently partial
predicate by adding the policy’s choice from its missed classes, if any. Order these predicates by whole
inclusion. If the tower of stages has a least upper bound $m$ among the currently partial predicates, the
Bourbaki–Witt tower argument gives $\operatorname{advance}(m)\le m$. A missed class would force a new mark outside
$m$, so $m$ is a transversal. The example below tests this bound for equality.
[Bourbaki–Witt for admissible chains](https://github.com/zwlgzwlg/Logical-Maps/blob/4ee7566427f6438f420a29688fc22f1eeefa3aec/logical-maps/topics/classicism/background/relations.md#L240)

### Why an accessible fixed point need not give a bound here

Write $W$ for $\forall p\, .\,\Box_5p\to\hat{\hat\Box}p$ and $V$ for Vicinity. In ZFC there is a C model whose
root satisfies full local Relational Choice, Transversal Choice, $W$, $\Diamond V$ and $\Diamond W$. For equality
on individuals, **every root membership policy has a tower without a least whole upper bound**. One and the same
policy has a tower supremum at an accessible classical point. The example separates these modal assumptions from
the tower-bound criterion. All three proposed implications to Transversal Choice remain open.

**The tower.** A membership policy $S(P,x)$ is total and single-valued on predicate entities here and picks a
member whenever the current extension is inhabited. For equality the residual of $F$ is $\neg F$. Start at
$F_0=\bot$ and apply $F\mapsto\lambda x\, .\,Fx\lor(\neg Fx\land S(\neg F,x))$. The tower is the least admitted
current family closed under this operation and under existing suprema of admitted chains, including the empty
chain. Bounds use *whole inclusion* $F\le G$, meaning inclusion at every accessible address on all individuals
there. For equality every current predicate is partial.
[Tower definition](https://github.com/zwlgzwlg/Logical-Maps/blob/4ee7566427f6438f420a29688fc22f1eeefa3aec/logical-maps/topics/classicism/lean/Classicism/Background/BourbakiWitt.lean)

**The model.** Use the map’s
[iterated ultrafilter fronts](https://github.com/zwlgzwlg/Logical-Maps/blob/4ee7566427f6438f420a29688fc22f1eeefa3aec/logical-maps/topics/classicism/writeups/iterated-ultrafilter-fronts.md),
with the following changes. The root has an uncountable set $A$ of individuals. At each internal node of a
well-founded tree choose an axis $i\in\mathbb N$. Its children $(i,k)$, $k\in\mathbb N$, are measured by a fixed
free ultrafilter on $\mathbb N$. A front $T$ carries the resulting iterated ultrafilter on its leaves. Arrows
graft further fronts on the leaves. Individuals are stationary along each word before taking the ultrapower. Add
one exit from every front to a common classical one-individual terminal object. Composition with any old arrow
gives the same exit.

Inductively an old root predicate entity is specified by its terminal extension and a table $s\mapsto X_s$ of rows
on tuples of root entities of its argument types. Require $X_s$ to depend on the subword on some finite set of
axes, in its original order. For propositions the rows are truth values. Identify tables with equal terminal data
whose rows agree on almost every leaf of each front. At $T$ take the full ultrapowers of these root carriers.
Refinement uses sections $X^u_v=X_{uv}$, retaining terminal data. The exit reads the almost-everywhere constant
terminal value, which exists because each terminal type is finite.

The front substitution proof applies with this support restriction. If almost everywhere agreement fails for
sections on a positive set of leaves, graft one distinguishing test front at each such leaf. This contradicts
equivalence of the original tables. Unequal old rows likewise give a distinguishing tuple in a further ultrapower,
and unequal terminal extensions are distinguished at the exit. To abstract a formula at word $s$, evaluate its
body on the shifted parameters and each tuple of local arguments. These parameters depend only on the projection
of $s$ to the union of their finite supports. The quantified local carriers are fixed, so this is an admitted
table. Its terminal component is the ordinary terminal interpretation on the terminal parameter values. Section
composition and Łoś’s theorem give term evaluation at every front, including fresh quantified arguments. This
verifies C. Taking a constant table realizes *every* material current row at the root, also at the graph types.
Metatheoretic choice therefore supplies root RC and TC at every allowed type.

For a true scalar $p$ supported on $I$, let $q_I$ mean that no letter on $I$ has occurred, with false terminal
value. If $q_I$ is possible at a front, almost every leaf there has avoided $I$, since extensions cannot erase a
letter. At those leaves $p$ has its root truth. Thus $q_I$ is true and $\Diamond q_I\le p$, giving $\Box_{\ne}p$.
The C inequalities $\Box_5p\to p$ and $\Box_{\ne}p\to\hat{\hat\Box}p$ yield $W$. The classical terminal satisfies
both $V$ and $W$. Vicinity fails at the root itself, since any proposed true witness on $I$ remains true at a
one-step front on $i\notin I$, where the root truth $q_{\{i\}}$ has become impossible.
[Modal inequalities](https://github.com/zwlgzwlg/Logical-Maps/blob/4ee7566427f6438f420a29688fc22f1eeefa3aec/logical-maps/topics/classicism/background/varieties.md)

**Deleting one fresh individual.** Fix any root policy $S$. Its ordinary finite iterates $F_n$ have
representatives supported on the same finite axes as $S$. Their current rows are $\{a_0,\ldots,a_{n-1}\}$ for
distinct $a_k$, by the root policy law. Let $B$ be any whole upper bound. Choose $I$ supporting both $B$ and $S$,
and take $i\notin I$. At words avoiding $I$ whose first axis-$i$ letter is $(i,k)$, delete $a_k$ from the row of
$B$. Keep every other row and its terminal extension. The resulting $B'$ is admitted on $I\cup\{i\}$ and is
strictly smaller. Indeed at the one-step $i$-front the ultrapower individual $[k\mapsto a_k]$ belonged to $B$ and
has been deleted.

For fixed $n$ the deletion could affect $F_n$ only where the first $i$-letter has $k<n$, because the modified
words have the root row of $F_n$. Such leaves are null on every front. At the first $i$-node just finitely many
children qualify, and nodes on other axes preserve nullity by well-founded induction. Hence $F_n\le B'$ for every
$n$. No upper bound is least.

The set of the literal $F_n$ is itself an admitted current family. A nonempty subfamily bounded in $n$ has a
largest member, and an unbounded subfamily has the same upper bounds as the whole sequence. The empty subfamily
has supremum $\bot$. This family is therefore closed, and every closed family contains its finite iterates. It is
exactly the tower. Its current union is countable and misses individuals of $A$, although $A$ itself is an
admitted transversal for equality. For the same-policy assertion, give a constant root policy table any valid
terminal policy as its terminal component. Its terminal tower reaches the sole individual in one step. The
deletion argument applies to this policy at the root too.
