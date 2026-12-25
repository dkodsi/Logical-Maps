# Witnesses, recurrence and Boolean intervals in C

## 1. Supported witness cones

Choose an infinite cardinal $\kappa\geq |\Sigma|$ and a set $G$ of cardinality greater than $\kappa$. Let $M=G^*$, writing composition right to left. Objects $r,s$ each have endomorphism monoid $M$. The other arrows are $dw:r\to s$ for $w\in M$, with $md=d$ for every target endomorphism $m$. There are no arrows back. The individual domains have respectively one and two elements, with trivial endomorphism actions and $d$ selecting one target individual.

Use extension profiles as in *Eventually stationary entrance to the full successor action*, with a different restriction. Inductively on types, a relational entity has a row of target argument tuples at each outgoing arrow, with $(uF)_v=F_{vu}$. Require at every shift $u$, including the identity,
$$
|\{g\in G:g(uF)\ne uF\}|\leq\kappa,
$$
using the generators of the codomain of $u$.

The restriction is hereditary under transport. First interpret the pure language. At any shift, outside the union of the exceptional sets of the finitely many transported parameters, every generator fixes the parameter tuple and hence the entire term table. This proves closure by the compositional transport clauses, including for abstractions evaluated on all local arguments and quantifiers ranging over the whole local domain. Slicing and reassembling tables gives beta and eta. Arbitrary current tests are available by repeating their extensions on endomorphisms and using empty exit rows. Thus Leibniz identity is literal identity. Agreement at every observation verifies the abstraction rule for H-equivalent bodies. These are the required C checks.

Every nonzero profile splits. Choose an occupied arrow $u$ and a generator $g$ fixing the profile, different from the first source move of $u$ if there is one. Both $u$ and $ug$ are occupied. The proposition marking precisely the arrows whose first move is $g$ is admitted: only $g$ is exceptional at the identity, and after a first move its shifts are constant. For exit arrows the test uses the initial source word. Intersecting with this proposition and its complement gives two nonzero parts. There are therefore no atoms at either object, at any relational type. Every nonzero profile is instantiated at some observation, so there are no self-atoms either, necessarily.

There are at most $\kappa$ witnessed-possibility instances. For each with true existential antecedent at $r$, choose an actual witnessing tuple and reserve a different source generator. Prescribe the transport of each displayed constant at this generator to be the corresponding chosen entity. Individual prescriptions are automatic.

For each relational constant, read a path from its first move, discarding source generators without a prescription for that constant. At the first prescribed generator use the chosen profile on the remaining path; if none occurs use the empty row. This defines the exit rows as well. Unprescribed generators fix the profile, prescribed shifts satisfy the restriction by construction, and exit shifts are fixed by all target generators.

Interpret constants on histories from $r$ by transporting these root values. Pure satisfaction depends only on the endpoint and the transported assignment. The term-closure argument applies with constants as additional parameters. Every reserved generator thus witnesses its instance, simultaneously for the schema.

For a relational constant $c$, take the pure property saying that there are at least two individuals, the relation is instantiated, and possibly it is not instantiated. At $s$ use the complement of a first-generator cone as the instantiation pattern. This gives a possible witness. The individual guard fails at every source observation, and every exit image of $c$ is fixed by all target moves. Thus the property is not possibly true of $c$.

## 2. Propagation of irrecoverability

Write $I$ for irrecoverability. The following argument uses only S4 reasoning with propositional parameters and ordinary higher-order abstraction. Language about a later point abbreviates reasoning under a diamond; all parameters already chosen are retained under the modalities. A locally quantified witness is used only within its own modal context unless explicitly transferred by the schema.

Put
$$
L(p)=\exists q\,[q\land\Diamond(\neg p\land\Diamond(p\land\Box\neg q))],
\qquad B(p)=p\land\Box(p\to L(p)).
$$
Thus $I$ says that every true $p$ can be true with $\neg L(p)$, and $\neg I$ is equivalent to $\exists p\,B(p)$. Call a point with $P\land\neg L(P)$ a settling point for $P$.

For any propositional expression $A$ define
$$
W_A=\forall q\,[q\to\Box(\Diamond A\to\Diamond q)].
$$
In words, every present truth remains possible wherever $A$ is still possible. We use two elementary observations.

* If a settling point for $P$ has the property that every later point satisfying $\Diamond A$ has a continuation satisfying $\neg P$ followed by $P$, then it satisfies $W_A$. Indeed, any truth at the settling point is possible at that return to $P$, hence possible already at the intervening point.
* Necessarily equivalent future possibility tests $\Diamond A$ and $\Diamond A'$ give the same $W_A$ and $W_{A'}$. In particular this applies throughout any cone where $A$ and $A'$ necessarily agree.

For a parameter $Z$ put
$$
K(Z)=Z\land\Box\bigl(Z\to(\neg W_Z\land\Diamond(W_Z\land\Diamond Z))\bigr).
$$
We first prove, locally,
$$
I\to\forall Z\,W_{K(Z)}. \tag{1}
$$
Fix $Z$ and abbreviate $K(Z)$ by $K$. At any $K$ point, $K$ and $Z$ agree throughout its future by transitivity. Consequently
$$
K\to\neg W_K\land\Diamond(W_K\land\Diamond K).
$$
Suppose $\neg W_K$ at the initial point. Then $\Diamond K$, so $P=\neg W_K\land\Diamond K$ is true. By $I$ take a settling point for $P$. From any subsequent point with $\Diamond K$, go to $K$, then to $W_K\land\Diamond K$, then to $K$ again. The last two points give $\neg P$ followed by $P$. The first observation gives $W_K$ at the settling point, a contradiction. This proves (1).

Possibly witnessed possibility supplies the following transfer for any pure one-parameter formula $F$:
$$
\Diamond\exists p\,F(p)\ \to\ \exists p\,\Diamond F(p). \tag{2}
$$
A propositional constant suffices directly. For a constant of arbitrary relational type use $F(\exists\bar x\,X\bar x)$ instead: the constant abstraction with body $p$ realizes every propositional value as an instantiation proposition, by nonemptiness of the argument types. The empty argument list gives the propositional case.

Assume $I$ and suppose $\Diamond\neg I$. By (2) choose $p$ with $\Diamond B(p)$, and write $B=B(p)$. At every $B$ point there is a continuation with $\neg p$ followed by $B$, retaining the boxed condition in $B$. Moreover $B\to\neg W_B$, since the witness to $L(p)$ is lost at that return to $B$.

Initially $\neg B$ by $I$. Apply $I$ to $P=\neg B\land\Diamond B$. At its settling point $y$, every subsequent point with $\Diamond B$ can reach $B$ and then $\neg p\land\Diamond B$. These give $\neg P$ followed by $P$. Hence $W_B$ holds at $y$. Applying $W_B$ there to the truth $W_B\land\Diamond B$ gives
$$
\Box(\Diamond B\to\Diamond(W_B\land\Diamond B)). \tag{3}
$$

From $y$ go to a $B$ point $b$. There choose $q$ true with a subsequent return $b'$ to $B$ satisfying $\Box\neg q$, using $L(p)$. At $b$ form the single proposition
$$
Z=\Box\neg q\land\Diamond B\land\neg W_B.
$$
At $b'$ it holds, whereas at $b$ it fails. At $b$ also $\neg W_Z$, since $q$ is lost at $b'$.

Throughout the future of any $Z$ point, $B\to Z$ by $B\to\neg W_B$ and persistence of $\Box\neg q$, while $Z\to\Diamond B$ by definition. Thus the possibility tests for $Z$ and $B$ agree throughout that future, and so do $W_Z$ and $W_B$. By (3), each such $Z$ point satisfies $\neg W_Z\land\Diamond(W_Z\land\Diamond Z)$. In particular $K(Z)$ holds at $b'$. Furthermore, throughout the future of $b'$, $\Diamond Z\land\neg W_Z$ implies $Z$.

Set $J(Z)=\neg Z\land\Diamond Z\land\neg W_Z$. We have proved the possibility of a witness to the pure formula
$$
F(Z)=J(Z)\land\Diamond(K(Z)\land\Box\neg J(Z)).
$$
By (2) choose a present parameter $Z$ with $\Diamond F(Z)$. But (1) gives $W_{K(Z)}$ here. Apply it to the present truth $\Diamond J(Z)$. The possible $K(Z)$ point with $\Box\neg J(Z)$ contradicts the resulting possibility of $\Diamond J(Z)$ there. This proves $\Box I$.

## 3. A group entrance

Take only the identity at $r$, the group $(\mathbb Z,+)$ at $s$, and arrows $h_i:r\to s$ with $mh_i=h_{m+i}$. Use one individual at $r$, two at $s$, trivial group action and the same individual map at every exit. Use full extension profiles throughout, interpreting relational constants by top and individual constants by the selected individual. The table verification of C in Section 1 applies without a support restriction.

At every relational type the target domain has cardinality at least continuum, by independently choosing the empty or full extension at each integer. A root entity consists of a current extension and a target component. Choose continuum many with distinct target components. They remain distinct under every arrow because group shifts are bijections.

Use these codes for disjoint copies of $\mathbb N$ and $\mathcal P(\mathbb N)$ with ordinary successor and membership. Give the four structure relations precisely the direct images of their current extensions at every arrow. Subsequent rows are again exact images by composition. These give persistence and inextensibility at every observation: every necessary test of the current members accepts their images. The codes are necessarily distinct, and every local subset and relation is available, so the structures satisfy the full real-structure conditions necessarily. At individual type the antecedent of Analytic Necessitism is impossible.

For Forcing Possibilism use the finite-table argument of *Mathematical Possibilism and Functional Choice without Barcan*. Bound the inductive ordinal carrier by profiles whose current ordinal test is extensional in the supplied field and relation extensions and whose exits use one common extensional table on the two-element domain. There are finitely many such whole profiles. Zero and restricted-initial-segment successor preserve the class. A rigid family currently contained in it has finitely many members. Its necessary extension is precisely their transported list: persistence gives inclusion, and the finite disjunction of their haecceities gives the reverse inclusion by inextensibility. The limit therefore conjoins a finite list of ordinal tests with well-ordering and again uses a common exit table. The bounding class is an admitted current predicate, so induction bounds the benchmark by a finite cardinal.

Every infinite current carrier contains a countably infinite subcollection above this bound. Its strictly smaller subcollections are finite, and full current coding graphs supply their powers, including all nonrigid subcollections. Revised-small carriers are therefore finite. The scalar algebra is the powerset of the identity and the integer-indexed exits. A proposition with $k$ positions realizes the Boolean algebra with $k$ atoms as its interval, including the trivial case $k=0$.

The pure sentence saying there is exactly one individual is true at $r$ and impossible at $s$. Thus pure B fails.

## 4. Free identities and isolated Boolean intervals

Use three distinguished root individuals and a separate root individual for each individual constant of $\Sigma$. Write $D$ for this set. Choose an infinite cardinal $\kappa$ bounding both the term language with infinitely many additional variables of each type and the set of Boolean truth tables on pairs of binary-relation and unary-field extensions on $D$. Put
$$
\kappa_0=\kappa,\qquad \kappa_{n+1}=2^{\kappa_n},\qquad L=\sup_{n<\omega}\kappa_n.
$$
Take a set of representatives of all nontrivial complete Boolean algebras of cardinality below $L$.

### Auxiliary coordinates

The free coordinate $T$ consists at each type of open terms modulo C$(\Sigma)$-provable identity, with additional variables available as names. Use capture-free substitution, well defined by substitutivity of identity, with fresh names for binding. Agreement identically on all argument classes gives identity of functions by applying to fresh variables and using eta. Logical operations and quantifiers are the corresponding term operations. This coordinate is used for identities, not as a two-valued satisfaction relation.

For each representative $B$ use a coordinate with one individual, truth domain $B$ and all functions on argument domains with values in $B$ at relational types. Use Boolean operations, arbitrary meets for universal quantification, and ordinary function abstraction and application. Leibniz equality is crisp literal equality since singleton characteristic functions are available. Relational constants denote top.

These Boolean interpretations validate the H calculations with value one: Boolean propositional reasoning is sound, universal instantiation is meet elimination, generalization uses the meet of all instances, and crisp equality permits substitution. Conversion and substitution hold as function equations. Thus H-equivalent bodies have identical values at every assignment and yield literally equal abstractions. No existential join need be attained.

### The current interpretation

Project the three distinguished individuals to one fresh individual name in $T$, and the individual corresponding to each signature constant to its own name. Project all individuals to the unique individual in each Boolean coordinate.

At every relational type take the full product of an arbitrary current extension on root argument tuples and one entity in each auxiliary coordinate. A relational constant has its own class in $T$, its specified Boolean interpretations and an arbitrary current extension. Individual constants denote their corresponding root individuals.

Application uses current slicing and coordinate application to projected arguments. Abstractions have their usual current extensions and the auxiliary denotations computed with projected parameters. Quantifiers have ordinary current truth conditions over the whole root domain and auxiliary quantifier values elsewhere. Substitution follows inductively, including binding by fresh names in $T$. Beta and eta hold coordinatewise. Actual singleton tests distinguish unequal whole entities. The current logical clauses validate H, and the abstraction rule holds in the auxiliary coordinates by the Boolean verification and C-provability in $T$. This gives C; in particular root necessity tests literal identity with top.

Every closed signature term projects to its own class. Hence every unprovable closed signature identity is false. The pure schema follows too, since fresh variables can replace the additional signature constants in a proof of a pure identity.

### A cardinal bound on the ordinal benchmark

Consider ordinal entities with an extensional current table on the relation and field extensions, arbitrary $T$ coordinate, and Boolean coordinates given by one common finite Boolean truth table on the singleton relation and field bits, evaluated in the respective algebras. There are at most $\kappa$ such whole entities. This class is an admitted current predicate.

Zero and successor preserve it. At the Boolean coordinates the extensional well-order and initial-segment calculations are Boolean polynomials. Quantifying over a field or relation bit in such a calculation reduces to its two crisp values, since
$$
f(b)=(b\land f(1))\lor(\neg b\land f(0)).
$$
This also handles the subfield tests in well-ordering.

For a rigid family currently contained in the class, its membership function in each Boolean coordinate is exactly the crisp characteristic function of the projected current members. Persistence gives value one on each image. Conversely, use a root test with full current extension, top in every other coordinate and that characteristic function in the chosen coordinate. This admitted test necessarily accepts every current member. Inextensibility gives the required upper bound.

The ordinal limit therefore conjoins the well-order test with precisely the tables represented by the current members. Only finitely many different Boolean tables occur, so this is again one common table. The current limit is extensional in the supplied field and relation; the free coordinate is unrestricted. Induction now bounds the benchmark by $\kappa$.

Every carrier of cardinality at least $L$ contains a subcollection of size $L$ strictly above the benchmark. For every smaller cardinal $\mu$, $2^\mu<L$, so the entire powerset of each smaller subcollection can be coded by a strictly smaller subcollection of this same carrier. All current subsets, injections and coding graphs are admitted. Thus every revised-small carrier has size below $L$.

For a representative $B$ choose the proposition having top in its $B$ coordinate and bottom everywhere else. Its interval is exactly $B$. Indeed the implication-to-top test forces every other Boolean coordinate and the current bit to bottom; in $T$, provable identity of $q\to\bot$ with top implies provable identity of $q$ with bottom by classical propositional identities. The remaining coordinate has exactly its Boolean order. The trivial algebra uses bottom itself. Arbitrary current graphs supply the relational isomorphisms, proving Forcing Possibilism.

### Failure with individual parameters

Choose two distinguished individuals and use the pure formula
$$
P(x,y)=(x\ne y)\land\Box(x\ne y).
$$
It is consistent, as witnessed by a full identity-only model with two distinct individuals. At the root the second conjunct is false because the two projections agree in every auxiliary coordinate. In each auxiliary coordinate the first conjunct is bottom, including in $T$ by reflexivity of the common name. Thus the whole proposition is literally bottom, not merely currently false.

The chosen individuals are actually distinct and neither denotes any individual signature constant. This refutes both Possibility+ schemas.
