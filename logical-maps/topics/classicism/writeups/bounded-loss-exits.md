# Bounded losses with freely assignable exits

We construct a point satisfying signature Possibility+, Tame Rigidity, Rigid Power and Weakly Rigid Power, but not Transversal. The important distinction is between the sites of the core and the values assigned to them at an exit. A loss bounds the sites on which a transported entity depends. It does not bound the values available for testing that entity at an exit.

## The exit algebra

Start with the signature Possibility+ point of [Partial class isomorphisms with a Cantor family of pinned-substitution entrances](partial-class-isomorphisms-with-atomless-maximalist-exits.html). We use its infinite individual domain and its signature Possibility+ assertion.

Put an isolated predecessor in front of this point. Keep the individuals. At each relational type take pairs consisting of an arbitrary current extension on the new argument domains and an entire old entity. Application uses the current extension and old application on projected arguments. Abstraction takes the current extension of the body and its old abstraction with projected parameters. The propositional operations are componentwise, quantification using the full new domain at the current component and old quantification at the other. Identity compares whole entities currently and uses old identity on projections. Necessity currently means topness of both components, and projects to old necessity.

These prescriptions give the isolated absorbing-entrance interpretation: in particular abstraction commutes with projection, and equality of relations is equality of their whole profiles, not merely coextension here. Retain the prescribed old interpretation of the proposition name. Every required possibility survives in the old component. There is an actual atom $a$ with components true and old bottom. Consequently, for every tuple $b$, the test $a\land(\bar x=b)$ is nonbottom on an argument exactly when that argument is literally $b$.

View this interpretation as a many-sorted first-order structure, with current truth, application, logical operations, the abstraction operations with parameters, the name, $a$, and a designated default of each sort. Take an elementary extension $E$ realizing finite-tuple types over finite sets and homogeneous for finite partial elementary maps. For completeness, construct an elementary chain of length $\omega$, each succeeding stage saturated over sets of size at most the cardinality of the preceding stage and the language. Such extensions exist by successive realization of types. In the union a finite partial elementary map extends to an automorphism by alternately including whole stages in its domain and range, using the saturation of later stages. The union realizes the indicated types as well. No saturation cardinal assumption is needed.

Write $H=\operatorname{Aut}(E)$. We shall use the following consequence:

> If an admitted current extension in $E$ is fixed setwise by the stabilizer of a finite set $B$, and every member is fixed pointwise by that stabilizer, the extension is finite.

Indeed, add its defining entity to $B$. If the extension is infinite, the type of two distinct members agreeing on every formula over this enlarged finite parameter set is finitely satisfiable, by finite pigeonhole. Realization and homogeneity give an automorphism moving a member, a contradiction. This applies to tuples. The atom test and the signature Possibility+ instances transfer by elementarity. We use the whole intensional algebra $E$, including its logical operations.

## Sites, losses and assignments

Take infinitely many sites of each type, and a disjoint auxiliary set partitioned into infinitely many infinite classes. Let $G$ act by arbitrary permutations within each typed sort and by arbitrary permutations preserving the auxiliary equivalence relation. Core individuals are the individual sites together with a permanent default $d$. Units fix $d$.

The monoid $M$ consists of the units $G$ and the following lossy maps: a finite restriction of a unit together with a finite bound $B_m$ containing its range. A live input receives its image; a lost input receives the marked answer $\dagger B_m$. On individuals a lost input is transported to $d$.

Compose the live partial maps, and extend the action of $n$ to marked answers by

$$n(\dagger B)=\begin{cases}\dagger(nB)&B\subseteq\operatorname{dom}(n),\\ \dagger B_n&\text{otherwise}.\end{cases}$$

This gives a single bound for a composite with a lossy first map: if the second map kills a point of the first bound, use the second bound; otherwise use the image of the first bound. With a unit first map and a lossy second map use the second bound. These rules are associative. On a finite set of live inputs, until a loss one takes successive images, and at a loss one replaces the set by the losing map's bound. If the first map is lossy and no input of the set is lost, its image lies in that first bound; thus a subsequent loss on the image also kills a point of the bound. This verifies the composition rule on marked answers, and hence on original inputs as well.

Agreement on a finite pin $S$ means agreement of answers, including marks. It persists under left composition. To compute $nm$ on $S$ one needs from $n$ only its answers on the live images of $S$ and the bounds occurring in answers on $S$. Denote their union by $m_*S$. For lossy $m$ it is contained in $B_m$.

An exit index $q$ assigns to **every** typed site an arbitrary element of the corresponding sort of $E$, independently. Write $qm$ for the assignment obtained by reading $q$ on live images and the designated default on lost inputs. This is a right action: $(qn)m=q(nm)$. The action of $H$ on assignment values commutes with it. Send $d$ to the individual default at every exit.

## The interpretation

Inductively, a core relation $F$ has a current-extension table $A_F(m)$ on the full core argument domains, for $m\in M$, and a table $z_F(q)$ of whole $E$-entities of its type, for all assignments $q$. For propositions the current extensions are bits. Admit all pairs satisfying the following conditions for some finite pin $S$:

- $A_F(m)$ depends only on the answers of $m$ on $S$; $z_F(q)$ depends only on the values of $q$ on the typed part of $S$.
- $A_F(gm)=gA_F(m)$ for $g\in G$, and $z_F(hq)=h z_F(q)$ for $h\in H$.

The unit action on arguments is transport. Define transport and projection by

$$A_{T_nF}(m)=A_F(mn),\qquad z_{T_nF}(q)=z_F(qn),\qquad \pi_qF=z_F(q).$$

On individuals use the actions already specified. We have $T_mT_n=T_{mn}$ and $\pi_qT_n=\pi_{qn}$. A pin for $T_nF$ is $n_*S$: for the exit table only the live typed images are needed. In particular **every output of a lossy transport admits its bound as a pin**, including individual outputs. Individuals other than $d$ are pinned by their own sites.

Evaluate at the identity bit. At coordinate $m$ a fully applied relation uses $A_F(m)$ on the transported arguments; at $q$ use application in $E$ on the projections. Partial applications are the corresponding sections. Boolean operations act coordinatewise. Core quantifiers range over the entire core domain at each coordinate; exit quantifiers are the quantifiers of $E$. Identity at $m$ compares transported entities literally and at $q$ uses $E$-identity on projections. Necessity at $m$ tests topness of the entire transported proposition, and at $q$ uses necessity in $E$.

For abstraction with parameters, the current table at $m$ is the extension of the body with transported parameters and freely ranging core arguments. The exit table is the $E$-abstraction with projected parameters. These tables are pinned by the union of the parameter pins: agreement there gives identical transported parameters or identical projections, respectively. Change of bound variables under a unit proves current equivariance, and automorphism invariance of the interpretation in $E$ proves exit equivariance. Induction gives the transport and projection equations for every expression. In particular, in the quantifier step the bound variable ranges afresh at the coordinate in question, not merely over images of arguments; in the necessity step right translation supplies exactly the further table, and a unit reindexes the whole cone. Sections and abstraction therefore satisfy the application and abstraction laws, including at higher types. Whole-table equality agrees with necessary pointwise agreement, using the corresponding law in $E$. Current literal inequality can also be separated by the singleton predicate of either argument. These checks give the profile interpretation of C without any surjectivity requirement on a lossy arrow.

Give the proposition name empty current tables and its prescribed constant exit value. The latter is fixed by $H$. For each eligible individual tuple an assignment can send its distinct sites to distinct individuals of $E$, avoiding the default if the tuple includes $d$. The old signature Possibility+ instance makes the projected proposition nonbottom, hence the core proposition nonbottom. This includes sentences. Pure Possibility+ follows by conservativity of adding an uninterpreted name. For either language apply the sentence instance to the negation of an unprovable closed identity. Literal equality is preserved by all transports and projections, so possible distinctness implies current distinctness. This proves both Distinctness schemas.

## Exact images

Write $H_D$ for the finite disjunction of tuple haecceities of the members of a finite set $D$, with the empty disjunction bottom. We use weak inextensibility in its test formulation: whenever a test is possibly met by the relation, some current member possibly meets it. Weak persistence says that every current member necessarily belongs. Rigidity requires these conditions throughout the forward cone.

Let $F$ be weakly rigid, with pin $S$, and let $A=A_F(1)$. Choose an auxiliary site $i$ outside $S$. Use a test with bottom exit table, empty current extension whenever $i$ survives, and otherwise the extension of tuples not admitting the bound returned at $i$ as a common pin. This is an admitted equivariant table pinned by $i$, since pin admission is preserved under simultaneous unit translation. No transported tuple meets the test. At the partial identity on $S$ with bound $S$, the relation $F$ is unchanged. Weak inextensibility thus gives a common pin $S$ for all members of $A$.

Consequently the table with current extension the complement of $T_m A$ at $m$ and bottom exits is admitted with pin $S$. No transported current member meets it. Together with weak persistence this gives

$$A_F(m)=T_m A\quad(m\in M).$$

Fix an assignment $q$. Weak persistence gives membership in $z_F(q)$ of every member of $\pi_q A$, indeed necessary membership in $E$. Suppose a current member $b$ of $z_F(q)$ is outside $\pi_q A$. Take fresh typed sites for the coordinates of $b$, and extend the restriction of $q$ to $S$ by assigning them $b$. Use a test with empty core tables. On assignments whose values on this enlarged pin belong to the $H$-orbit of the specified pattern, take the exit test $a\land(\bar x=b')$, where $b'$ is read on the fresh sites; elsewhere take bottom.

This is admitted, including when some coordinates coincide. The old atom makes its satisfaction require literal equality. On the specified orbit the projections of all current members are exactly the corresponding automorphic images of $\pi_q A$, since those members share pin $S$. Thus the test nowhere possibly holds of a projected current member, yet it meets $F$ at the chosen extension of the pattern. This contradiction proves current exactness at every exit. The argument uses arbitrary assignment values on fresh sites, not live preimages under a particular loop.

The set $D=\pi_q A$ is pointwise fixed by the stabilizer in $H$ of the finitely many values of $q$ on $S$, and is the current extension of $z_F(q)$. The homogeneity observation makes $D$ finite. In fact

$$z_F(q)=H_D.$$

For the nontrivial inclusion, use the exit test $\neg H_D$ on the orbit of the restriction of $q$ to $S$, translating it by the corresponding automorphism, and bottom elsewhere, with empty current tables. This is well defined because the stabilizer fixes $D$. It necessarily misses every projected current member. Weak inextensibility therefore makes $z_F(q)$ entail $H_D$ in $E$. The reverse entailment follows from weak persistence. This is equality of whole entities.

Conversely, the two displayed exact-image conditions, with finite exit images, suffice for rigidity. At any core transport the current family is the transported image, and the same two conditions hold for that image by composition. A possible meeting with a test at a core coordinate therefore comes from a current member; at an exit it comes from one of the finitely many displayed haecceities, hence again from a current member. Persistence follows directly from the same tables. At exits a finite disjunction of haecceities is necessarily weakly rigid, by the finite disjunction law and persistence of identity. This proves the conditions throughout the cone, including for nullary relations. In particular Tame Rigidity holds.

## The two power principles

For every external subset $C\subseteq A$ form $F_C$ by the tables

$$A_{F_C}(m)=T_m C,\qquad z_{F_C}(q)=H_{\pi_q C}.$$

These are admitted: the common pin gives both dependence conditions, the images at exits are finite, and both equivariances hold. Exactness makes $F_C$ rigid. Conversely every weakly rigid subrelation entailing $F$ in the sense $X\le F$ is one of these, by exactness; and every $F_C$ satisfies that entailment. Here the entailment is checked on whole tables, not just current extensions.

We recall the finite version of this observation inside C. For a finite list $D$, the property of rigid relations entailing $H_D$ is the finite disjunction of the haecceities of $H_C$ for $C\subseteq D$. The same holds with weak rigidity. Indeed, at any evaluation a weakly rigid such relation has current members among the listed tuples. Persistence supplies the corresponding haecceities as disjuncts entailing it; weak inextensibility applied to the complement of their disjunction gives the converse. Each finite disjunction is rigid. The argument is uniform in the listed parameters and holds necessarily, with repetitions harmless. Thus these are identities of properties in $E$ as well.

Now let $P$ be either power property in the question for $F$. At each core coordinate its extension consists precisely of the analogous relations for all subsets of $T_m A$, by the preceding subset argument applied to $T_mF$. These are exactly $T_mF_C$ for $C\subseteq A$, since every subset of an image is an image of a subset. At an exit the finite identity just proved gives exactly the disjunction of the haecceities of the projected $F_C$, again using that every subset of an image lifts. This image is finite. Thus $P$ satisfies the sufficient exact-image conditions for rigidity. This proves both power principles.

## No transversal

For an auxiliary site $j$ let $L_j$ be the proposition with bottom exits and current bit at $m$ saying that $j$ survives. These propositions are distinct and $T_gL_j=L_{gj}$.

Suppose a transversal on properties of propositions has pin $P$. Choose an auxiliary class $K$ disjoint from $P$. The current extension $\{L_j:j\in K\}$ is admitted: pin one site of $K$, use the corresponding image class while that site survives, and use empty extensions otherwise and bottom exits. Let $Y$ be the uniquely selected representative. Every unit fixing $P$ pointwise and preserving $K$ setwise fixes $Y$, by uniqueness and equivariance.

Take a pin $S$ of $Y$ enlarged to contain $P$. A permutation within $K$ moving $S\cap K$ off itself supplies another pin $S'$ agreeing with $S$ outside $K$ and disjoint from it inside $K$. Let $g$ interchange $K$ with a fresh class disjoint from both pins, fixing the other sites. Take two lossy maps with live domain $S$, one the identity there and the other $g$ there, both with bound $S\cup gS$. They agree on $S'$, so their transports of $Y$ agree. But on $S$ they agree respectively with the identity and $g$, so these transports are $Y$ and $T_gY$. Their current extensions are different, since the two classes give disjoint sets of liveness propositions. This contradiction proves failure of Transversal.
