# Atomless extension tables with two parallel local arrows

There is a model of C in which Functional Choice, Plenitude, Necessary Distinctness, Gallin Extensional Comprehension and the strengthening of atoms to strong atoms at every relational type hold together. The propositional strengthening even holds necessarily. Nevertheless, necessarily every self-atom is an atom fails already at type $t$.

The construction separates two kinds of information. At a ground site, arbitrary functions on the current domains are representable. Information concerning additional sites is recorded in atomless Boolean-valued tables. At those additional sites there are also local tables, which can distinguish two parallel arrows.

## 1. The table construction

Fix a complete atomless Boolean algebra $L$, for example the regular open algebra of Cantor space. First construct sets of codes indexed by $0,1,2$. Index $0$ uses ordinary two-valued equality. Indices $1,2$ use $L$-valued equality, written $[x=y]_i$. Equality of tuples is the meet of the component equalities.

At type $e$ take singletons, with all maps between them unique. At a relational type $\rho=\bar\sigma t$, suppose the argument domains have been constructed. Put $T_i=\prod_jD_i^{\sigma_j}$, using the singleton empty product at type $t$. Let

$$E_0=\mathcal P(T_0),\qquad E_i=\{f:T_i\to L:[x=y]_i\le(f(x)\leftrightarrow f(y))\}\quad(i=1,2),$$

where the condition is universal in $x,y$. Equip $E_i$ for $i=1,2$ with equality degree $\bigwedge_x(f(x)\leftrightarrow h(x))$ between $f,h$. Define

$$D_0^\rho=E_0\times E_1\times E_2,\qquad D_1^\rho=D_0^\rho\times E_1,\qquad D_2^\rho=D_0^\rho\times E_2\times E_1^2.$$

Use componentwise equality, taking the $D_0$ component with discrete Boolean equality. These equalities are reflexive, symmetric and transitive in Boolean degrees, by induction.

Write $r_i$ for projection to $D_0$. For $a=(u,v,w)$ define

$$s_1a=(a,v),\qquad s_2a=(a,w,v,v),\qquad d_k(a,h,f_1,f_2)=(a,f_k)\quad(k=1,2).$$

Thus $r_is_i=1$, $r_1d_k=r_2$ and $d_ks_2=s_1$. All maps respect equality degrees, interpreting ground equality discretely. The current table of a code is $u$ at index $0$ and the first table following its ground component at indices $1,2$.

Application is by sections. At $0$, applying $(u,v,w)$ to $x$ gives the tables obtained by fixing the first argument to $x,s_1x,s_2x$, respectively. At $1$ the ground component is the application of the ground components and the local table is sectioned at $x$. At $2$ use the same ground rule and section the remaining tables at $x,d_1x,d_2x$, respectively. The displayed map identities show that application commutes with every map. Extensionality of the tables shows that application respects equality degrees.

## 2. Boolean evaluation and abstraction

For the moment evaluate formulas with truth values in $2,L,L$ at the three indices, using current tables for saturated application, Boolean operations for connectives, and meets and joins over the corresponding code domains for quantifiers. Equality uses the degrees just defined.

For a proposition $a=(u,v,w)$ at $0$, its necessity value is true precisely if $u$ is true and $v=w=1$. At $1$ the necessity value of $(a,f)$ is the meet of $f$ and the discrete necessity value of $a$ at $0$. At $2$ the necessity value of $(a,h,f_1,f_2)$ is the meet of $h,f_1,f_2$ and that same ground necessity value.

Here is the abstraction rule, including its dependence on parameters. For a matrix $P(\bar x;z)$ and ground parameter tuple $z$, construct a ground code whose three tables are its truth values on all argument tuples at $0,1,2$, with parameters $z,s_1z,s_2z$, respectively. For parameters $z$ at index $1$, use the ground code constructed with $r_1z$ and the local truth table with $z$. At index $2$, use the ground code with $r_2z$, the local table with $z$, and the two index-$1$ tables with $d_1z,d_2z$.

These prescriptions give admitted tables. Indeed, induction on expressions shows that truth values agree to at least the equality degree of the parameters and arguments. For quantification this follows by taking meets or joins of the pointwise agreements. For necessity, a nonzero parameter agreement forces identical ground components, and the maps $d_k$ preserve agreement. For abstraction the ground components are therefore identical whenever the agreement is nonzero, and each remaining component satisfies the required agreement by the induction hypothesis. The abstraction rule commutes with every displayed map, by their identities. Arbitrary relational-valued abstraction is obtained by including the remaining arguments in the matrix, using the section rule for application.

In particular these rules also supply the logical operations as entities when used unsaturated. No closure under arbitrary external predicates on a subsequently restricted domain is being assumed.

## 3. Ordinary sites and domains

We now realize this calculation as an ordinary two-valued action model. Choose a sufficiently large regular $\theta$ and a countable elementary substructure $N\prec H_\theta$ containing the algebra and the constructions above. Include the evaluation operations for the pure syntax with parameters. There are only countably many types and such syntactic operations; all the required sets, including the table spaces and evaluation functions, fit in a single sufficiently large $H_\theta$. This uses only ZFC.

Let $G$ consist of the ultrafilters $g$ on $L\cap N$ satisfying, for every $S\in N$ with $S\subseteq L$,

$$\bigvee S\in g\quad\Longleftrightarrow\quad S\cap g\ne\varnothing.$$

Every nonzero $b\in L\cap N$ belongs to such a $g$. Indeed, for each of the countably many requirements refine a nonzero condition to one below $\neg\bigvee S$ or below some member of $S\cap N$. Such refinements exist by completeness and elementarity. Start below $b$ and extend the resulting filter to an ultrafilter. The dual meet rule follows as well.

Use one site $A$ and sites $B_g,C_g$ for each $g\in G$. Their domains are, respectively,

$$D_0\cap N,\qquad (D_1\cap N)/{\sim_g},\qquad (D_2\cap N)/{\sim_g},$$

where $x\sim_g y$ means $[x=y]_i\in g$. Apply this at every type. Truth at an auxiliary site means that the current Boolean value belongs to $g$.

There are identities, the arrows $s_i$ from $A$ to each corresponding auxiliary site, the returns $r_i$ to $A$, and two arrows $d_1,d_2:C_g\to B_g$. Between each ordered pair of sites there is a unique arrow through $A$, given by return followed by inclusion, taking the maps at $A$ to be identities. These are all the arrows: composites are given by the identities in §1. In particular the endomorphism through $A$ at an auxiliary site is distinct from its identity. Equivalently, use these formal arrows and the indicated composition laws, which are associative. The maps on codes descend to the quotients: in particular equivalent codes have literally identical ground components.

The Boolean calculation gives exactly the ordinary satisfaction relation. At $A$ this follows for quantifiers by elementarity. At the auxiliary sites the join and meet rules give precisely quantification over the admitted quotient domains: the set of truth degrees of a matrix with parameters in $N$ belongs to $N$, and any of its members in $N$ has a witnessing code in $N$ by elementarity. For necessity at $A$, the filters separate every nonzero Boolean difference from zero, so truth at every auxiliary target is exactly the requirement that both auxiliary values be top. At an auxiliary site the arrows through $A$ test ground necessity; the remaining arrows give exactly the other factors in §2. This proves the satisfaction assertion by induction, including modal subformulas. The abstraction operations belong to the construction in $N$, so the same induction gives lambda closure after restriction and quotienting.

For clarity, literal identity agrees with equality of extensions at every outgoing arrow and tuple. At $A$ a difference of tables has a witnessing tuple in $N$ by elementarity, and a nonzero Boolean difference is detected by some $g$. At an auxiliary site a ground difference is detected through $A$; failure of equality of a local table modulo $g$ is detected by a tuple using the meet rule. The two additional tables at $C_g$ are tested along the respective $d_k$. Conversely agreement of all these extensions gives equality by the same rules. Diagonal tables from the construction provide equality tests, hence also distinguish unequal entities by admitted properties.

Thus the domains are separating, application is natural, and the abstracts have exactly their prescribed extensions throughout the action. These are the relational action semantics of C, with admitted rather than unrestricted arrays. In particular modalized functionality holds, and relational order is inclusion at all outgoing arrow-and-tuple positions, not merely current inclusion. Interpret all relational names by bottom and individual names by the unique individual, transported from $A$. This works for any set-sized signature.

## 4. The ground principles

Every arrow from $A$ has a left inverse. This proves Necessary Distinctness there at every type.

For Functional Choice let $U$ be a serial relation at $A$ with input type $\sigma$ and relational output type $\tau$. Its current table is serial on the full ground code domains by elementarity. Choose a selecting function $F:D_0^\sigma\to D_0^\tau$ in $N$, using choice and elementarity. Represent it by a ground code of type $\sigma\tau$. Its current table at input $x$ is the current table of $F(x)$. At index $i=1,2$ its table at input $y$ is the current table of $s_iF(r_i y)$. These tables are extensional because positive equality degree of inputs implies identical ground projections. The construction belongs to $N$. Sectioning at $x,s_1x,s_2x$ recovers all three tables of $F(x)$, so the application is literally $F(x)$. This proves Functional Choice and hence Plenitude.

For Gallin Extensional Comprehension, retain the actual table $u$ of the given ground relation and take the two auxiliary tables to be the discrete truth values of $r_i\bar y\in u$. Membership in these tables is unchanged under every transport, since the projections to $A$ commute with all arrows. Both this relation and its pointwise negation are persistent. Its actual extension is precisely $u$.

## 5. Atoms and self-atoms

At any relational type the ground atoms are exactly the codes supported on a singleton in the current table, with both auxiliary tables zero. To see this, a nonzero auxiliary table has some value $b>0$ at a tuple in $N$. Choose $0<c<b$ in $N$ and intersect that table pointwise with $c$, setting the other tables to zero. This is an admitted nonzero proper subentity. If only the current table is nonempty, a member in $N$ supplies a singleton subentity. Conversely such a singleton is minimal by the extension characterization of order.

Under every transport from $A$ a ground singleton remains supported at exactly one position: the unique arrow to $A$ and its original argument tuple. It therefore decides every admitted relation or its complement at every target. This proves that all ground atoms are strong at every relational type.

In fact ground self-atoms are atoms too. If instantiated currently, this follows by reflexivity. Otherwise a possible ground relation must have a nonzero auxiliary table and hence an instantiation at some auxiliary site. There its transported code has a nonzero ground component and a nonempty current extension. Keeping the ground component and zeroing every local table gives an admitted nonzero proper subentity there. This contradicts the self-atom condition.

At type $t$ the auxiliary Boolean algebras have especially simple descriptions. At $B_g$ the algebra is the ground propositional algebra times one two-element factor; at $C_g$ it is the ground algebra times three two-element factors. Indeed the local scalar tables reduce to bits modulo $g$, and all combinations with any admitted ground component are realized by constant zero and one tables in $N$.

Consequently the propositional atoms at an auxiliary site are the transported ground atom and the single local bits. The latter are supported on one of the identity or parallel arrows. Transport through $A$ kills every local bit. Transport along $d_k$ retains just the corresponding parallel bit as the identity bit at $B_g$, killing the others. Identities preserve them. Thus every propositional atom at every site transports only to an atom or bottom. Both decide every proposition or its negation, proving the necessary propositional strengthening.

Finally, at any $C_g$ take the proposition with zero ground component, false identity bit, and both parallel bits true. It is possible and not an atom, since either parallel bit alone is a nonzero proper part. It is true after exactly the two parallel arrows, and after either arrow its image is the identity atom at $B_g$. Hence it is a self-atom. Since $C_g$ is accessible from $A$, the necessary self-atom principle fails at $A$, as claimed.
