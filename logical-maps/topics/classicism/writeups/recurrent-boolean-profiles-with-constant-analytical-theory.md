# Recurrent Boolean profiles with constant analytical theory

There is a single interpretation satisfying Possibly Witnessed Possibility, Pure B, Necessity of Analysis and necessary Countable Boolean Completeness, but not Non-contingency of CH. In fact the Boolean joins in this interpretation need no countability restriction. The construction uses complete embeddings of Boolean algebras, with a different typed interpretation from the fixed-domain Boolean-valued collapse.

## 1. Alternating forcings

Work in ZFC. Put $\lambda_0=\omega_1$ and $\lambda_{n+1}=(2^{\lambda_n})^+$. Let $C_n$ add $\lambda_n$ Cohen reals by finite partial functions, and let $H_n$ consist of countable partial functions from $\omega_1$ to $2^{\lambda_n}$, ordered by extension. All these posets are defined in the ground universe. Form the finite products

$$
P_{2n}=C_n\times\prod_{i<n}H_i,
\qquad P_{2n+1}=C_n\times\prod_{i\le n}H_i.
$$

Write $B_j=\mathrm{RO}(P_j)$. The coordinate inclusions, including the initial-coordinate inclusions for Cohen forcing, give complete embeddings $B_j\to B_{j+1}$: each larger product factors as the smaller one times the remaining coordinates. Use their composites throughout.

Every odd stage forces CH, and every positive even stage forces its negation. Indeed, first force with the product of the $H_i$ present. It is countably closed, by taking coordinatewise unions, and hence preserves $\omega_1$ and adds no countable sequences of ground elements. Its generic functions map $\omega_1$ onto the indicated ground cardinals. The Cohen factor is still the finite-function Cohen poset and is ccc, by the finite-set delta-system argument. Its nice names for reals use only countably many conditions. Consequently all those names are ground names, numbering at most $2^{\lambda_n}$ in the ground. At an odd stage this bound has been collapsed to $\omega_1$. At stage $2n$ with $n>0$ the closed product has size at most $2^{\lambda_{n-1}}<\lambda_n$, so preserves the cardinal $\lambda_n$, which is still greater than $\omega_1$. The Cohen factor adds that many distinct reals and preserves cardinals.

All stages force the same first-order analytical theory. To see this, the nice-name observation shows that in the product extension the reals are exactly those of the extension by the Cohen coordinate alone. Thus the ordinary two-sorted structure of numbers and reals is unchanged by adjoining the other coordinates to that Cohen extension.

For uncountable Cohen index sets $I\subseteq J$, the corresponding number-and-real structures in the nested generic extensions are elementary one in the other. Here are details of the witness argument. Finitely many real parameters from the smaller extension have names supported on a countable subset $S$ of $I$. Whenever a condition in the larger forcing gives an existential assertion with these parameters, strengthen to obtain a witness name of countable support. Permute coordinates fixing $S$ and the coordinates of the original condition in $I$, moving the witness support and the strengthened condition's remaining coordinates into $I$, except that one must not retain constraints outside $I$. More precisely, start with the restriction to $I$ of the original condition: the existential assertion is already forced by that restriction, since permutations fixing $I$ pointwise can move the finitely many exterior coordinates away from any proposed conflicting extension. Below any strengthening of this restriction in the smaller forcing, take a witness in the larger forcing and permute its countable support into $I$, fixing the parameter supports and that strengthening. This gives a dense supply of smaller conditions forcing, in the larger forcing, witnesses named in the smaller one. The witness criterion for elementarity follows, also for number witnesses. Finally Cohen forcing is homogeneous for parameter-free sentences, since finite conditions can be moved to compatible ones. This establishes the asserted common theory without a ground CH assumption.

## 2. The tree and the types

Choose an infinite cardinal $\kappa$ greater than the signature size and all $2^{\lambda_n}$. Use the tree of finite sequences of pairs in $\kappa\times\{0,1\}$, starting at level label zero; the label $j(v)$ of a node is the sum of its second coordinates. At $v$ use $B_v=B_{j(v)}$. For a descendant $w\succeq v$ write $i_{vw}$ for the indicated complete embedding, the identity at equal labels. A successor of unchanged label is called stationary. Its cone is a copy of the entire cone at its parent, with identical algebra labels and embeddings.

For a Boolean profile $p$ on a cone define

$$
(\Box p)_v=\bigvee\{b\in B_v:\ \forall w\succeq v\quad i_{vw}b\le p_w\}.
$$

The displayed join itself meets the condition, by completeness of the embeddings. Negation and the other Boolean operations are coordinatewise; possibility is dual. In particular a nonzero part $b$ at $v$ meets $\Diamond p$ just when some descendant has $i_{vw}b\wedge p_w\ne0$.

We give the full type recursion, writing $E^\tau_v$ for Boolean identity and $a|w$ for restriction. Types ending in $e$, including $e$ itself, are singletons with identity one. For a type $\tau=\sigma_1\cdots\sigma_m t$, an element of $D_\tau(v)$ is a family, for all $w\succeq v$, of maps

$$
f_w:\prod_kD_{\sigma_k}(w)\longrightarrow B_w
$$

respecting the already defined Boolean identities of their arguments: the meet of the argument identities is below the Boolean equivalence of the two outputs. For $m=0$ these are simply Boolean profiles. Restriction discards coordinates outside the smaller cone. Define $E^\tau_v(f,g)$ as the greatest $b\in B_v$ such that, for every $w\succeq v$ and every local argument tuple $a$,

$$
i_{vw}b\le(f_w(a)\leftrightarrow g_w(a)).
$$

This recursion uses only smaller argument types. Identity is reflexive, symmetric and transitive by the Boolean inequalities, and pushes forward under restriction. Every restriction is onto: extend by zero at omitted coordinates. More generally, sections on pairwise incomparable subcones can be combined by the same prescription. These assertions include arbitrary arrow depths.

Application to $x$ fixes the first argument at every descendant to $x|w$. Its output respects the remaining argument identities. Application respects identity in both places, by the defining inequalities. Moreover

$$
E^{\sigma\tau}_v(f,g)=\bigwedge_{x\in D_\sigma(v)}E^\tau_v(fx,gx),
$$

because every local argument lifts to $v$. In particular equality at $t$ is necessary equivalence, not current equivalence.

Quantifiers take the local meet or join over the indicated domain. For abstraction, the profile at $w$ is obtained by evaluating the body there with the restricted environment and the supplied local argument, and then applying any remaining arguments. Structural induction gives restriction of term values and preservation of Boolean identities of parameters. For application this was just verified; for Boolean operations and quantifiers it follows respectively from Boolean congruence and taking the same indexed meets or joins. For the box, an identity bound at $v$ pushes to every descendant, so the two boxed outputs agree on that bound. For abstraction the induction hypothesis at each descendant gives exactly the required profile inequalities and the identity bound on the resulting section. This proves closure, including abstraction of functional result type, and gives beta and eta by evaluation. The singleton-ending arrows have the unique possible interpretation.

Thus the classical typed operations, substitution of identicals and functional extensionality hold. Identity also agrees with indiscernibility by admitted tests: one inequality is preservation of identity, and the reverse uses the test of identity to the given parameter. The box is the test of identity to truth, preserves finite meets and top, and is reflexive and transitive by the cone definition. These verifications give the classical intensional interpretation before designation; in particular none of the profile spaces presupposes that current coextension is identity.

## 3. Local fullness and joins

At $v$, consider the ordinary Boolean-valued carrier obtained from the ground set $D_\sigma(v)$ by quotienting by $E^\sigma_v$ in the $B_v$ extension. Every relation on any finite product of these carriers is represented locally. Indeed take a name for it and assign each ground tuple the Boolean value of membership of its equivalence classes. This respects the argument identities and is an admitted coordinate map; fill the other coordinates by zero. Conversely every admitted coordinate gives such a relation. Ground representatives exhaust the quotient, so the meet and join quantifiers give precisely the corresponding satisfaction calculation for structures and their relations. In particular the higher quantifiers used for induction, representation of sets, injections and bijections are full in this calculation. This does not identify an arbitrary external ground subset with a necessary extension.

There are at least $\kappa$ necessarily distinct labels at $t$ locally: take profiles supported separately at distinct stationary children, with value one there. Their pairwise Boolean identities at $v$ are zero. They suffice for number and real labels at every stage, by the ground bound on nice names. Thus at $t$ real number structures exist with Boolean value one. In the local full interpretation any real number structure at any type is isomorphic to the ordinary number-and-set structure, by second-order induction and the representation clauses. The common analytical theory proved in Section 1 therefore gives every instance of Necessity of Analysis, including the vacuous cases. Both CH verdicts on real number structures at $t$ occur with value one arbitrarily far above every node. Neither universal verdict is necessary anywhere.

There is a useful stronger completeness calculation. Given $X\in D_{\tau t}(v)$ for relational $\tau$, define a section $y$ by

$$
y_w(a)=\bigvee_{f\in D_\tau(v)}
       \bigl(i_{vw}(X_v(f))\wedge f_w(a)\bigr).
$$

It respects local argument identities. The native order $f\le_\tau z$ tests pointwise implication over the entire cone, by the box definition and surjectivity of restrictions. Consequently, for each $b\in B_v$, the bound $b\le\|y\le_\tau z\|_v$ is equivalent to

$$
\forall f\in D_\tau(v)\qquad
 b\wedge X_v(f)\le\|f\le_\tau z\|_v.
$$

This is precisely the required LUB equivalence, at every Boolean part, for every $z$. It proves necessary Countable Boolean Completeness simultaneously for all counting sorts, without any restriction on $X$. Likewise if $b$ is below every $\|\Box Xx\|_v$, then at every descendant $i_{vw}b$ is below $X_w(d)$ for every local $d$, since $d$ lifts. This proves all the stated Barcan instances.

## 4. Designation and witnesses

First ignore nonlogical constants. Truth of pure formulas with parameters is preserved by the canonical isomorphisms of equally labelled cones, by the type recursion. For any finite list $L$ of closed pure sentences one can find a node and a nonzero Boolean condition there validating every $P\to\Box\Diamond P$ in the list. Start in any cone with condition one. For the next $P$, if a nonzero part of the current condition lies below $\Box\Diamond P$, retain it. Otherwise pass to a descendant and a nonzero refinement of the transported condition below $\Box\neg P$, using the possibility criterion. Either decision persists under further passage and refinement, and either suffices for the implication by reflexivity. Iterate finitely.

Use separate stationary children of the root for the different finite lists, obtaining pairwise incomparable nodes $v_L$ and conditions $b_L$ as above. At each $v_L$ independently arrange the following interpretation of the constants.

For every pure formula $P(\bar x)$, matching distinct constant tuple $\bar c$, and descendant $w$ of $v_L$, reserve a different stationary child of $v_L$. There are enough, since the whole tree has size $\kappa$. Choose a tuple at $w$ realizing the Boolean value of $\exists\bar x\,P$ there. For clarity, such tuples exist by mixing: refine the join of witness values to a disjoint antichain subordinate to those values, complete the partition by its complement, and at each descendant mix the chosen profiles using the images of the partition pieces. The resulting sections agree in Boolean identity with the chosen ones on their respective pieces. Preservation of identity gives the claimed witness value. Singleton types require no mixing.

Copy the cone at $v_L$ to the reserved child. At the image of $w$ prescribe the copied witness tuple as the restrictions of $\bar c$; extend to the reserved cone by zero where necessary. Distinctness of the constant symbols makes these prescriptions compatible within a tuple. Different demands use disjoint cones, as do different lists. Combine all prescriptions into root sections, filling unused coordinates arbitrarily.

At $v_L$ every Possibly Witnessed Possibility instance now has value one. Indeed any Boolean part meeting the possible existential has a descendant $w$ witnessing that meeting. The corresponding copied descendant has the same embedding from $v_L$ and the same witness value, now at the prescribed constants. Hence the part meets the possibility of the constant instance. This proves the Boolean implication, not merely its nonzero satisfiability.

Finally extend the filter of tails $\{L:L\supseteq L_0\}$ on finite lists to an ultrafilter $U$, and for each $L$ take an ultrafilter $U_L$ on $B_{v_L}$ containing $b_L$. Designate a root truth profile $p$ exactly when

$$
\{L:p_{v_L}\in U_L\}\in U.
$$

This is a Boolean ultrafilter. Existential designation also admits witnesses if required: mix at each selected node and combine the resulting sections on the incomparable cones. The finite-list decisions give every Pure B instance at designation. The simultaneous prescriptions give Possibly Witnessed Possibility there, hence Witnessed Possibility by reflexivity. All the previously proved everywhere-valid assertions survive designation, whereas both boxed CH verdicts at $t$ have value zero at every selected node. This establishes the simultaneous claims.
