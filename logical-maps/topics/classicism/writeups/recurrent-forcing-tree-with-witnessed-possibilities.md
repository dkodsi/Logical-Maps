# A recurrent forcing tree with witnessed possibilities

There is a model of C satisfying necessary rigid comprehension, pure B and witnessed possibility simultaneously, in which the continuum hypothesis is contingent at every carrier type. The construction uses ZFC. Its two ingredients are a branching version of Boolean-valued semantics and a choice of designated evaluation by maximality of pure necessities.

## 1. The tree and its algebra

Construct a sequence of complete Boolean algebras $A_n$, starting with $A_0=\mathbf 2$, by finite forcing iteration. In the extension at stage $n$, use the following forcing for the next step:

* If CH holds, add $\aleph_2$ Cohen reals.
* Otherwise collapse the cardinality of the continuum to $\aleph_1$ by countable partial functions, ordered by extension.

The first forcing is ccc and forces failure of CH. The second is countably closed, adds no reals and preserves $\omega_1$, so forces CH. Take Boolean completions, with their complete iteration embeddings $i_{nm}:A_n\to A_m$ for $n\le m$. Thus each stage decides CH, with opposite answers at successive stages.

Choose an infinite cardinal $K$ at least as large as every $|A_n|^{\aleph_0}$ and as the set of pairs consisting of a witnessed-possibility instance and a natural number. Let $T=K^{<\omega}$, ordered by initial segment. Write $A_s=A_{|s|}$ and $i_{su}=i_{|s|,|u|}$ when $s\preceq u$. Put

$$B=\prod_{s\in T}A_s.$$

For a complete embedding $i$, let $i_*(c)$ be the greatest $d$ with $i(d)\le c$. Define

$$(\Box p)_s=\bigwedge_{u\succeq s}(i_{su})_*(p_u).$$

Equivalently, $d\le(\Box p)_s$ precisely when $i_{su}(d)\le p_u$ throughout the forward cone. This operator preserves arbitrary meets, is below the identity, and is idempotent, by composition of the embeddings. Use its Boolean dual for possibility.

## 2. Types, identity and abstraction

Use $D_t=B$ and a tagged copy of $B$ for $D_e$. At either base type put

$$E(x,y)=\Box(x\leftrightarrow y),$$

using the underlying Boolean profiles in the individual case. Recursively, at every admitted arrow use exactly the set-functions $f:D_\sigma\to D_\tau$ satisfying

$$E_\sigma(x,y)\le E_\tau(fx,fy),$$

and put

$$E_{\sigma\to\tau}(f,g)=\bigwedge_{x\in D_\sigma}E_\tau(fx,gx).$$

All domains are nonempty, by constant functions. Each $E$ is a Boolean-valued equivalence relation with persistent values; the latter follows from meet preservation of the box. Application respects identity jointly, by transitivity. Moreover $E_\sigma(x,y)=1$ exactly for literal equality of domain elements, by induction. This last assertion is not an identification of current coextension with identity.

Interpret the connectives pointwise, equality by $E$, and quantifiers by meets and joins over the indicated domains. In particular the object-language operation $p=\top$ is exactly the displayed box.

Here are the closure details. A persistent value $d$ below each of a collection of propositional equivalences is below their boxed equivalences and below the boxed equivalence of their meets or joins. This verifies respect for identity by the Boolean operations and the quantifiers. Equality itself respects identity by symmetry, transitivity and persistence. Induction on terms now shows that the meet of the identities of two assignments on the free variables is below the identity of the resulting denotations. In the abstraction step, varying the bound argument first gives the required arrow condition, and holding it fixed and taking the meet gives the assertion for the abstraction. This treats arrows of arbitrary order, not just relations on base types.

The Boolean interpretation validates H: use Boolean validity, the meet and join rules, substitution by the preceding induction, and literal beta and eta identities. H-provable equivalences have equal Boolean values under every assignment, so their abstractions are literally equal. Thus Logical Equivalence and the closure rules of C are sound. In addition, arbitrary meet preservation gives the Barcan formula at every type with value $1$.

We will use two closure operations. Profiles of objects of any type can be pasted on disjoint forward cones, with an arbitrary default elsewhere. They can also be mixed on a partition of unity in $A_s$ throughout the cone above $s$, transporting the partition by the embeddings. At base types these are coordinatewise operations. At arrows perform them pointwise on outputs. The arrow condition holds because on each cone, or each transported partition piece, the chosen function respects the input identity there; outside the selected regions the default does so as well. More explicitly, identity at a node requires agreement on its whole forward cone, and a piece selected at that node retains the same selection on all descendants. For pasting with a default, comparisons at ancestors hold by applying the arrow condition separately at every descendant. Induction gives the assertion for all arrows. In particular a mixture is identical to its selected object at $s$ below the corresponding partition piece.

## 3. Rigid comprehension throughout the tree

For tuples write $E(\bar x,\bar y)$ for the meet of the component identities. Fix $s$ and an admitted relation $X$. Define a relation $Y$ by zero off the cone of $s$ and, for $u\succeq s$, by

$$Y_u(\bar y)=\bigvee_{\bar x} i_{su}(X_s(\bar x))\land E(\bar x,\bar y)_u.$$

This is an admitted curried relation. Indeed, transitivity gives respect for argument identity at each coordinate, and persistence of the argument identities gives it throughout every forward cone, as required by the arrow definition. At $s$ the expression is $X_s(\bar y)$ by reflexivity and respect for identity.

The relation is persistent throughout the cone. More strongly, for $s\preceq u\preceq v$ it satisfies the same image formula starting from $u$:

$$Y_v(\bar y)=\bigvee_{\bar z}i_{uv}(Y_u(\bar z))\land E(\bar z,\bar y)_v.$$

One inequality uses persistence and transitivity, the other the original generators at $s$, taking $\bar z=\bar x$. In particular there are no additional instances beyond the images of the current ones.

For the internal inextensibility test, let $Z$ be any admitted relation and let $d\in A_u$ lie below $\forall\bar z\,(Y\bar z\to\Box Z\bar z)$ at $u$. At every $v\succeq u$,

$$i_{uv}(d)\land i_{uv}(Y_u(\bar z))\le Z_v(\bar z).$$

Intersect with $E(\bar z,\bar y)_v$ and join over $\bar z$. The image formula gives $i_{uv}(d)\land Y_v(\bar y)\le Z_v(\bar y)$, exactly the required necessary inclusion. This calculation works at every subsequent node and for all tests, including higher-order ones. Together with persistence it gives rigidity and hence weak rigidity. Empty tuples give the propositional case without alteration.

Consequently the comprehension formulas have value $1$ at every coordinate, and so do their boxes. Nothing here requires a single rigidification to agree with $X$ at all nodes.

## 4. The continuum at each coordinate

Fix $s$ of height $n$. In the $A_n$-valued universe form the quotient $Q_\sigma$ of the ground domain $D_\sigma$ by the equivalence with Boolean values $E_\sigma(x,y)_s$. Equivalently, in a generic extension identify $x,y$ when that value belongs to the generic filter.

The extensions of the admitted relations at $s$ exhaust all subsets of finite products of these quotients in the extension. Indeed, for any name for such a subset use as the $s$-coordinate of its characteristic relation the Boolean membership values of the tuples of ground representatives, and use zero at every other coordinate. Membership respects quotient equality. At ancestors the arrow condition holds because input identity propagates to $s$, and elsewhere the output is zero. Currying therefore gives an admitted relation. Conversely every admitted relation descends to a subset by respect for identity.

This proves the full extensional interpretation needed for real structures, subproperties and relation-based maps. Quantifiers over representatives give the Boolean quantifiers over the quotients since the quotient maps are surjective; the same argument for extensions gives the required relation quantifiers. This argument concerns the extensional mathematical formulas, not arbitrary intensional formulas.

There is room for a continuum in every $Q_\sigma$. At either base type take $K$ profiles, the $j$th supported on the cone of the $j$th immediate child of $s$, with value top there. Distinct such profiles have identity zero at $s$. Constant functions propagate the injection to all arrow types. In the extension $|\check K|$ bounds the continuum, since names for reals can be given by sequences of elements of $A_n$. Thus real structures exist, and ordinary categoricity of the real numbers gives the ground iteration's answer to CH at that stage, exactly as in the extensional Boolean-valued calculation of the public full-boolean-valued-atom-and-atomless model.

Every cone contains entire subsequent levels with each answer. The boxes of the two universal real-structure assertions in non-contingency of CH therefore both have value zero, for every carrier type.

## 5. A recurrent designated evaluation

A designated evaluation must support existential witnesses, not merely finite Boolean operations. We first select the pure theory and then arrange this additional requirement.

Choose a maximal family $\mathcal M$ of values of boxes of closed pure sentences having the finite intersection property in $B$. Extend it to an ultrafilter $U$ of $B$. If a closed pure sentence has value $p\in U$, then $\Box\Diamond p\in U$. Otherwise $\Diamond\Box\neg p\in U$. For each finite meet $b$ of members of $\mathcal M$, persistence of $b$ gives

$$0<b\land\Diamond\Box\neg p\le\Diamond(b\land\Box\neg p).$$

Hence $b\land\Box\neg p\ne0$. Maximality puts $\Box\neg p$ in $\mathcal M$, contradicting $p\in U$. This proves the desired recurrence for every pure sentence.

Let $I$ consist of pairs $(s,H)$ with $H$ an ultrafilter of $A_s$. The map $p\mapsto\{(s,H):p_s\in H\}$ is an injective Boolean homomorphism. Choose an ultrafilter $W$ on $I$ extending the image filter of $U$.

At each such pair, truth by $p_s\in H$ has existential witnesses. For an existential join at $s$, refine the family of instance values to a disjoint partition of its join, choosing an instance above each piece, and add the complementary piece with a default. Mixing the corresponding objects gives one instance attaining the join at $s$, by substitution. This works for all types and finite tuples. Thus the pointed evaluations preserve the ordinary quantified inference rules as well as the Boolean ones.

## 6. Simultaneous signature interpretation

At each index $(s,H)$ interpret the constants as follows. For every witnessed-possibility instance with pure matrix $P$, put $p=\llbracket\exists\bar x\,P\rrbracket$. For each height $m>|s|$ reserve a node $v\succeq s$ of height $m$ for that instance, using distinct immediate children of $s$ for all reservations. On the cone of $v$ assign its displayed constants the components of a tuple attaining the existential join at $v$. The constants are distinct within the instance. Disjoint-cone pasting therefore supplies a single interpretation of every constant, with arbitrary defaults.

For this interpretation,

$$(\Box\Diamond p)_s\le(\Diamond P[\bar c/\bar x])_s.$$

Indeed, below any nonzero part of the left side, pass first to an immediate child. The possibility there supplies a descendant, of some height $m>|s|$, on which the transported part meets $p$ nontrivially. Pure values at nodes of the same height coincide: tree automorphisms preserve the embeddings and induce isomorphisms of the entire recursively defined hierarchy. Hence the same intersection is nonzero at the reserved node of height $m$. There the assigned tuple realizes $p$, proving the inequality. Empty tuples require no assignments and satisfy the same argument.

Finally take the ultraproduct along $W$ of these pointed interpretations. Explicitly use the ultraproduct domains and Boolean algebra, coordinatewise application, identity and logical operations, with designated truth given by membership in the coordinate ultrafilters on a $W$-large set. Abstraction is represented by the coordinate abstractions; extensionality of the underlying set-functions in the ultraproduct follows by choosing a distinguishing input wherever two functions differ. Coordinate quantifier operations are genuine infima and suprema over the ultraproduct domains: any failed bound has a coordinate counterexample on a large set, which can be assembled into a single input. The witness argument above likewise gives designated existential witnesses. Consequently induction on terms and formulas gives the ordinary pointed ultraproduct truth calculation, and the verification of C is preserved.

Pure sentences have designated truth exactly according to $U$. They satisfy pure B by Section 5. For each witnessed-possibility antecedent true in the ultraproduct, recurrence puts its boxed possibility in $U$, and the coordinate inequality of Section 6 gives the required consequent. All the value-one comprehension and Barcan assertions survive, as do the value-zero non-contingency assertions. This is one interpretation satisfying the stated principles simultaneously.
