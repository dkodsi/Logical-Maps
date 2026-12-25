# Witnessing, sections and involutions in Classicism

Write $N=\Box_{\ne}$, $D=\Diamond_{\ne}$, and put
$$G(a)=\forall q\,[q\to\Box(\neg a\to\Box(a\to\Diamond q))],\qquad E(a)=\Box(a\to\neg G(a)).$$
Irrecoverability requires $\Diamond(a\land G(a))$ for each true $a$. We use the S4 laws of C; in particular, necessary equivalence permits replacement throughout $G$.

## Two witnessing arguments

In this section let the signature contain a relational constant $R$. Write $c$ for its universal closure, or for $R$ itself at propositional type. In the witnessing schemas use the pure expression obtained by replacing $R$ by a variable of its type. Every proposition $a$ can be represented as the universal closure of a witness: take the constant relation $\lambda\bar x.a$. Its closure is necessarily equivalent to $a$.

**Lemma.** Irrecoverability and Witnessed Possibility exclude
$$\neg u\land\Diamond u\land E(u).$$

Indeed, witnessing this condition gives $\Diamond B$, where $F=E(c)$ and $B=F\land\neg c\land\Diamond c$. Witnessing a necessarily true closure separately gives $\Diamond\Box c$. Hence $\neg F$ actually, since $\Box c$ entails both $c$ and $G(c)$.

Consider the actual truth
$$A=(\neg F\land\Diamond B)\lor(F\land c).$$
At every accessible $F\land c$ point, persistence of $F$ gives $\Box(A\leftrightarrow c)$, and $F$ gives $\neg G(c)$. Thus $\neg G(A)$. At a point satisfying the first disjunct, take the true test $q=\neg F$. Reach a $B$ point, where $A$ is false, and then an $F\land c$ point, where $A$ is true but $q$ is impossible. Again $G(A)$ fails. This proves $E(A)$, contradicting Irrecoverability.

**The second-hat implication.** Suppose it fails. By the definition of the hat there are $a,b$ satisfying
$$a,\qquad\Box(Da\to b),\qquad\neg Nb.$$
Put $H=a\land\neg Nb$ and $u=\neg b\land\Diamond H$. We have $\Box(H\to b)$ by reflexivity of $D$. Moreover,
$$\neg Nb\ \leftrightarrow\ \forall q\,[q\to\Diamond(\Diamond q\land\neg b)],$$
so testing with $H$ gives $\Box(H\to\Diamond u)$. Consequently $\neg u\land\Diamond u$ holds actually.

At any accessible $u$ point, $\neg Da$ supplies a true $z$ with $\Box(\Diamond z\to\neg a)$. Reach an $H$ point. There $u$ is false and $z$ is impossible because $a$ holds. Reach a further $u$ point; impossibility of $z$ persists. This refutes $G(u)$ at the starting point. Thus $E(u)$, contrary to the lemma. Possibly Witnessed Possibility suffices too, since an actual existential witness is a possible one.

**McKinsey.** Suppose instead that Logical Necessity and necessary Irrecoverability hold but McKinsey fails. Choose $p$ with $\Box\Diamond p\land\Box\Diamond\neg p$. Reach a $p$ point and apply Irrecoverability there to reach $p\land G(p)$. Both density conditions persist.

At this latter point every truth $q$ is necessarily possible: from any continuation reach a $\neg p$ point and then a $p$ point. By $G(p)$, $q$ is possible there, hence possible at the original continuation. Thus the pure sentence $S=\forall q(q\to\Box\Diamond q)$ is possible. Logical Necessity applied to $\neg S$ yields $S$ actually, using the empty tuple or a dummy variable.

Contraposition of Logical Necessity also gives Witnessed Possibility. Using the constantly true and constantly false relations as witnesses gives both $\Diamond\Box c$ and $\Diamond\Box\neg c$. Applying $S$ to whichever of $c,\neg c$ is true contradicts one of these possibilities. This proves McKinsey.

## Action domains

We describe the semantics used in the constructions. Arrows compose right to left. Individuals are transported functorially. At an object $v$ a full relation of argument types $\bar\tau$ specifies, for each $h:v\to y$, a subset of the product of the $\bar\tau$ domains at $y$. Transport along $k$ reindexes the profile by $h\mapsto hk$. Propositions are the nullary case, identified with sets of outgoing arrows. Truth tests the identity arrow; necessity tests all outgoing arrows with transported parameters.

Domains are constructed by induction on types. For abstraction, the extension at $h$ consists of the target tuples satisfying the body with the original parameters transported along $h$. Composition gives the substitution and transport clauses, including for nested abstractions. Quantifiers at $y$ range over its entire domains. In particular, different current extensions need not be the only distinction between relations: literal equality is agreement at every arrow on every target tuple, precisely the C criterion of necessary universal coextension. These clauses validate beta conversion, extensionality, identity substitution and the S4 modal laws. In the restricted domains below we verify the same profile and abstraction conditions separately.

## The common finite part

Take objects $r,s$ with arrows $f:r\to s$, $j:s\to r$, $jf=1_r$, $fj=e\ne1_s$. There is also an involution $g$ at $s$, with
$$g^2=1_s,\qquad gf=f,\qquad jg=j,\qquad ge=eg=e.$$
There are no further arrows. These composition rules are realized by a singleton and a three-element set, with $f$ selecting the fixed point of a transposition $g$, and $j$ the unique map back. These auxiliary sets specify the category, not the individual domains.

First add a terminal object $t$ with only its identity endomorphism and a unique arrow from each old object. Take full domains, singleton individuals, and interpret every relational constant by the universally true relation. Evaluate at $r$.

At every object, $\Box\Diamond p$ entails that $p$ holds at the terminal continuation, where it is then necessary. This proves necessary McKinsey. For any root truth $p$ that holds at the terminal arrow, that arrow witnesses Irrecoverability. Otherwise use the root itself: a passage through $\neg p$ and back to $p$ must leave through $f$ and return with composite $1_r$. Every root truth is then true upon recovery. This proves Irrecoverability.

The following arguments apply also with arbitrary exits having no arrows back, provided the indicated finite-part propositions with impossible exit values are admitted. Put $w=\{1_r\}$. Its transports are singletons or empty: at $f$ its profile is $\{j\}$. Hence at every continuation it entails each proposition or its negation, proving Strong Actuality.

At $f$, every root truth is possible by $j$, so $Nw$ fails. But $Dw$ fails there as well: in its dual definition use the true target test $\{1_s\}$. The only way to reach $w$ is $j$, after which this test is impossible since $fj=e\ne1_s$. At exits even ordinary possibility of $w$ fails. Thus $\Box(Dw\to w)$ holds at $r$, and $w$ witnesses $\hat{\hat\Box}w$. This separates the two modalities. Any true proposition entailing every root truth must entail $w$ and so equal $w$; its possibility at $f$ refutes Vanishing Actuality.

At $s$ let $V$ consist of its three endomorphisms. Each transports $V$ to itself. At every $V$ point the true test $\{1_s\}$ witnesses failure of $G(V)$: follow $j$ to lose $V$, then $f$ to regain it, with composite $e$ from which $1_s$ cannot be reached. Thus Irrecoverability fails at $s$, refuting its necessary version at $r$.

## Independent exits for the signature schema

We give the component construction explicitly to allow syntactic consistency rather than consistency in full domains.

A locally consistent formula with assigned parameters has a pointed Henkin action model. To recall the construction, enlarge the language with fresh parameters of every type and extend the formula to a maximal consistent theory with existential witnesses. Successive fresh witness adjunction preserves finite consistency by existential generalization. For every $\neg\Box B$ in a node theory $T$, form a child Henkin extension of
$$\{A:\Box A\in T\}\cup\{\neg B\}.$$
Finite consistency follows by normality and necessitation. Retain ancestor parameters and supply fresh parameters at each extension. Iterate through finite generations, with arrows to all descendants including the node itself. T and 4 ensure that boxed requirements hold along these arrows.

At a node use parameter classes modulo the theory's equalities. Every term has a naming witness; necessary identity makes transport of classes well defined. Application is given by membership of the corresponding atomic formulas in the theory. The truth induction uses the witnesses for existential quantification, the children for failed necessities, and beta conversion for the extensions of named abstractions at every descendant. In particular, the C identity criterion for relations identifies two classes exactly when their profiles agree at all descendants on all local argument tuples. This gives admitted whole entities closed under abstraction, without requiring full domains in these components. The languages, theories and resulting trees are sets.

Return to the finite part $r,s$, without $t$. Use the same nonempty individual set $I$ at both objects, large enough for distinct representatives of all individual names, with identity transport on the finite part. For every locally consistent signature formula $P$ of the specified form and each eligible tuple from $I$, take a separate pointed component realizing $P$ with that tuple's variables assigned witnessing values. Include empty tuples. The entrance individual map sends the displayed tuple and the representatives of names occurring in $P$ to their prescribed values. Eligibility makes this well defined; extend arbitrarily elsewhere.

For component $i$ with point $v_i$, add $a_i:r\to v_i$. Its component arrows from $r$ are $ha_i$, and those from $s$ are $ha_i j$, for all component continuations $h$. Composition uses these normal forms; in particular $jf=1_r$, $jg=j$ and $je=j$ ensure compatibility with every old arrow. There are no arrows back.

At each relational type an entity at an old object consists of arbitrary extensions at its finite-part arrows, together with an independently chosen whole entity at each $v_i$. At component arrows use that entity's transported extensions. Transport along finite-part arrows reindexes the finite part and retains all component values; entrance transport selects the prescribed component value. The normal forms give functoriality. Agreement of profiles is literal equality of these data by the component identity criterion.

For abstraction prescribe the body extension at each finite-part arrow on all target arguments. At each entrance prescribe the component abstraction with the transported parameters. Its entire continuation profile is correct by component closure. These independent prescriptions are admitted, and they commute with every transport. This verifies closure even for bodies quantifying over higher types; no component domain has been enlarged.

Interpret relational constants at $r$ by the prescribed component interpretations, with universally true finite-part extensions. Each designated entrance now witnesses its signature instance. The pure instances give Possibility+, and every unprovable closed pure identity has locally consistent negation, hence possible negation. Necessity of identity makes the identity false actually.

Moreover, if a pure existential instance is possible, its witnessing tuple at the realizing object can interpret the distinct matching names in a fresh interpretation there. Hence the corresponding closed named instance is locally consistent. Its empty-tuple entrance gives Possibly Witnessed Possibility, and therefore Witnessed Possibility.

The finite-part tests used above are admitted by choosing impossible component values. All the strong-atom, section and failed-recovery arguments therefore apply unchanged.

## The S5 orbit and the vanishing variant

At $s$ define an operator $M$ whose extension at an arrow to an old target $y$ tests its propositional argument at every automorphism of $y$. At a terminal target or throughout a component use the identity operator. This is an admitted profile in both constructions, using the whole component entity $\lambda p.p$ in the second.

On outgoing arrows the resulting box takes conjunction over the orbits under postcomposition by target automorphisms. These orbits partition the arrows, since the automorphisms form groups. The description remains valid after every transport by associativity. Thus the operator necessarily satisfies normality and the S5 laws, with ordinary necessity implying its necessity. At $s$ the true proposition $\{1_s\}$ fails $M$ because of $g$. It therefore fails $\Box_5$. The arrow $f$ refutes necessary Truth Implies Five-Necessity at $r$ in both models.

Finally, in the full terminal construction delete $j$ and $e$, retaining $f,g$ and the terminal arrows. The remaining arrows are closed under composition. The terminal argument still proves necessary McKinsey, and the S5 orbit is unchanged. The root singleton is now possible only at the identity, so it witnesses Vanishing Actuality as well as Strong Actuality. For Irrecoverability, again use the terminal point if the truth holds there. Otherwise no loss followed by recovery is possible: all endomorphisms at $s$ fix the incoming arrow $f$, and there is no return to $r$. Thus the root itself supplies the required witness.
