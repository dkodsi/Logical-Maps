# Two entrance countermodels and a relational Barcan theorem for tame rigidity

## Weak rigidity, entrances and tuple codes

Write $W(F)$ for weak rigidity. We use its persistence condition and its weak inextensibility condition. The latter says that, for every admitted test $Z$ of the same type,
$$
[\forall\bar x\,(F\bar x\to\Box Z\bar x)]\ \longrightarrow\ F\le Z.
$$
In particular, two weakly rigid relations with the same current extension are identical: apply weak inextensibility in each direction, using persistence of the other relation. Rigidity requires weak rigidity throughout the cone.

We use the action semantics of *Classicism*, Appendix D. An entity of relational type specifies an extension at each outgoing arrow, on tuples of the target domains. Transport is restriction by composition, and entailment is inclusion at every arrow. Identity is identity of whole entities, not equality of current extensions. All domain constructions below are recursive in type.

## A common entrance argument

Both constructions have objects $D,A,B,C$, with only the identity endomorphism at $D$, no arrows back to $D$, and exactly one arrow $d_U:D\to U$ for each other object $U$. Thus $f d_U=d_V$ for every tail arrow $f:U\to V$. At $D$ allow arbitrary extensions at its identity and arbitrary extensions invariant under the target symmetry groups at its other arrows. In the first construction the groups are trivial.

For a set $E$ of current tuples at $D$, let $T_D(E)$ have extension $g[E]$ at every arrow $g$ out of $D$, where the image is taken by whole-entity transport. These are admitted extensions: each transported tuple is fixed by every target symmetry. Moreover, at any tail object $U$, for any subset $L$ of $d_U[E]$, the analogous image profile $T_U(L)$ is admitted in both constructions. Indeed each tuple in $L$ has the same transport along all arrows to a given object, and those transports are fixed by target symmetries. Thus the profiles satisfy even the empty-pin or constancy requirements below.

An admitted image profile is rigid: it is persistent, and every test necessary on its current tuples contains all its arrow extensions. The same argument applies after transport, by composition. Consequently $D$ satisfies Rigid Comprehension and Tame Rigidity.

For Weakly Rigid Power, let $W(F)$ at $D$. Then $F=T_D(E)$ for its current extension $E$. Put
$$P_F=\lambda Y\, .\, W(Y)\land Y\le F.$$
Its current instances are exactly the $T_D(E')$ for $E'\subseteq E$. At $U$ its instances are exactly the $T_U(L)$ for $L\subseteq d_U[E]$: any weakly rigid instance has such a current extension and hence is identical to the indicated rigid profile. Each of these is the transport of $T_D(E')$ by taking $E'=E\cap d_U^{-1}[L]$. Thus $P_F$ itself is an image profile, indeed rigid. This argument works at every relational type.

## The convergent fan

All individual domains are singletons. Besides identities and the specified entrance arrows, take
$$i:A\to B,\qquad j:B\to C,\qquad k_n:A\to C\quad(n\in\mathbb N),\qquad k_\infty=ji:A\to C,$$
with the $k$'s distinct. There are no further arrows. At $B,C$ take full domains. At $A$ allow exactly the profiles whose extensions at $k_n$ eventually equal their extension at $k_\infty$. There are no other restrictions.

These domains are closed under every transport, including entrance transport, which is constant on the fan. For lambda closure, a finite environment transported from $A$ to $C$ along $k_n$ eventually agrees in whole values with its transport along $k_\infty$, since $C$ is terminal. Consequently a lambda body evaluated there gives exactly the same extension for all sufficiently large $n$, uniformly over its bound arguments. This applies also to bodies with higher quantifiers, which range over the same domains at $C$. Elsewhere there is no continuity restriction. Constants have the interpretations specified above. Thus the action interpretation is closed under the language of C.

At every object, every nonempty relational profile contains a singleton supported at an isolated outgoing arrow: a nonempty extension at $k_\infty$ also occurs at some $k_n$. Such a singleton profile is admitted and is an atom. Wherever instantiated, its transport is supported just at the target identity, on a single tuple, so is again an atom. This includes the entrance arrows, since there is just one arrow from $D$ to each tail object and no nonidentity endomorphisms. Thus Self-Atomicity holds necessarily. The identity-only true proposition at each object also witnesses Actuality.

To refute Tame Rigidity at $A$, let $p_n$ be the proposition supported just at $k_n$, and put $E=\{p_n:n\in\mathbb N\}$. Define a property $F$ of propositions at $A$ by
$$F_{1_A}=E,\qquad F_i=\{\bot_B\},\qquad F_{k_n}=F_{k_\infty}=\{\bot_C,\top_C\}.$$
It is admitted and persistent, including after transport. A test necessary on $E$ must contain the displayed extensions at $1_A,i$ and every $k_n$, by the images of $E$. Eventual constancy forces it to contain the extension at $k_\infty$ as well. Hence $W(F)$ at $A$. At $B$, however, $iF$ has just bottom as its current instance and has both propositions at $j$. The property with bottom alone at both arrows out of $B$ is an admitted countertest to weak inextensibility. Thus $F$ is not rigid. The entrance argument now gives the first model's claims.

## The omitted-individual model

Here use symmetric finite-pin profiles as in *Boolean Completeness does not imply Rigid Comprehension*, Definitions 15–18 and Proposition 20. Let $N$ be countably infinite with distinguished point $*$. The pinning bases at $A,C$ are copies of $N$, and at $B$ the base is $N\sqcup\{u\}$. The individuals at each of these objects are the copy of $N$, not the extra pin $u$. At $D$ both base and individual domain are $\{*\}$.

The endomorphisms at each tail object are all permutations of its base fixing $*$ and, at $B$, fixing $u$. These are also its symmetry group. The remaining tail arrows, all fixing $*$, are:

- $A\to B$: all bijections onto $N\subset B$;
- $B\to C$: all bijections of the entire pinning bases;
- $A\to C$: all injections with exactly one omitted point.

Composition is ordinary composition; in particular the last class is exactly the composites of the first two. Individual transport is restriction to individuals. The entrance maps send $*$ to $*$. This verifies the entrance equations and closure under composition.

At every relational type require target equivariance $R_{gf}=g[R_f]$ for target symmetries $g$, and a finite source pin $S$ such that parallel arrows agreeing on $S$ give equal extensions. At $D$ this gives exactly the domains in the entrance argument. Transport along $f$ is pinned by the image under $f$ of a source pin. In particular agreement on a pin gives equal transported **whole** relations, by postcomposition. Individuals have singleton pins. Taking the union of the pins of a finite environment therefore proves pinning of lambda extensions, uniformly over their bound arguments. Equivariance follows by change of variables under the target permutations, which act bijectively at all types by their inverses. This also verifies the quantifier clauses; constants are invariant and naturally transported. These are the symmetric action domains, with no restriction to a separately chosen class of tests.

For every nonempty hom-set the target symmetry group is transitive on its arrows. For $A\to C$ the required permutation extends the bijection between the two images by matching the omitted points. Thus a proposition at any object is exactly an arbitrary assignment of a truth value to each reachable **object**. Conversely every such assignment is equivariant and empty-pinned. Transport just restricts the assignment to reachable objects, so is surjective on propositions along every arrow. This proves necessary BF at $t$: given a universally necessary test on present propositions, lift any target proposition to check the test there. The proposition true just at the source object witnesses Actuality at each object.

At $A$ the universal property of individuals is weakly rigid. Persistence is immediate. A test necessary on every present individual contains all individuals at the endomorphisms and at arrows to $B$. At $f:A\to C$ it contains the image of $f$. If $c$ is the omitted point, choose an individual outside a finite pin of the test and outside $\{*\}$, and change its image to $c$, leaving the other images unchanged. The resulting arrow still omits exactly one point and agrees on the pin. Necessity on present individuals therefore forces $c$ into the test extension at $f$ as well. This proves weak inextensibility.

At $B$ the universal property fails weak inextensibility. Use the test which is universal at its endomorphisms and at $h:B\to C$ has extension $N\setminus\{h(u)\}$. It is equivariant and pinned by $\{u\}$, and necessary on each current individual, but not universal at $h$. Since the universal property transports to the universal property, Tame Rigidity fails at $A$. The common entrance argument establishes the remaining positive claims at $D$.

## Relational Barcan suffices with Weakly Rigid Power

This last result is a derivation in C, not an assumption about full domains. Weakly Rigid Power gives locally, at every relational type,
$$W(F)\longrightarrow\Box W(F).\tag{1}$$
Indeed $F$ is a current instance of $P_F$, whose persistence gives the conclusion.

Fix a relational argument type $\tau$. By BF at $\tau$, the universal property $U$ of $\tau$ is weakly inextensible, and it is persistent. Power makes $P_U$ weakly rigid. Applying (1) to $P_U$ gives $\Box W(P_U)$. Since $P_U$ is necessarily the property of being weakly rigid, its persistence throughout the cone gives
$$\Box\forall Y^{\tau t}\,[W(Y)\to\Box W(Y)].\tag{2}$$
This uses only local BF and local Power.

To cover arbitrary tuples, including individual arguments, put $c(\bar x)=\lambda H^{\bar\sigma t}\, .\,H\bar x$, of relational type $\tau$. This coding is necessarily injective, by application to coordinate equality tests. For $F^{\bar\sigma t}$ define
$$F^*=\lambda z^\tau\, .\,\exists\bar x\,(F\bar x\land z=c(\bar x)).$$
Necessarily $W(F)\leftrightarrow W(F^*)$. Persistence transfers by the definition and injectivity. For weak inextensibility in the forward direction pull a test $Z$ back to $\lambda\bar x\, .\,Z(c(\bar x))$. In the reverse direction push a test $V$ forward to $\lambda z\, .\,\exists\bar x\,(V\bar x\land z=c(\bar x))$. The necessary-on-current-instances hypotheses transfer in the indicated directions, and the resulting entailments transfer back by the definition and injectivity. These are admitted lambda tests, with no comprehension hypothesis. The empty tuple works as well, its code being $\lambda p\, .\,p$.

Apply (2) at this $\tau$ and use the necessary equivalence in both directions. At every accessible point every weakly rigid $F$ is necessarily weakly rigid, hence rigid. This proves Necessary Tame Rigidity at every relational type.
