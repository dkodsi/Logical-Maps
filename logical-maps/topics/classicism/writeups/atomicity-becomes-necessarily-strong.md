# Atomicity, weak rigidity and two entrance constructions

## 1. Stability of weak rigidity

Write $W(F)$ for weak rigidity, expanding it on current arguments as

$$W(F)=\forall\bar x\,(\Box F\bar x\lor\Box\neg F\bar x).$$

In particular $W(p)=\Box p\lor\Box\neg p$. Suppose that being weakly rigid is necessarily weakly rigid, at every relational type. We use the normal reflexive and transitive modal reasoning of C.

First, for every current relation $F$, including a proposition, we have

$$W(F)\to\Box W(F),\qquad \neg W(F)\to\Box\neg W(F).\tag{1}$$

For a current proposition $q$, if $\Diamond q$ then $\Box\Diamond q$: otherwise $\Diamond\Box\neg q$, hence $\Diamond W(q)$, hence $W(q)$ by (1), which together with $\Diamond q$ implies $\Box q$. Consequently every boxed condition on current parameters is decided necessarily. Indeed its truth persists by transitivity and its falsity persists by the preceding observation applied to its negated matrix.

Suppose first there is a current $p$ with $\neg W(p)$. We claim the following witness-lifting principle, for every argument type, including individuals:

$$\Diamond\exists x\,F x\ \longrightarrow\ \exists x\,\Diamond F x.\tag{2}$$

Otherwise $\forall x\,\Box\neg F x$. Both $F$ and $G=\lambda x.(F x\land p)$ are therefore weakly rigid. By (1) both are necessarily weakly rigid, while necessarily $p$ is not weakly rigid. But at any possible instance $F x$, weak rigidity of $F$ gives $\Box F x$, and weak rigidity of $G$ gives either $\Box(F x\land p)$ or $\Box\neg(F x\land p)$. These imply respectively $\Box p$ or $\Box\neg p$, a contradiction. This argument does not assume that the possible instance already has a current representative.

At any relational type write

$$D(U,V)=(U\le V\lor U\le\neg V).$$

The Boolean order conditions here are boxed conditions, so each is necessarily decided on current parameters. The same holds for nonzeroness. In a Boolean algebra a nonzero element is an atom exactly when it decides every element: intersecting it with an arbitrary competitor proves the forward direction, and applying the decision to a nonzero subelement proves the converse.

Let $U$ be a current atom. For each current $V$, therefore, $\Box D(U,V)$. By (2) applied to the predicate $\lambda V.\neg D(U,V)$, we obtain $\Box\forall V\,D(U,V)$. Thus $U$ is strong. Moreover its strength persists, by stability of nonzeroness and transitivity.

Assume local Atomicity. For each current $X$, either its being zero persists, or there is a current strong atom below it whose strength and inclusion persist. Hence

$$\forall X\,\Box\bigl(X=0\lor\exists U\,(\operatorname{SAtom}(U)\land U\le X)\bigr).$$

Another application of (2), to the failure of the parenthesized condition, gives necessary Strong Atomicity.

In the remaining case $\forall p\,W(p)$, every true current proposition is necessary. For each current atom $U$ this applies to $\forall V\,D(U,V)$, making $U$ strong. It then applies to the resulting Strong Atomicity sentence at each type. This completes both cases. Strong Atomicity implies Atomicity by reflexivity and the Boolean characterization, so the argument gives all three stated implications.

## 2. A periodic entrance between retracts

We use the intensional action interpretation of **Background: Classicism**, Appendix D. A relation has an extension of argument tuples at every outgoing arrow; transport takes the corresponding continuation profile. Application reads the current extension. Boolean operations are coordinatewise and order is inclusion at all coordinates. The following constructions specify the admitted profiles, not merely their current coextensions.

Take objects $r,s,t$. There are arrows $h_i:r\to i$ and $u_i:i\to r$ for $i=s,t$, satisfying $u_i h_i=1_r$, and an additional arrow $d:s\to t$ satisfying

$$d h_s=h_t,\qquad u_t d=u_s.$$

Use the category presented by these generators and equations. Explicitly, besides identities and the displayed arrows, there are the four arrows $h_j u_i:i\to j$. These are the arrows factoring through $r$ between upper objects, distinct from their identities and from $d$. Composition reduces by the displayed equations.

Individuals at $r,s$ are singletons; at $t$ they are $\mathbb Z\sqcup\{*\}$. The maps into $t$ from singleton domains select $*$, and the maps to singleton domains are unique. Integer translations act externally on these domains, fixing $*$.

Inductively, at each relational type with argument-tuple domains $P_r,P_s,P_t$, take the following profiles:

* At $r$, a triple $X=(R,Y_s,Y_t)$ with $R\subseteq P_r$ arbitrary and $Y_i\subseteq P_i$ invariant under every integer translation.
* At $t$, a pair $(C,X)$ with $C\subseteq P_t$ arbitrary and $X$ a whole root entity.
* At $s$, a triple $(A,B,X)$ with $A\subseteq P_s$ arbitrary, $B\subseteq P_t$ fixed by some finite-index subgroup of the translations, and $X$ a whole root entity.

Translations act on tuple sets by direct image and trivially on root entities. This inductive action preserves all the stated restrictions. The transport maps are

$$h_tX=(Y_t,X),\qquad h_sX=(Y_s,Y_t,X),$$
$$u_t(C,X)=X,\qquad u_s(A,B,X)=X,\qquad d(A,B,X)=(B,X).$$

These satisfy the category equations and commute with translations. The remaining transports are their composites. The descriptions recover every coordinate: for example at $s$ the actual extension is $A$, the $d$-extension is $B$, and the extensions at arrows through $r$ are supplied by $X$.

For lambda closure, use the current satisfaction set and the corresponding abstract on transported parameters at each arrow. Translations preserve satisfaction, including literal equality, modal operations and quantification over the entire admitted domains, since they are bijections commuting with transport. At $r$ the parameters transported by either $h_i$ are translation fixed as whole entities. Thus both required upper extensions are invariant. At $s$ the parameters transported by $d$ are fixed by a common finite-index subgroup: intersect their finitely many period subgroups. The entire $d$-extension of the abstract is therefore periodic. At both upper objects the component through $r$ is precisely the abstract on the projected root parameters. No restriction is imposed on current extensions there. These checks, together with the category equations, give term closure and naturality inductively, also for partially applied relations. Arbitrary current extensions distinguish unequal entities at each object, so equality is literal identity. Interpret individual names by $*$ and relational names by top, coherently under transport.

Every arrow out of $r$ is split monic on every domain. Thus distinctness is necessary there. At propositional type all extension coordinates are bits and both invariance restrictions are vacuous. All three scalar domains are finite Boolean algebras, establishing necessary propositional Atomicity.

For Functional Choice at $r$, let a serial relation be given and choose in ZFC a function $f:D_\sigma(r)\to D_\tau(r)$ selecting its current witnesses. Here $\tau$ is relational, possibly propositional. Define a root operation with current section at $x$ equal to the current extension of $f(x)$. At $h_i$ prescribe its section at $h_i x$ to be the current extension of $h_i f(x)$, and use empty sections elsewhere. These prescriptions are well-defined by injectivity. Both the specified input points and their output extensions are translation fixed, so the resulting upper extensions are invariant. This is an admitted operation. Its application to $x$ agrees with $f(x)$ in all three root coordinates, hence literally equals it. This proves the full schema, not just selection up to current coextension.

At $s$ consider the property of individuals $(\varnothing,\mathbb Z,0)$. A nonzero subelement has a nonempty periodic subset of $\mathbb Z$ in its middle coordinate and zero elsewhere. If its period is $m>0$, an occupied residue class modulo $m$ contains two occupied classes modulo $2m$. Restricting to one of them gives a proper nonzero admitted subelement. Thus this property has no atom below it. The arrow $h_s$ witnesses failure of necessary relational Atomicity at $r$.

## 3. An ordered sequence cover

The next construction modifies the entrance method of **Replicated entrances to graded permutations**. The isolated entrances are now comparable by continuation. This prevents unions of their atoms from being self-atoms.

At an upper object $s$ take the free monoid $M$ on a letter $a$ and letters $b_z$ indexed by $z\in 2^{\mathbb N}$. Composition is concatenation, with continuations on the left. Individuals are singletons. For every relational type take all profiles of tuple extensions on $M$ with the following restriction: there is a finite $l$ such that the extension at a word depends only on its pattern of $a$ and $b$ letters and the first $l$ bits of each $b$ index. The bound is uniform over words. Transport is $(mX)_k=X_{km}$.

This restriction survives transport. Two words with the same truncated description transport a parameter with bound $l$ to identical whole profiles, since prepending any word preserves their agreement. Taking the maximum of finitely many parameter bounds therefore admits every lambda abstract, including ones with higher quantifiers and identity. The identity extension is unrestricted. Every nonzero profile contains a self-atom: restrict to one occupied tuple, one witnessing word length and its truncated word description. Whenever the restriction is instantiated after transport, the witnessing length has already been reached. Its transport then has exactly one current tuple and no proper continuation, and is an atom.

Nevertheless the proposition supported on all one-letter words $b_z$ has no atom below it. For any nonzero subprofile, an occupied truncated description can be split into two admitted nonempty parts by testing the next bit.

Adjoin $r$ with only its identity entering it, and arrows $e_i:r\to s$ for $i\in\mathbb N\cup\{\infty\}$. Put

$$a e_i=e_{i+1},\qquad b_z e_i=e_\infty,$$

where $\infty+1=\infty$. Freeness gives the action of every word and hence associative composition. Root individuals are again singletons. A root relation has arbitrary current extension and extensions $L_i$ of upper tuples at the entrances, with $L_i=L_\infty$ for all sufficiently large finite $i$. Its transport at $e_i$ has extension $L_j$ at $m$ whenever $m e_i=e_j$. This upper profile is admitted with bit bound zero.

For an abstract at $r$, outside a finite initial segment each parameter's transports at $e_i$ and $e_\infty$ agree as whole upper entities: every continuation stays in the tail or goes to infinity. Thus the abstract's extensions agree there on all upper argument tuples. This gives precisely the required eventual equality, and the composition rule gives naturality at every arrow. Current extensions are unrestricted at both objects, providing separating identity tests. Use the singleton individual and top relations for names. These arguments verify the action interpretation throughout the type hierarchy.

A single tuple confined to the root identity is a strong atom. So is a single tuple confined to one finite $e_n$: at $e_i$ for $i\le n$ it becomes supported on exactly the word $a^{n-i}$, at the same tuple; elsewhere it becomes bottom. Such a one-word profile is an upper atom, and every further transport is again a one-word singleton or bottom. Every nonzero root profile contains one of these two kinds of strong atoms, since an occupied limit extension is occupied at finite entrances as well. Together with upper Self-Atomicity this proves necessary Self-Atomicity.

Finally let a root self-atom be given. If currently instantiated, it is already a root atom and hence strong by the density just proved. Otherwise choose the least finite occupied index $i$, which exists by eventual equality. At $e_i$ its transport must be an atom. It therefore has only one current tuple and no other occupied extension, since the current singleton alone is an admitted subprofile. Every later finite index is reached by a power of $a$, and infinity by a $b$ letter. All these extensions must consequently be empty. The original self-atom is exactly the isolated singleton at $e_i$, already shown strong. This proves the local self-atom principle at every relational type. The atomless upper proposition supplies the required failure of necessary Atomicity.
