# Split Cohen stitching

There is a model of Classicism in which propositional atomicity holds necessarily, distinctness is necessary at every type at the designated point, and functional choice holds there at every admitted pair of types. Nevertheless relational atomicity fails at that point. The construction uses the invariant-name method of the public stitched Cohen model with a coalesced middle world, but replaces the intermediate object and sinks by split extensions of the root.

## The category

Take objects $r$ and $s_i$ for $i\in\mathbb N$. Generate the category by

$h_i:r\longrightarrow s_i,\qquad k_i:s_i\longrightarrow r,$

subject just to $k_i h_i=1_r$. The arrows out of $r$ are $1_r$ and the $h_i$. Out of $s_i$ they are $1_{s_i}$, $k_i$, and all the $h_j k_i$, including $h_i k_i$. In particular $h_i k_i$ is not the identity. These lists follow by cancelling every adjacent return from a departure.

The retractions are essential: they will allow an operation specified on root arguments to have prescribed values on their images without conflicting prescriptions.

## Domains and transport

Use ordinary Cohen forcing over a ground universe $V$, with generic real $c$ and extension $V[G]$. As usual the construction can equivalently be read using the forcing theorem, with the asserted model properties forced by the top condition. No additional set-theoretic hypothesis is needed.

Use a singleton individual domain throughout, with identity transports. Write $A_\tau$ for a root domain and $S_\tau$ for the domain common to the $s_i$, using copies where necessary. For a list of types use the product notation $A_{\bar\sigma}$ and $S_{\bar\sigma}$, including the singleton empty product.

An invariant name is one whose equality with each of its transforms by a finite bit-flip is forced by the top condition. For $\tau=\bar\sigma t$, let $Q_\tau$ be the ground set of invariant names for subsets of $S_{\bar\sigma}$, modulo equality forced by the top condition. Define, in order of type complexity,

$A_\tau=\mathcal P^V(A_{\bar\sigma})\times(Q_\tau^{\mathbb N})^V,$

$S_\tau=\mathcal P^{V[G]}(S_{\bar\sigma})\times A_\tau.$

Here and below the ground domains in extension coordinates are interpreted by their check-names. The definition is well founded: the name for $S_{\bar\sigma}$ is already available when forming $Q_\tau$. One can take representatives of bounded rank by using names for subsets of the fixed named set, with their membership Boolean values; replacement and ground choice then suffice.

For $P=(E,([u_j])_j)$ put

$h_iP=(u_i^G,P),\qquad k_i(D,P)=P.$

An entity's first coordinate is its current extension. The formulas for transport satisfy the defining equations of the category literally. On composites use composition of these maps.

Thus a root relation has its actual extension and one extension at each departure. A relation at $s_i$ has its actual extension and a complete root profile specifying all its values after return. Importantly, its actual extension need not have an invariant name.

## Verification of Classicism

We recall the elementary forcing facts needed for the domains. Finite bit-flips make any two Cohen conditions compatible after transforming one of them. Consequently a sentence with invariant names and ground parameters is decided by the top condition: opposite decisions could be transformed into compatible opposite decisions. In particular equality of invariant names in the extension is precisely equality forced by the top condition. An invariantly named subset of a ground set belongs to the ground universe, by deciding membership separately for each ground element. Objects uniquely defined from invariant names by invariant definitions have invariant names.

The domains, transports and extension relations just specified have invariant names. For the evaluation of the root coordinate classes one can choose a ground representative function; the resulting evaluation graph is invariant since each representative is invariant up to forced equality. This also verifies the assertion for the whole many-sorted structure, by the type recursion.

Interpret a relation on a full tuple by current membership at the source and by membership of the transported tuple in the transported relation at every outgoing arrow. These truth profiles are admitted propositions. At the root, each departure truth value is decided by invariance, with the sequence of decisions in $V$. At $s_i$ the current truth value is unrestricted and its return profile is the root application. Application therefore commutes with transport, including on every composite.

More generally, evaluate an abstraction at an object by taking, at each outgoing arrow, the extension of its body at the target with the parameters transported along that arrow. Bound variables there range over the entire target domains. At the root the current extension is ground: membership of each ground tuple is decided by the preceding forcing argument. Each departure extension has an invariant name, since the transported parameters do, and the sequence of its name classes is ground by the uniform definition of satisfaction. At $s_i$ the current extension is an unrestricted subset in the extension universe, and its return component is the root abstraction on the returned parameters. This gives exactly an element of $S_\tau$.

These prescriptions agree under transport: after $h_i$ the return component is the original root abstraction because $k_i h_i=1_r$, and after $k_i$ all further values are those prescribed by that root abstraction. They also give partial application by taking sections, or equivalently by abstracting the remaining arguments. This proves closure for curried types, including abstractions with higher quantifiers and modal operators. The satisfaction recursion uses only the named domains, extension relations and arrow maps, so the invariance argument applies at every formula complexity.

Equality is literal equality of the profiles. At the root this follows from the forced-equality quotient and the decision of equality; at $s_i$ the current extension and return profile determine the pair. Thus equality is not being identified with current coextension. The profile construction gives the usual extensionality and abstraction interpretation of Classicism. For any signature choose root denotations for its constants and their indicated transports elsewhere; the return equations ensure coherence. The results below require no special denotations.

## Propositions and distinctness

At the root the propositions are exactly the ground subsets of the set of outgoing arrows. Indeed the name classes for truth bits are just the two constant classes. At $s_i$ they are an arbitrary current bit together with a root proposition, that is, a subset of the outgoing arrows whose return part is ground.

In either case the propositional order is inclusion of truth profiles. Every nonempty admitted profile contains a singleton profile, and every such singleton is admitted and has no proper nonzero subprofile. This proves propositional atomicity at every object, hence its necessity at $r$.

Every $h_i$ is injective at every type, since $k_i h_i$ is the identity. These and the identity exhaust the arrows from $r$. Consequently every pair of distinct root entities remains distinct along every outgoing arrow. This is the local schema of necessary distinctness, not a claim that the return maps are injective.

## Functional selection

Let $U$ be a serial root relation of type $\sigma\tau t$, where $\tau=\bar\delta t$. Its current extension is a ground relation on ground sets. Seriality therefore gives, by ground choice, a ground function $f:A_\sigma\to A_\tau$ with $U(y,f(y))$ currently true for every $y$.

We construct an operation $X$ of type $\sigma\tau$. Its current extension on $(y,\bar z)$ is membership of $\bar z$ in the current extension of $f(y)$. At departure $i$ prescribe the extension

$D_i=\{(h_i y,\bar w):y\in A_\sigma,\ \bar w\in\operatorname{ext}(h_i f(y))\}.$

Here $\operatorname{ext}$ means current extension at the indicated object. Each $D_i$ has an invariant name uniformly in $i$, using the ground function and the named transport maps. Thus these coordinates are admitted. Injectivity of $h_i$ makes the section at $h_i y$ exactly the extension of $h_i f(y)$, even on arguments not transported from the root.

It follows that $Xy=f(y)$ literally: the current extensions agree and so do all departure extensions. This proves functional choice, including propositional outputs and arbitrary higher argument types. Restricting to functional serial relations proves plenitude as well.

## An atomless interval

The set $S_t=2\times A_t$ is a ground set and contains a ground sequence of distinct elements. Hence the Cohen extension has new subsets of $S_t$, by coding the Cohen real along that sequence.

Fix departure $0$. At $s_0$ consider the following collection of entities of type $tt$:

$L=\{(D,\bot_{tt}):D\subseteq S_t,\ D\notin\mathcal P^V(S_t)\}.$

This collection is nonempty and has an invariant name, using the ground power set as a parameter. Form a root predicate $F$ of type $(tt)t$ with empty current extension, departure extension $L$ at $0$, and empty extensions at all other departures. It is admitted and nonbottom.

For any nonbottom root $W\le F$, its only possibly inhabited extension is the one at departure $0$. That extension is a nonempty invariantly named subcollection of $L$. It cannot be a singleton: the unique member would have an invariant name, hence so would its first coordinate, which is a subset of the ground set $S_t$ and would therefore be ground.

Choose two distinct members of this extension. Their first coordinates differ at some $b\in S_t$. The test that the first coordinate contains $b$ has an invariant name because $b$ is ground. Intersecting the departure extension of $W$ with this test and leaving all other coordinates empty gives an admitted root predicate strictly between bottom and $W$. Both strict inequalities are witnessed at departure $0$.

Thus no nonbottom entity below $F$ is an atom. This refutes relational atomicity at the designated root, simultaneously with all the positive schemas proved above.
