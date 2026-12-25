# Four action models separating local and necessary atomicity principles

## Action-model conventions

Use the action semantics of Classicism, as in the public coalesced-pinned-substitutions-root construction. A relation at an object $s$ has an extension at each arrow $f:s\to v$, a subset of the product of the argument domains at $v$. For propositions the product is a singleton. Transport along $f$ precomposes the table: the extension of $fX$ at $g$ is the extension of $X$ at $gf$. Equality is equality of whole entities, not current coextension. Entailment is coordinatewise inclusion.

Domains below are constructed in type order. Unless restricted explicitly, tables are unrestricted. Thus a singleton tuple at a single arrow is an atom of an unrestricted table algebra. An atom is strong precisely when each transport is bottom or an atom: the deciding condition in the definition of strong atom is the Boolean-algebra characterization of minimal nonzero elements, with bottom also allowed.

In checking abstraction we use the following observation. At an arrow, the extension defined by a matrix is computed at its target with the transported parameters. Consequently equal transported parameter tuples at a common target give equal extensions, even for matrices with higher quantifiers. Isomorphisms of the entire target cones likewise carry these extensions to one another, by induction on terms, since they biject the quantified domains. This verifies the indicated table restrictions without restricting the complexity of matrices. Constants throughout can be interpreted by bottom at relational types and a common fixed individual at type $e$.

## The split limit

Take objects $v,b$. The endomorphisms of $v$ are $\mathbb N\cup\{\infty\}$ under addition with absorbing infinity and identity zero. There are arrows $d:v\to b$ and $a:b\to v$, with

$da=1_b,\quad ad=\infty,\quad dn=d,\quad na=a$

for every endomorphism $n$ of $v$. There are no other arrows. These rules are associative: the absorbing element acts as the composite $ad$, and all the mixed products reduce by the displayed rules. Individuals are a singleton. Evaluate at $v$.

At $b$ use all tables. At $v$ require the extensions at finite $n$ to be eventually equal to the extension at $\infty$; the coordinate at $d$ is independent. Finite shifts preserve this condition, as does infinity. Transport along $a$ produces a table constant on the endomorphisms of $v$, and transport along $d$ lands in the unrestricted domain. For every admitted parameter $X$, sufficiently large finite $n$ satisfy $nX=\infty X$ as whole entities: all their subsequent finite-shift coordinates have stabilized, and the coordinates at infinity and $d$ agree. The abstraction observation therefore proves closure.

Every finite-shift transport is onto at every type: prepend arbitrary finitely many extensions to the desired sequence, leaving the limiting and $d$ coordinates unchanged. Transport along $d$ is onto by $da=1_b$. For Barcan in its existential dual, suppose $F$ has a witness at an arrow. At finite shifts and at $d$ lift the witness by surjectivity. At infinity the very same witness belongs to the extension of $F$ at a sufficiently large finite shift, where it lifts. This includes individuals and arbitrary higher types.

At each object the outgoing arrows are linearly preordered by continuation. At $v$ the finite shifts occur in their usual order, followed by the mutually reachable $d$ and infinity; at $b$ the two arrows are mutually reachable. This proves .3 at both objects: two arrows witnessing the failure of its two disjuncts cannot be comparable.

At $b$ the proposition supported just at $a$ is an atom. Its transport along $a$ is true and contains every finite shift, hence is not an atom, since the singleton zero coordinate is admitted. This refutes both indicated necessary principles.

## Two levels of support restriction

Let $A$ be countably infinite, $i,j$ distinct members, $h$ their transposition, and $o$ a different member. At a terminal object $z$ use individuals $A$ and, recursively, all subsets of argument products having finite support under the full permutation group of $A$. A support is a finite set whose pointwise stabilizer fixes the entity. The action on relations is the induced action on subsets. These domains are permutation invariant and closed under abstraction by equivariance, using the union of the parameter supports.

Use the thin chain $r<b<z$, with singleton individuals at $r,b$ transported to $o$. At $b$ allow arbitrary current extensions and any terminal value fixed by $h$. At $r$ allow arbitrary extensions at $r,b$ and any terminal value supported by a finite subset of $A\setminus\{i,j\}$. These prescriptions are compatible with transport. At $z$ the transported parameters satisfy the respective invariance or support condition, so equivariance proves closure at both earlier objects. No invariance is required of their current extensions.

Suppose $F$ at $r$ is necessarily instantiated. At $r$ and $b$ independently choose singleton subextensions. At $z$ let $S$ be a finite support of its terminal value avoiding the pair. Given a witness $y$ there, move a finite support of $y$ away from the pair by a permutation fixing $S$. The resulting witness still satisfies the terminal property and its singleton has support avoiding the pair. These three extensions constitute an admitted $G\le F$ with exactly one witness everywhere. This argument works for any argument type, including individuals.

All propositional tables on this chain are unrestricted, so their singleton arrows are strong atoms and establish necessary strong atomicity. But at $b$ the property of individuals with empty current extension and terminal value $\{i,j\}$ is an atom: neither proper nonempty subset is fixed by $h$. At $z$ it splits. This proves the second record.

## Atomless variant

Keep $b,z$ just constructed. Make a new evaluation object $s$ with singleton individuals and loops all self-maps of a countably infinite auxiliary set, composed as functions. Add an absorbing entrance to each of a Cantor space of independent copies of $b,z$, entering at $b$. Thus precomposing an entrance by any loop leaves it unchanged. The entrances preserve the individual $o$.

Use the independent-coordinate construction of public paired-sites-with-barcan: a relation at $s$ has a loop table pinned by finitely many auxiliary sites and a locally constant section of whole $b$-entities over Cantor space. Loops precompose the table and fix the section. Entrance transport evaluates the section, with subsequent transport as in the copy. This respects identities and composition; a loop sends a pin to its image. The union of parameter pins determines the transported parameters along loops, and their section values are jointly locally constant. The abstraction observation proves closure.

A nonempty scalar loop table splits by testing the image of a fresh site, since maps with either of two prescribed fresh images can agree on the original pin. A nonzero section splits by dividing a nonempty clopen patch of constant nonzero value into two nonempty clopens. The coordinates are independent, so there are no propositional atoms at $s$. At all proper successor objects every propositional atom is strong, as above. The intermediate relational counterexample persists in every copy.

## A doubled arrow at an unisolated cut

Take the ordered objects $r<b<d<T$, where $T=\mathbb Q_{\ge0}$ in its usual order. Write $u=0$ for its first point. Use the thin forward category except for two arrows $d\to u$. They coalesce on precomposition from either earlier object and on postcomposition to any strictly later object. All other composites are forced; these rules are associative. Individuals are a singleton. Use unrestricted tables except at $r$.

Here is the precise root restriction. For some rational $c>0$, whenever $x,y\in T$ are below $c$, every order isomorphism $[x,\infty)\to[y,\infty)$ fixing $[c,\infty)$ pointwise must carry the extension at $r\to x$ to the extension at $r\to y$. The action on argument tuples is that induced recursively by the isomorphism of the unrestricted tail cones. Other coordinates are arbitrary. Such isomorphisms exist by the order type of the rational intervals. Decreasing $c$ preserves the condition.

In fact each such isomorphism carries the entire transport at $x$ to the transport at $y$: restrict it to each later final segment below $c$, and use the identity at and above $c$. Thus taking the minimum of finitely many parameter bounds verifies abstraction, including higher quantification. All nonidentity transports from the root land in unrestricted domains.

At every nonroot object each singleton-arrow tuple is a self-atom: when instantiated, its transport is a singleton at the target identity, since there are no nonidentity endomorphisms. These atoms give self-atomicity there. At the root every singleton-arrow tuple except one over $u$ is admitted, by choosing a sufficiently small bound for a positive tail coordinate. Each is strong: no such arrow has two continuations from a fixed intermediate arrow giving that composite. A nonempty extension over $u$ forces a nonempty extension at some positive point by the root restriction. Hence these admitted singletons suffice for root self-atomicity as well.

Finally all root arrows are comparable by continuation. A root self-atom instantiated currently must itself be an atom; the admitted singletons just exhibited show that every root atom is one of them. Otherwise, if instantiated at a proper arrow, it must transport there to an atom of the unrestricted algebra, supported only at identity with one tuple. Two distinct occupied arrows are therefore impossible by comparability, and two tuples at one arrow are impossible as well. The exceptional singleton over $u$ is inadmissible. Thus every root self-atom is strong.

At $b$, however, the proposition supported only at its unique arrow to $u$ is an atom. Its transport to $d$ contains exactly the two arrows to $u$, which the unrestricted propositional domain separates. This is the required failure of necessary strongness.
