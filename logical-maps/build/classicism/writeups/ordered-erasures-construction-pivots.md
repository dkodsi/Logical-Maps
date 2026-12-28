# Ordered erasures [equivalence relations below points]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Inextensible Comprehension.** Necessarily, every relation, including a proposition, is coextensive with an inextensible one.
- **□Boolean Completeness (type t).** Necessarily, every property of propositions has a greatest lower bound.
- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **□Atoms are self-atoms.** Necessarily, at each relational type, every atom is a self-atom: necessarily, if it is instantiated, it is an atom.
- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **No Pure Contingency.** Each closed sentence of the pure language, if true, is necessary. This is a sentence schema, not a quantifier over propositions.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **No Contingency (signature Σ).** Each closed sentence of the language of the fixed signature Sigma, if true, is necessary. A sentence schema, standing to No Pure Contingency as Possibility Maximalism (signature Σ) stands to Possibility Maximalism (pure).
- **B for sentences of Σ.** The B instance for every closed sentence of the language of the fixed signature Sigma.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

Each object has an infinite set of [[words-and-coefficients|index points]], which are not individuals. The points are linearly ordered, and may have further structure. Each arrow acts on them as an isomorphism from a final segment of the points of its source, possibly all of them, onto a final segment of the points of its target, possibly all of them. The points outside this domain are *erased* by the arrow. A composite acts as the composite partial map, so a point is erased by a composite if either step erases it.

There is one individual at each object. An entity of relational type assigns to each outgoing arrow an extension over the domains at its target. Unless the text below makes an exception, it must have a finite [[pinning|pin]], where agreement on a pin includes agreement about which points are erased, and it must obey the [[symmetry-constraint|symmetry constraint]] for the automorphisms of the structure at the target of each arrow.

There is one object. Its arrows are *erasures*: isomorphisms from a part of the structure onto the whole of it. The structure is a countable dense order without endpoints, with an equivalence relation $E_a$ on the points below each point $a$. It is homogeneous: whenever a finite substructure can consistently be extended by one point, such a point exists. The part that survives an erasure is either everything or a final segment with no least point, above an initial segment with no greatest point. Relational constants denote top.

*A member of the group Erasures, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □.3, □BF, □Atomlessness, □Truths are ND-necessary.

Initial cuts are linearly ordered. Interpolation of finitely many pins lifts the required tables. Moving a cut inside a gap splits nonzero tables and supplies the local truth guards.

*Write-up: [ordered-erasures](ordered-erasures.html). Address: `ordered-erasures-construction-pivots#common`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Inextensible Comprehension, □Boolean Completeness (type t). Fails Transversal.

The equivalence relation below a pivot is visible in the current extension. A selected name would be fixed by every automorphism fixing the pivot and the selector’s finite pin pointwise and preserving the chosen class of predecessors setwise.

*Write-up: [ordered-erasures](ordered-erasures.html). Address: `ordered-erasures-construction-pivots#pivots`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Grz.

The argument bounded-rank-grz at the identity of every reachable object gives Grz there, so Grz is necessary.

*General argument `arguments/bounded-rank-necessary-grz`. It requires that At every object reachable from the evaluation point the condition bounded-rank-on-finite-sets holds. Here: The rank $r_N(h)\in\{0,\dots,|N|\}$ is the number of points of $N$ that $h$ erases. Later arrows erase no fewer. If $m\circ h$ erases no more, then $m$ is defined on all the surviving points of $h(N)$ and is there a finite partial isomorphism, so it agrees on them with an automorphism $g$, and $m\circ h$ agrees with $g\circ h$ on $N$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Potential Infinity (type e).

Let $n$ bound the number of individuals at the objects reachable from the evaluation point (in a Kripke-style model, at the worlds the evaluation point sees). The numeral $\operatorname{Suc}^{n+1}_e\mathbf 0_e$ is a closed term, and it denotes a finite cardinality, zero and the successor of a finite cardinality being finite cardinalities in C. At the identity arrow of a reachable object it holds of no property: a property it holds of has $n+1$ instances any two of which are distinct, hence literally distinct, identity being reflexive, and there are at most $n$ individuals there. A closed sentence holds at an arrow out of the evaluation object exactly when it holds at the identity arrow of the arrow's target, so at no world does that numeral hold of a property. So Potential Infinity (type $e$) fails, at that number. No choice is used.

*General argument `arguments/boundedly-many-individuals`. It requires that There is a natural number $n$ such that every object reachable from the evaluation point has at most $n$ individuals. Here: One individual at each object, so the bound is 1. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds □.3.

The argument comparable-dot-three at the identity of every reachable object gives .3 there, so .3 is necessary.

*General argument `arguments/comparable-necessary-dot-three`. It requires that At every object reachable from the evaluation point, any two arrows out of it are comparable, one a left multiple of the other. Here: The part that survives an arrow is everything or lies above its cut, so of any two arrows $h,k$ one, say $k$, erases everything that the other does. Then $k=(k\circ h^{-1})\circ h$, and $k\circ h^{-1}$ is an arrow. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Finite Rigidity.

The argument [[finite-rigidity-pinned-size-classes]] with propositions in place of individuals, which needs only infinitely many propositions and so applies with a single individual. Call an intension *codomain-constant* if its value at an arrow depends only on the arrow's codomain; transport keeps an entity codomain-constant with the same values, and a codomain-constant entity whose values are closed under the symmetries is in the domain. Let $V$ be the evaluation object. Transport by a symmetry $g$ of $V$ is a bijection of each domain at $V$, $g^{-1}$ undoing it. For a set $S$ of $n$ propositions at $V$, the disjunction $D_S$ of their haecceities has extension $S$ at $1_V$, identity being literal there; its transport by $g$ has extension $(D_S)_g$, which is the image of $S$ under transport by $g$ (a symmetric entity has $Y_{g}=g\cdot Y_{1}$), again of size $n$. So the $D_S$ with $|S|=n$, for different $n$, lie in different orbits of $G_V$ on entities of type $tt$, and since there are infinitely many propositions there are such $S$ of every finite size. For a set $A$ of positive integers let $Y_A$ be the codomain-constant intension of type $(tt)t$ whose value at an arrow into $V$ is the union of the $G_V$-orbits of the $D_S$ with $|S|\in A$, and $\varnothing$ at arrows into other objects: its values are closed under the symmetries, so it is in the domain, and the $Y_A$ are pairwise distinct. Let $C$ be the codomain-constant intension of type $((tt)t)t$ whose value at each arrow into $U$ is the set of codomain-constant entities of type $(tt)t$ in the domain at $U$; each of these is fixed by every transport, so $C$'s values are closed under the symmetries and $C$ is in the domain. $C$ is persistent, since transport keeps entities codomain-constant. It is inextensible: at a world $k$, every member $B$ of $C$ at a later world $mk$ is $(mk)\cdot Y$ for the codomain-constant $Y$ at $V$ with $B$'s values at the codomains reachable from $mk$'s codomain and $\varnothing$ elsewhere (in the domain, as $B$'s values are closed under the symmetries), and $k\cdot Y$ is a member of $C$ at $k$; so a tester necessarily true at $k$ of the members of $C$ there is true at $mk$ of $B$. So $C$ is rigid, with the infinitely many members $Y_A$ at $V$. It is not [[finite-relations|finite]] in the model: the codomain-constant intension true at each arrow of the cardinalities that hold, at the identity of its codomain, only of relations with finite extension there has values closed under the symmetries (transport by a symmetry carries a symmetric relation's extension at the identity bijectively onto that of its transport) and so is in the domain; it holds of $\mathbf 0$ and, identity being literal at $1_V$, is closed under successor there, so a finite cardinality holding of $C$ would give $C$ a finite extension. So Finite Rigidity fails at type $((tt)t)t$. No choice is used. In a model without symmetries this is [[finite-rigidity-codomain-constants-propositions]] one type higher; the point of the argument is that a symmetry requirement does not block it, since the symmetries preserve the sizes of finite extensions.

*General argument `arguments/finite-rigidity-invariant-proposition-classes`. It requires that The model is an action model, its domains perhaps restricted, with tables compared exactly (not only up to a filter). Write $G_U$ for the symmetry group of an object $U$ (its identity alone in a model without symmetries), a group of arrows $U\to U$ acting on the domains at $U$ by transport. At every object reachable from the evaluation point the domain of each relational type holds every intension whose value at an arrow depends only on the arrow's codomain $U$ and is a set of tuples of entities at $U$ closed under transport by $G_U$; and identity at every type is literal at the identity arrow of the evaluation object. Here: Entities are tables compared exactly, pinned and symmetric. An assignment that depends only on the target, with values closed under the symmetries there, is symmetric and has the empty pin. It requires that There are infinitely many propositions at the evaluation world. Here: For each index point $a$, the proposition that $a$ survives; a cut between two points separates theirs. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.*

### Fails Intensional Choice.

At the type of the condition's $F$. Suppose $G$ entails $F$ and is necessarily uniquely instantiated. Let $h$ be the world that the condition gives for $G$, and let $\{y\}$ be the extension of $G$ at $h$. Then $y$ is in the extension of $F$ at $h$, since $G$ entails $F$. By the condition a permutation moves $y$ and preserves the extension of $G$ at $h$; so that extension also contains something other than $y$, a contradiction. $F$ is necessarily instantiated, so Intensional Choice fails for it. In the usual case let the set $N$ pin $G$ down and take $h$ and $g$ as described there. Since $g\circ h$ agrees with $h$ on $N$, the extension of $G$ at $g\circ h$ is the same as at $h$; by symmetry it is also the image of that extension under $g$. So $g$ preserves the extension of $G$ at $h$. The condition collapse-onto-point describes the case in which $h(N)$ is a single point outside the extension of $F$ at $h$.

*General argument `arguments/intensional-choice-moved-instances`. It requires that There is a necessarily instantiated entity $F$ of some type $\sigma t$ at the evaluation object such that, for every entity $G$ of that type there, some world $h$ that counts for necessity there has every member of $F$'s extension at $h$ sent to something else by a permutation of the domain that preserves $G$'s extension at $h$. (The usual case: entities are [[symmetry-constraint|symmetric]] and [[pinning|pinned down]] by small sets of points, and for every pinning set $N$ there is an arrow $h$ (where tables are compared by a filter, one in every large set of the arrows compared) such that each member of $F$'s extension at $h$ is moved by a symmetry $g$ of $h$'s target that fixes $h(N)$ pointwise, with $g\circ h$ again an arrow. If the model is obtained by compactness from models with the same true pure sentences, this is required of those.) The worlds that *count for necessity* at an object are such that a proposition is necessary there if and only if it is true at all of them; in an action model they are the arrows out of the object. Where tables are compared by a filter or on broad trees, no single arrow counts, and "some world that counts" may be read as some arrow in each large set. In a Boolean-valued model the worlds include all choices of the generic filter that reads the values. Here: The points are the index points. Let $F$ be the property of being, for some point $a$, the proposition that $a$ survives. Its extension depends only on the target and is closed under the symmetries, and it is never empty. Given $N$, let $h$ erase all of $N$. Then every automorphism fixes $h(N)=\varnothing$ pointwise, and for each $a$ some automorphism moves $a$, and with it the proposition that $a$ survives. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, in a trawl for cheaply settled verdicts; checked by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-10-29.*

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* Stated for permutations that preserve the extension of $G$, with symmetry and pinning as the usual case, so that it no longer requires symmetric-domains and covers infinite pinning sets, sinks and symmetries that are not arrows.

### Holds Truths are ND-necessary.

Let $p$ be true, pinned by $N$ (and symmetric, when there is a symmetry group), and let $N^\prime$ be as in the condition. Let $q$ be the set of arrows that some arrow composes to agree with the identity on $N^\prime$; it is true, pinned by $N^\prime$, symmetric, and $\Diamond q=q$. By the condition every member of $q$ agrees on $N$ with a symmetry (or the identity), so lies in $p$ together with the identity. Hence $\Box(\Diamond q\to p)$ with $q$ true, i.e. $\Box_{\ne}p$.

*General argument `arguments/nd-necessity-retractable-actual-pattern`. It requires that For every finite set $N$ of individuals at the evaluation object there is a finite $N^\prime\supseteq N$ such that every arrow $u$ out of that object for which some arrow $x$ makes $x\circ u$ agree with the identity on $N^\prime$ agrees on $N$ with a member of the symmetry group (with the identity, when the model has no symmetry group). Here: Take $N^\prime:=N$. If $x\circ u$ is the identity on $N$, then every point of $N$ survives $u$, and $u$ is an isomorphism on the part that survives, so on $N$ it is a finite partial isomorphism, which extends to an automorphism of the structure. By Claude Fable 5.1 (Anthropic), at Cian Dorr's direction, 2026-10-14.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: Identity is literal. The property of properties that holds, at each arrow, of exactly the ones with finite extension at the target depends only on the target, and symmetries preserve finiteness, so it is admitted. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: For each index point $a$, the proposition that $a$ survives; a cut between two points separates theirs. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Holds □Atomlessness, □Atoms are self-atoms, □Atoms are strong atoms, □Self-atoms are atoms, □Self-atoms are strong atoms. Fails Self-Atomicity (type t).

An atom of a relational type at a reachable object would give, by existential projection, an atom of type $t$ there (as in the argument no-actuality-no-self-atoms), which the condition excludes; so no reachable object has an atom of any relational type, nor a self-atom, since a self-atom is an atom where it is instantiated. All four bridge principles therefore hold vacuously at every type and every reachable object, and Self-Atomicity (type t) fails at the evaluation point.

*General argument `arguments/no-atoms-no-self-atoms`. It requires that At every object reachable from the evaluation point, no proposition in the domain is an atom. Here: Any nonempty proposition with finite pin $N$ splits: at an arrow $h$ in it, take a point $a\notin N$ above the points of $N$ that $h$ erases and below those that survive. There are arrows that agree with $h$ on $N$ and erase $a$, and others that agree with $h$ on $N$ and keep $a$. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, 25 October 2026.*

*Revised 2026-10-29 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr:* Now also gives □Atomlessness, which the condition states: a reachable object with no atom of type $t$ satisfies Atomlessness. The bridge verdicts and the failure of Self-Atomicity are now also consequences of □Atomlessness by recorded results.

### Holds No Pure Contingency.

Closed pure terms denote entities fixed by every arrow (§3.5, p. 58). With a single object, a proposition fixed by every arrow contains every arrow if it contains the identity and no arrow otherwise, so a true closed pure sentence is necessary: the source's one-object No Pure Contingency observation (p. 79), applied to each closed instance.

*Source: Classicism, §3.5, p. 58; p. 79. General argument `arguments/no-pure-contingency-one-object`. It requires that The model is an action model (Classicism, Appendix D), or an intensional action model in the sense of Dorr's draft (Boolean Completeness does not imply Rigid Comprehension), with a single object. Here: There is one object, and entities are tables of extensions at its arrows, compared exactly. By Andrew Bacon and Cian Dorr, 2026-09-17.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic, for every one-object action model; the reason the source's observation holds is spelled out in place of "Boxed positive flags use the source’s explicit one-object No Pure Contingency observation, applied separately to each closed instance."

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at each object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds McKinsey.

Let $p$ be pinned down by $N$ and $h$ settled on $N$. A later world $m\circ h$ agrees on $N$ with some $g\circ h$, so it is in $p$ just when $g\circ h$ is, and by symmetry just when $h$ is. So at $h$ either $\Box p$ or $\Box\neg p$ holds, and McKinsey holds. This generalizes the dead ends, plain and up to symmetry: only the finitely many points that $p$ looks at need to be settled.

*General argument `arguments/settling-arrows-mckinsey`. It requires that Every proposition at the evaluation object is symmetric and pinned down by a finite set of points, and for every finite set $N$ of points some arrow $h$ out of the evaluation object is settled on $N$: every later arrow $m\circ h$ agrees on $N$ with $g\circ h$ for some symmetry $g$ (in a model without symmetries, with $h$ itself). Here: Given a finite set $N$ of index points, let $h$ erase all of $N$. Every later arrow erases it too, and so agrees with $h$ on $N$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Holds No Contingency (signature Σ), B for sentences of Σ.

Let $P$ be a true closed sentence of the language of Σ. Replace each relational constant by a closed pure term denoting the same entity, and each individual constant by a variable $x$, to get a pure formula $P'$. The identities used are true, hence necessary, so at every world $P$ has the truth value of $P'$ with $x$ denoting the sole individual. If there are no individual constants, $P'$ is a closed pure sentence, and is necessary by No Pure Contingency, so $\Box P$. Otherwise there is just one individual, $a$, so the closed pure sentence $\exists x\, .\,(\forall y\, .\,y=x)\land P'$ is true, and by No Pure Contingency it is necessary. That there is exactly one individual is therefore necessary too, and that individual is always $a$, which exists at every world; so $P'$ is necessarily true of $a$, that is, $\Box P$. B for sentences of Σ follows, since $P\to\Box P$ for every closed $P$ gives $P\to\Box\Diamond P$.

*General argument `arguments/pure-names-no-pure-contingency`. It requires that Every relational constant of Σ denotes the same entity as some closed pure term of its type; and either Σ has no individual constants or there is exactly one individual at the evaluation object. Here: Relational constants denote top, and there is one individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Ordered erasures on the rationals, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/ordered-erasures.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
