# Paired sites returning to a common root [cofinite comparison]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent check of the two-hat separation and the two return constructions, 25 December 2026, Original construction (Colliding pair maps with a cofinite entrance). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026, Original construction (Paired cuts with observation trees). GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **□Atoms are strong atoms.** Necessarily, at each relational type, every atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **Functional Choice.** Every serial binary relation admits a selecting operation. Its output type is relational, as required by the type system.
- **Gallin Extensional Comprehension.** Every relation is coextensive with one that is persistent and has a persistent pointwise negation. This is the source’s comparison with Gallin’s different rigidity convention.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **Actuality.** There is a true proposition that entails every true proposition.
- **Truths are two-hat necessary.** Every truth is two-hat necessary.
- **¬ □5-necessities are two-hat necessary.** Necessarily, whatever is 5-necessary is two-hat necessary. In C this is the identity $\Box_5=\hat{\hat\Box}$.
- **¬ Intensional Choice.** If a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **¬ □.3.** Necessarily, of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.

## Definition

There is a root, and for each index one or more sites. At a relational type an entity of the root is an extension at the root together with a sequence giving, for each index, an extension at each of that index's sites. Two such sequences are identified when they agree, as whole extensions, on a set of indices in a fixed filter. An entity of a site consists of what the site itself requires, for instance an extension for each of its loops, together with an entity of the root. The return reads that root entity, and the loops and other arrows between sites leave it unchanged. The entrance at an index sends a root entity to the entity of the site that has the extensions given at that index and has the original root entity in its second part. Since those extensions depend on the representative chosen, only what happens at almost all indices matters. Relational constants denote top. Unless something else is said below, the root has a single individual, individual constants denote it and its images, and the model is evaluated at the root.

The sites, arrows and entities of the sites are those of the version with symmetric pairs, but there is an index for each natural number, and sequences of extensions are identified when they agree at all but finitely many indices.

Every site has a single individual. An index has two sites, $W$ and $V$, and an entity of the root gives an extension for each of them at each index. The entrance at an index assigns to every arrow between or within the sites the root entity's extension for the site at which that arrow ends.

*A member of the group Sites that return to a common root, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Fails □5-necessities are two-hat necessary.

At W every original scalar admits a guard excluding a dependence on the extra singleton. The universal test is 5-necessary by Barcan for 5-necessity. It fails at the inclusion, where two successive ordinary moves restore any proposed truth and keep a second truth possible.

*Write-up: [paired-returns](paired-returns.html). Address: `paired-returns-construction-cofinite#extra-singleton`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Atoms are strong atoms. Fails Intensional Choice.

Both the entrance factor and the ordinary factors are atomless. A surviving atom therefore lies in a single recoverable root coordinate. An invariant singleton cannot select a proposition moved by symmetries.

*Write-up: [colliding-pair-maps-with-cofinite-entrance](colliding-pair-maps-with-cofinite-entrance.html). Address: `paired-returns-construction-cofinite#cofinite`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Functional Choice, Gallin Extensional Comprehension.

For Functional Choice, choose for each entity $x$ of the root one entity to which the given relation relates it. Let the operation have at $x$ the actual extension of the chosen entity. At a site, on an argument whose return is $x$, let it have the extension that the chosen entity has at that site and index. Returns are unaffected by loops and by the arrows between sites, so this is an entity even where extensions must be invariant. Since an entrance followed by the return leads back to $x$, applying the operation to $x$ gives exactly the chosen entity. For Gallin's comprehension principle, take any set $E$ of tuples of the root, and the relation that holds at a site of the tuples whose return is in $E$. Every member of $E$ necessarily has it and every other tuple necessarily lacks it.

*Write-up: [paired-returns](paired-returns.html). From the group *Sites that return to a common root*, shared argument `returns-to-a-distinguished-site#returned-sections`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Finite Weak Rigidity.

Let $F$ have an infinite extension $E$ at the root, and suppose every member of $E$ is necessarily a member of $F$. Choose different members $x_0,x_1,\dots$ of $E$. After the entrance at index $n$, look at those of the first $n$ whose images there are members of $F$, and let $x_i$ be the last of them. Since each $x_i$ is still a member at almost all indices, $i$ grows without limit as $n$ varies over a suitable large set. Consider the relation that at index $n$ leaves out just the tuples whose return is this $x_i$, and that leaves out nothing at the root. A given member of $E$ is left out only at negligibly many indices, so it necessarily has this relation. But $F$ does not entail the relation. So $F$ is not weakly inextensible, and every weakly rigid relation is finite.

*Write-up: [paired-returns](paired-returns.html). From the group *Sites that return to a common root*, shared argument `returns-to-a-distinguished-site#omissions-at-entrances`. It requires that The extensions at the entrances are compared on a numerical index set modulo a proper filter containing every cofinite set. Here: The extensions at $W$ and $V$ are compared together, and identified when they agree at all but finitely many indices. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails □.3.

The argument crossing-persistent-dot-three at the identity of that object refutes .3 there; an arrow into it is a world at which .3 fails.

*General argument `arguments/crossing-persistent-necessary-dot-three`. It requires that At some object reachable from the evaluation point, two persistent propositions neither of which includes the other, as in crossing-persistent-propositions. Here: At $W$ take two pairs $a,b$. Let $p$ be true where $a$ has been collapsed, or after a return to the root; $q$ likewise with $b$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Finite Inextensibility, Finite Weak Rigidity.

Let $F$ be a relation at the evaluation object $V$ that is weakly rigid or inextensible, and suppose it has distinct instances $x_0,x_1,\dots$.

First, for each $m$, for almost all $i$ something that has $F$ after $h_i$ returns to $x_m$. If $F$ is weakly rigid it is persistent ([[weakly-rigid-persistent]]), so for almost all $i$ it holds of the image of $x_m$, which returns to $x_m$. If $F$ is inextensible, then for almost all $i$ it is weakly inextensible after $h_i$. Suppose nothing that has it there returns to $x_m$. By (3) some $T$ necessarily holds of everything that has $F$ there, so there $F\le T$; hence whatever has $F$ after the return has $T$. But after the return $F$ holds of $x_m$ again, and $T$ does not.

Let $B_m$ be a set in the filter, included in $D_m$, for whose members $i$ this is so for all of $x_0,\dots,x_m$; we may take $B_0\supseteq B_1\supseteq\cdots$. For $i\in B_0$ let $k(i)$ be the greatest $m$ with $i\in B_m$, which exists since the $D_m$ have empty intersection, and let $b_i$ have $F$ after $h_i$ and return to $x_{k(i)}$. Each $x_m$ is returned to only at indices outside $B_{m+1}$, which are negligible, and nothing else is returned to. So (2) gives an $X$ that necessarily holds of every tuple of $V$, and so of every present instance of $F$, while for every $i\in B_0$ the tuple $b_i$ has $F$ and lacks $X$ after $h_i$. By (1) it is not necessary that whatever has $F$ has $X$. So $F$ is not weakly inextensible, although weakly rigid relations and inextensible relations are. So $F$ has only finitely many instances, and is [[finite-relations|finite]].

*General argument `arguments/finite-extensions-by-omission-with-returns-here`. It requires that At the evaluation object $V$, either every weakly inextensible relation has finitely many instances, or there are entrances $h_i$ from $V$, compared modulo a proper filter on the indices $i$ that contains sets $D_0\supseteq D_1\supseteq\cdots$ with empty intersection (for instance the filter of cofinite sets of natural numbers, or any larger one), such that: (1) what is necessary at $V$ is true after $h_i$ for almost all $i$; and after $h_i$ there is a return such that for each entity $x$ of $V$, for almost all $i$, the return takes the image of $x$ after $h_i$ back to $x$, and what is necessary after $h_i$ is true after the return; (2) if $A$ is in the filter, and $b_i$ is a tuple available after $h_i$ for each $i\in A$, and each tuple of $V$ is what $b_i$ returns to for only negligibly many $i$, then some $X$ at $V$ necessarily holds of every tuple of $V$ but for no $i\in A$ holds of $b_i$ after $h_i$ (one takes $X$ to fail, after $h_i$, only of tuples that return to the same thing as $b_i$); (3) for each tuple $x$ of $V$ and almost all $i$, some entity $T$ available after $h_i$ necessarily holds of every tuple there that does not return to $x$, but after the return does not hold of $x$. Where the entities at an object are those of a model of set theory, 'finite', 'infinite' and 'sequence' are understood in that model. Here: The entrances are compared modulo the filter on the indices, and the return reads the root value. $X$ omits at the $n$th site every tuple with the same root value as $b_n$; $T$ omits $x$ in its root value. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Infinity Schema (type e), Axiom of Infinity (type e).

Let there be $n$ individuals at the evaluation object. The instance of the Infinity schema at type $e$ that asks for $n+1$ individuals, any two of them distinct, is false there: an individual is identical to itself, so individuals that are distinct in the sense of the object language are different members of the domain. The Axiom of Infinity at type $e$ implies every instance of the schema in C ([[axiom-of-infinity-e-implies-infinity-e]]), so it is false too. Nothing is assumed about the relational domains or about later objects, where there may be infinitely many individuals.

*General argument `arguments/infinity-fails-with-finitely-many-actual-individuals`. It requires that There are finitely many individuals at the evaluation object. (Later objects may have more.) Here: The root and every site have a single individual. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic, Necessity of Second-Order Analysis.

Fix a reachable object $v$, and argue in $M_v$, where "set", "finite" and "number" have the sense of $M_v$. For any finite number of entities at $v$ some subgroup $H$ in the family fixes them all. If a relation is fixed by $H$ then so is its actual extension, and a set of tuples each of whose members is fixed by $H$ is an actual extension, as are all its subsets.

*Arithmetic.* Let $H$ fix the entities $\mathbf 0_\sigma$ and $\lambda YZ\, .\,Z=\operatorname{Suc}_\sigma Y$. The second relates each $Y$ to $\operatorname{Suc}_\sigma Y$ alone, identity being literal, so if $H$ fixes $Y$ it fixes $\operatorname{Suc}_\sigma Y$. The recursion $s_0=\mathbf 0_\sigma$, $s_{n+1}=\operatorname{Suc}_\sigma s_n$ is carried out in $M_v$, since the actual extension of that relation is a set of $M_v$, and by induction $H$ fixes every $s_n$. So the set of all $s_n$ is an actual extension; it contains $\mathbf 0_\sigma$ and is closed under $\operatorname{Suc}_\sigma$, and it is included in every actual extension with these two properties. It is therefore the extension of $\mathbb N_\sigma$ at $v$. All relations among the $s_n$ are actual extensions too, so $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are given by the recursions of $M_v$. If $I_\sigma$ is true at $v$, then so is $I^*_\sigma$ ([[potential-infinity-forms]]), the $s_n$ are all different, and an arithmetical sentence at $\sigma$ is true at $v$ just in case it is true of the natural numbers of $M_v$. An arithmetical sentence is in particular an analytical one, so all the $M_v$ agree about it. Hence it is true at every reachable object where $I_\sigma$ is true, or false at every such object, and the Necessity of Arithmetic holds.

*Analysis.* Let $(N,0,S,X,E)$ be a real number structure at type $\sigma$ at $v$, and let $H$ fix its five members. Since $S$ gives each number one successor, $H$ fixes each term of the sequence that starts from $0$ and follows $S$; the set of these terms is an actual extension, so by leastness it is all of $N$. If $x$ is in $X$ and $h\in H$, then $hx$ is in $X$ and has the same members as $x$, so $hx=x$ by extensionality. Every set of numbers is an actual extension, so by fullness $X$ has exactly one member for each set, in $M_v$, of its numbers. The structure is thus isomorphic to the natural numbers of $M_v$ with all their sets. And every set in $M_v$ of tuples from $N$ and $X$ is an actual extension, so the second-order quantifiers of an analytical sentence range over all relations among the elements of the structure that $M_v$ contains. So the sentence is true of the structure at $v$ just in case it is true of the real numbers of $M_v$, whatever the structure and its type, and all the $M_v$ agree. So the Necessity of Second-Order Analysis holds. No choice is used, in the universe or in the $M_v$.

*General argument `arguments/mathematics-fixed-by-supported-extensions`. It requires that For each object $v$ reachable from the evaluation point there is a model $M_v$ of Zermelo set theory, which may be the universe of sets itself or an internal, even nonstandard, one, such that identity is literal at $v$ and, for any finite number of types, the domains of those types at $v$ are sets of $M_v$ and $M_v$ contains a group acting on them, and a nonempty family of its subgroups any two of which include a third, for which: (a) application at $v$ is preserved, $\bar x$ being in the actual extension of $R$ just in case $g\bar x$ is in that of $gR$; (b) every entity in these domains is fixed by all members of some subgroup in the family; (c) actual extensions are sets of $M_v$, and every set in $M_v$ of tuples from the domains that is fixed by all members of some subgroup in the family is the actual extension of an entity at $v$. Any two of the $M_v$ verify the same second-order analytical sentences of their own real numbers. The simplest case has the universe itself for every $M_v$ and a trivial group: every set of tuples is an actual extension at every reachable object. A closed sentence that is true at every reachable object is necessary at the evaluation point; in a model that is not literally an action model the reachable objects are to be so understood. Here: At the root the actual extension of an entity may be any set of tuples. At $W$ and $V$, in the setting with cuts, no symmetry is imposed and a table with the same entry at every arrow to its own site is admitted, so the group is trivial; in the setting with pairs the group is that of the permutations preserving pairs, with the subgroups fixing finitely many points, and a set $E$ fixed by those that fix each member of $N$ is the actual extension of the table with entry $gE$ at an arrow to the same site agreeing on $N$ with a permutation $g$ of the group, and empty entries elsewhere. Take the universe itself, or its ultrapower at the ultrapowers of the sites to which the entrances lead; it has the same analytical truths. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds □Axiom of Infinity (type t).

As for individuals (necessary-axiom-of-infinity-individuals), at type $t$. At the identity arrow of each reachable object $v$, with $\Phi$ of type $(tt)t$ holding there of exactly the properties of propositions with finite extension, $\lambda Y^{(tt)t}\, .\,\forall X^{tt}\, .\,YX\to\Phi X$ is in the domain, holds of $\mathbf 0_t$, and passes to successors, identity at $t$ being literal at $1_v$; so every finite cardinality holds only of properties with finite extension, and none holds of the universal property of propositions, whose extension is the infinite set of propositions at $v$. So the Axiom of Infinity at type $t$ holds at every reachable object, and its necessitation at the evaluation point.

*General argument `arguments/necessary-axiom-of-infinity-propositions`. It requires that At every object $v$ reachable from the evaluation point, and for $\sigma=e$ and $\sigma=t$: identity at type $\sigma$ is literal at the identity arrow of $v$, and some entity of type $(\sigma t)t$ in the domain at $v$ holds, at the identity arrow of $v$, of exactly those entities of type $\sigma t$ in the domain there whose extension at that arrow is finite. Extensional fullness at every object gives this, and so does codomain-intensions, the intension with value $S_U$ at every arrow into $U$ being in the domain for any sets $S_U$. Here: At the root every set of tuples is the actual extension of some entity. At $W$ and $V$ every set that has a support of the kind required there is, and the symmetries fix the set of the properties with finite extension. Identity is literal. It requires that There are infinitely many propositions at every object reachable from the evaluation point. Here: At $W$ and $V$ the propositions that say of a given pair that its members have not been brought together are all different. At the root, sequences of truth values are identified only when they agree at all but finitely many indices, and there are infinitely many such classes. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-31.*

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every stage. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Functional Choice, Gallin Extensional Comprehension.

Write $Jb$ for what $b$ returns to; where returns lead to an ultrapower, $x$ stands also for its image there.

*Functional Choice.* Let $U$ be a relation at the root which each $x$ bears to something, and choose for each $x$ one such $Y_x$ (of relational type). Define an operation $f$ by giving, at each world, the tuples $(b,\bar z)$ of which it holds: at the root, those for which $\bar z$ is in the extension of $Y_b$; at a world of a site, those for which $\bar z$ is in the extension there of the image of $Y_{Jb}$ (none, if $Jb$ is not the image of anything at the root). By (3) this respects the symmetries of the sites, so by (4) $f$ exists. For any given $x$, almost every entrance takes $x$ to some $b$ with $Jb=x$, and by (3) the same is true after further moves at the site; so there $fx$ has the extension of $Y_x$. It also has the extension of $Y_x$ at the root. After a return, $f$ and $x$ are what they were. So $fx=Y_x$, and $x$ bears $U$ to $fx$.

*Gallin's comprehension principle.* Given a relation $X$ at the root, let $Y$ have the same extension as $X$ at the root, and at a world of a site let it hold of just those $b$ such that $X$ holds of $Jb$. By (3) and (4) there is such a $Y$. If $Y$ holds of $x$ at the root, it holds of the image of $x$ after almost every entrance; if it holds of $b$ at a site, it holds of what $b$ becomes at every world of the site, and of $Jb$ after the return. So $Y$ is persistent. The same is true with 'does not hold' in place of 'holds', so its negation is persistent too, and $Y$ is coextensive with $X$.

*General argument `arguments/recovering-returns-choice`. It requires that From the root, where the model is evaluated, entrances lead to sites, and from each site a return leads back to the root or to an [[reduced-returns|ultrapower]] of it. (1) What is necessary at the root is what is true there and, for almost every entrance, necessary at the site it leads to. (2) Every entity $x$ of the root is taken by almost every entrance to an entity whose return is $x$ (or the image of $x$ in the ultrapower). (3) Every other move at a site leaves unchanged what an entity returns to. (4) For any choice of a set of tuples at the root and, for each entrance, of a set of tuples at each world of the site it leads to, if the latter sets respect the symmetries of the site, then some relation of the root has these extensions there. Here: The return reads the root value, which the ordinary arrows at a site leave unchanged. The extensions at a site need only respect its symmetries. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Actuality, Truths are two-hat necessary.

A true proposition entailing every truth is what Actuality asks for. Let $p$ be true, and let $a$ be the proposition of the condition; $a$ is true and entails $p$. We show that $a$ is not ND-possible at any arrow $h$ at which it is false. Some proposition $v$ true at $h$ is impossible at every later arrow at which $a$ is true. So at $h$ it is necessary that if $v$ is possible, $a$ is false: $v$ witnesses that $\neg a$ is ND-necessary at $h$. So necessarily, if $a$ is ND-possible then $a$, and hence $p$, is true. Thus $a$ is a truth whose ND-possibility necessitates $p$, which is what it is for $p$ to be two-hat necessary.

*General argument `arguments/regained-at-a-loss`. It requires that At the evaluation object some proposition $a$ in the domain is true and entails every truth; and for every arrow $h$ at which $a$ is false, some true proposition in the domain at the target of $h$ is impossible at every later arrow at which $a$ is true again. In a model that is not literally an action model, “arrow” means “world seen”, and sets of worlds that necessity disregards are left out. Here: At the root let $a$ be true there and empty at every site. At a site let $v$ be true at every arrow between or within the sites and empty in the part that is an entity of the root. It meets the conditions on pins and symmetry. The return is the only way in which $a$ becomes true again, and there $v$ has become empty. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two hats and finite inextensibility, 25 December 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Functional Choice and the two-hat test with colliding block maps, 24 December 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Gallin comprehension and finite weak rigidity on observation trees, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/paired-returns.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
- **Background: The Bounds of Possibility.** Dorr, Cian, John Hawthorne, and Juhani Yli-Vakkuri (2021). The Bounds of Possibility. Oxford University Press. Appendix D, Narrower Modalities in Higher-Order S4, pp. 400–409; locators follow the OUP corrected proof dated 9 May 2024. Its background logic HS4 (a primitive S4 operator over higher-order logic) is read into C by interpreting the primitive box as $\lambda p\, .\,p=\top$, under which every theorem of HS4 is a theorem of C. — Appendix D, comparison with ND-necessity and the Barcan theorem for 5-necessity
