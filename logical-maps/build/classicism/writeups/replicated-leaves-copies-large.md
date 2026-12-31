# Replicated leaves [Cantor family]

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Package

- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.
- **□Self-Atomicity.** Necessarily, at each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **□Rigid Power.** Necessarily, if a relation is rigid, so is the property of being a rigid relation that entails it.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **Mathematical Possibilism.** At each admitted carrier type, every complete Boolean algebra whose carrier contains no power-closed subcollection strictly larger than the inexact ordinal benchmark over individuals is relationally order-isomorphic to the propositions entailing some proposition.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **¬ □Atomicity (type t).** Necessarily, every non-bottom proposition has an atom below it.
- **¬ □Potential Infinity (type e).** Necessarily, for every natural number there could be at least that many individuals.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.

## Definition

Use a tree with one individual, evaluated at the root $o$. There are branches $o<s<w_c<t_c$ with a common $s$, and separate terminal children $d_{c,i}$ of $o$ for each $c$. Relational constants denote top. Use profiles of local extensions with restriction as transport. The terminal hierarchies are identical, full and finite at each type. Impose only the following restrictions.

Take $c$ in Cantor space. At $s$ the rows at $t_c$ are locally constant in $c$. Choose an infinite cardinal $\kappa$ bounding the sizes of all type domains at $s$. At $o$ use any admitted profile on the cone of $s$ and require for each $c$ that the rows at $d_{c,i}$, $i<\kappa^+$, agree with the row at $t_c$ except on at most $\kappa$ indices. These restrictions survive abstraction since at a terminal the row is the whole value. Finitely many parameters agree simultaneously on a common neighbourhood or large set, giving equality on all arguments.

*A member of the group Fans with a limit arrow, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □BF, Strong Atomicity, □Self-Atomicity.

Each immediate projection is onto. Extend a prescribed terminal row constantly across the family, copy any $s$ profile to the root or change one replica freely. At the root each nonzero relation contains a single tuple on one free row, since an occupied $t_c$ has occupied replicas. This is a strong atom by uniqueness of paths. At $s$ one may have to keep a terminal tuple on a whole clopen patch. This gives a self-atom since it is instantiated only at terminals. The other sites have full profiles.

Rigidity is equivalent to exact images of the current field throughout the cone. Test weak inextensibility by deleting one tuple on an immediate child, whose row is free, and iterate using rigidity there. Conversely exact images compose.

*Address: `replicated-leaves-copies-large#lifting`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-12-30.*

### Holds □Rigid Power. Fails □Atomicity (type t).

At $s$ the proposition true just at the $t_c$ has no atom below it, since every nonempty clopen set splits.

For a rigid relation and a rigid subrelation of its transport, lift one tuple per member of the latter field. Take the exact profile of the selection. For a finite target domain this is admitted by finite intersection of neighbourhoods and large sets. Only the step from $o$ to $s$ can require infinitely many lifts. Their images on that cone give the prescribed rigid subrelation, so local constancy holds. For each $c$ the union of at most $\kappa$ exception sets has size at most $\kappa$. Thus the lift is admitted. This proves exact images for the rigid power at every site.

*Address: `replicated-leaves-copies-large#bounded-exceptions`. By OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 2026-12-30.*

### Holds Arithmetic Necessitism.

The numbers at a type $\sigma$ are the instances of $\mathbb N_\sigma$, the least property containing $\mathbf 0_\sigma$ and closed under $\operatorname{Suc}_\sigma$ (Background); the numerals $\mathbf 0_\sigma$, $\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ are closed terms, so each denotes at every object, and transport along an arrow carries its denotation at the source to its denotation at the target. At any object $v$ reachable from the evaluation point, extensional fullness gives a property whose extension at $v$ is exactly the numerals there; it contains $\mathbf 0_\sigma$ and is closed under successor, so the numbers at $v$ are exactly the numerals, every numeral being an instance of every inductive property. Persistence of $\mathbb N_\sigma$ and, given $\Box I^*_\sigma$, the necessary distinctness of the numbers are theorems of C (the proof of necessary-rigid-comprehension-implies-arithmetic-necessitism). Inextensibility, $\Box\forall X\,.\,(\forall n\,.\,\mathbb N_\sigma n\to\Box Xn)\to\mathbb N_\sigma\le X$: at a reachable $v$ and for an arrow $j$ from $v$ to $u$, the numbers at $u$ are the numerals there, which are the transports along $j$ of the numbers at $v$, so any $X$ that necessarily holds of the numbers at $v$ holds at $u$ of the numbers there. So $\mathbb N_\sigma$ is rigid, and Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds Arithmetic Necessitism. Fails □Potential Infinity (type e), □Potential Infinity (type t).

Arithmetic Necessitism holds, but vacuously, and at every type $\sigma$. Let $v$ be the reachable object at which every type has finitely many entities. If $I^*_\sigma$ were true at $v$, the operation $\operatorname{Suc}_\sigma$ would be one-to-one on the finite cardinalities at $\sigma$, which it maps into themselves, and $\mathbf 0_\sigma$ would not be one of its values; so there would be infinitely many finite cardinalities, different entities of the finite type $(\sigma t)t$ at $v$. So $I^*_\sigma$ is false at $v$, and $\Box I^*_\sigma$, the antecedent of the instance at $\sigma$, is false at the evaluation point. Potential Infinity at $\sigma$ is equivalent to $I^*_\sigma$ in C ([[potential-infinity-forms]]), so it is false at $v$ as well, and its necessitation is false at types $e$ and $t$.

*General argument `arguments/arithmetic-necessitism-finite-types-somewhere`. It requires that At some object reachable from the evaluation point every type has finitely many entities: as when the object is an extensionalist sink with finitely many individuals, or when it and every object reachable from it have finitely many individuals and finitely many arrows out. What is true at that object is possible at the evaluation point. Here: Each terminal has one individual and only its identity. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Axiom of Infinity (type t), Infinity Schema (type t).

As for individuals (the argument infinitely-many-individuals), at type $t$: the Infinity schema holds, and by extensional fullness the property of cardinalities that hold only of properties with finite extensions is in the domain, has every finite cardinality, and excludes those holding of the universal property of propositions, whose extension is infinite.

*General argument `arguments/infinitely-many-propositions`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. It requires that There are infinitely many propositions at the evaluation world. Here: Each replica has a singleton proposition. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds Mathematical Possibilism.

It is shown that the algebras that are small in the sense of the principle are finite, and that every finite one is represented.

*The benchmark.* The ordinal benchmark $H$ is the least property, at its type, that has the ordinal zero and is closed under successor and under limits of rigid subcollections. Let $z_0,z_1,z_2$ be the closed terms saying of a relation and a property of individuals that the relation well-orders the property and that the property has at least $0$, at least $1$ and at least $2$ instances. Necessarily there is just one individual, so $z_2$ is necessarily empty. Then $z_0$ is the ordinal zero, the successor of $z_0$ is $z_1$, that of $z_1$ is $z_2$, and that of $z_2$ is $z_2$, by Intensionality. Let $Y$ be a rigid property all of whose instances are among $z_0,z_1,z_2$. By persistence and inextensibility $Y$ is necessarily coextensive with the finite disjunction $\lambda z\, .\,z=z_i\lor\dots$ over those that are its instances. Necessarily $z_0$ includes $z_1$, which includes $z_2$, so the limit of $Y$, which requires a well-ordered property to satisfy every instance of $Y$, is necessarily coextensive with the last $z_i$ on the list, or with $z_0$ if the list is empty. So being one of $z_0,z_1,z_2$ is a property with zero and the closure conditions, and $H$ has at most three instances.

*Small algebras are finite.* Let $B$ carry a complete Boolean algebra and have an infinite actual extension, and let $Y$ be the countably infinite part of it that the condition supplies; choice is used only here, and in finding such a part. All relations among members of $Y$ are actual extensions, and finitely many entities can always be paired off by a term with parameters. So $H<Y$. If $A\subseteq Y$ has $A<Y$ then $A$ is finite, as an infinite subset of $Y$ is in bijection with $Y$ by an actual extension. Its finitely many subcollections are coded one to one by the members of a finite $C\subseteq Y$, and $C<Y$. So $Y$ is power-closed and larger than $H$, and $B$ is not small.

*Finite algebras are represented.* A finite complete Boolean algebra is the algebra of subsets of its $k$ atoms. Let $a_1,\dots,a_k$ be different propositional atoms and $p$ their disjunction, or $\bot$ if $k=0$. A proposition $q$ that entails $p$ is the disjunction of the $q\land a_i$, each of which is $\bot$ or $a_i$; and different sets of the $a_i$ have different disjunctions, since $a_i\land a_j=\bot$ for $i\ne j$. So the propositions entailing $p$, ordered by entailment, are isomorphic to the algebra. The isomorphism relates finitely many pairs, so a term with parameters defines it. Hence Mathematical Possibilism holds. Necessity enters only through theorems of C and the number of individuals, so the model need not be literally an action model.

*Write-up: [mathematical-possibilism-in-full-action-models](mathematical-possibilism-in-full-action-models.html). General argument `arguments/mathematical-possibilism-small-algebras-finite`. It requires that There is exactly one individual, at every world. Here: There is one individual throughout. It requires that At the evaluation object identity is literal, and every infinite actual extension of a property, of any type, has a countably infinite part $Y$ such that every subset of $Y$ and every set of tuples of members of $Y$ is an actual extension: as when every set of tuples is an actual extension there, or every set of tuples with a countable support, countable unions of supports being supports. Here: The root admits all current extensions. It requires that There are infinitely many propositional atoms at the evaluation object: propositions $p$ other than $\bot$ that are entailed by no proposition except $p$ and $\bot$. Here: The replica singletons are atoms. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Arithmetic.

At each type $\sigma$. At any object $v$ reachable from the evaluation point the numbers at $\sigma$ are the numerals there, as in the argument arithmetic-necessitism-extensionally-full. If the numerals are pairwise distinct at $v$, as they are when $\sigma$ has infinitely many entities there, the $n$th being the cardinality of the properties with $n$ instances, then $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are the least relations closed under their clauses, and by extensional fullness the relations whose extensions are the graphs of addition and multiplication on the numerals are present and closed under them, so the two are standard. So an arithmetical sentence $A$ at $\sigma$ has at $v$ its truth value in the standard model. If two numerals coincide at $v$, then $I^*_\sigma$ fails at $v$, since zero is a numeral other than every successor and successor is injective on the numerals only when they are pairwise distinct; and then $I_\sigma=\Diamond I^*_\sigma$ is false at $v$ too, $I^*_\sigma$ being true if possible (Background, [[potential-infinity-forms]]). So $\Box(I_\sigma\to A)$ holds when $A$ is true in the standard model and $\Box(I_\sigma\to\neg A)$ when it is false. No choice is used.

*General argument `arguments/necessity-of-arithmetic-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-11-24 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* The case of a type with finitely many entities at $v$ had argued that two numerals then coincide at every object $v$ sees, the type being finite at each by the condition finite-types-stay-finite. That needs a finite bound on those objects, not only that each is finite: in [[full-omega-chain-new-individuals]] every object has finitely many individuals and the numerals at type $e$ are pairwise distinct at each. The cases are now divided by whether the numerals are pairwise distinct at $v$, and the condition is no longer required: where they coincide $I^*_\sigma$ fails, and with it $I_\sigma$, which is Potential Infinity at $\sigma$.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual throughout. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual throughout. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Holds Necessity of Second-Order Analysis.

Let $v$ be any object reachable from the evaluation point and $\mathfrak R$ a real number structure at $v$ (Background, Analysis). Its clauses are tested against the properties present at $v$, and by extensional fullness every set of entities of its type there is the extension at the identity of one of them. So the extension of $N$, the least property containing $0$ and closed under $S$, is the closure of $0$ under successor, that set being the extension of a property, and the numbers with $0$ and $S$ are a copy of the natural numbers. Every set of numbers is the set of members of exactly one real, each such set being the extension of a property, so the reals with membership are a copy of the sets of natural numbers. The structure's sum and product are those of the natural numbers, the relations that define them being all the relations on the numbers. A second-order analytical sentence $A(\mathfrak R)$ quantifies over the relations among entities of the structure's type at $v$, applied to the structure's numbers and reals, and their extensions at the identity are all the relations on these, again by extensional fullness. So $A(\mathfrak R)$ holds at $v$ exactly when $A$ holds of the natural numbers with all their sets under full semantics, which depends neither on $v$ nor on $\mathfrak R$. Hence $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R)$ holds when $A$ is true of them and $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ when it is false: every instance of the Necessity of Second-Order Analysis holds, and with it the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis, as recorded. No choice is used.

*General argument `arguments/second-order-analysis-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. Huntington's theorem is no longer used: the structure is standard because its numbers are the closure of zero under successor and its reals correspond to all the sets of them.

### Holds Countable Boolean Completeness.

*Withdrawn 2026-10-16 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction: Countable Boolean Completeness now measures countability at every type, not only by the finite cardinalities of individuals. The argument shows only the instance counting at $e$; at a type with infinitely many entities a countable property may have infinitely many instances, so the verdict no longer follows.*

The natural numbers are the finite cardinalities at type $e$ (Background, after Goodsell), and with a single individual there are three: $\mathbf{0}_e$, true of the empty property; $\operatorname{Suc}_e\mathbf{0}_e$, true of the universal one; and the empty cardinality, which is $\operatorname{Suc}_e$ of the second and of itself. By extensional fullness the property of being one of these three is in the domain, so it bounds natural numberhood. A countable property therefore has at most three members in its extension, and their join is its least upper bound.

*General argument `arguments/three-numbers`. It requires that There is exactly one individual, at every world. Here: There is one individual throughout. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Claude Opus 5.5 (Anthropic), on Cian Dorr's question whether the failure of Boolean Completeness at type $t$ refutes its countable form here, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Holds Transversal Choice, □Transversal Choice, □Relational Choice.

Take any object reachable from the evaluation point. For an equivalence relation there, a transversal of its extension, chosen in the metatheory, is by extensional fullness the extension of an element of the domain. For a serial relation there, so is a function, chosen in the metatheory, that picks for each input one of its outputs. The equivalence, transversal, serial and functional conditions contain no modal operator, so extensions at the object are all that matters. The condition is about every object, so both principles hold necessarily.

*General argument `arguments/transversal-choice-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: Only rows away from the identity are constrained. By Cian Dorr (observation); recorded by Claude Fable 5.1 (Anthropic), on a question of Zachary Goodsell, after an observation of Christopher Sun, 2026-09-25.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The Relational Choice and Transversal Choice arguments merged into one, stated for every extensionally full model.

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic. Its first sentence, deriving extensional fullness from ideal fullness, is now the group's reason for meeting extensionally-full.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* The necessary forms added: the condition is about every object, and so is the argument.


## Sources

- **Codex via Kodsi, 30 Dec** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, lifting rigid subrelations through replicated leaves, 30 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/replicated-leaves.yaml</code></p>
