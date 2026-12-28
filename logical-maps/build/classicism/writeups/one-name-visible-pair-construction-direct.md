# One proposition name and a visible pair [direct exits only]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the original finite intermediate site, 25 December 2026.</p>

## Package

- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.
- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.
- **Axiom of Infinity (type t).** There are not finitely many propositions. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **Infinity Schema (type t).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **□Intensional Choice.** Necessarily, if a property is necessarily instantiated, then some property entailing it is necessarily uniquely instantiated.
- **□Relational Choice.** Necessarily, every serial binary relation has a functional subrelation.
- **□Transversal Choice.** Necessarily, every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.
- **Necessity of Second-Order Analysis.** Every second-order analytical sentence is either true in every real number structure in every possible world or false in every real number structure in every possible world. One sentence for each type $\sigma$ and each second-order analytical sentence.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ Actuality.** There is a true proposition that entails every true proposition.
- **¬ Atomicity (type t).** Every non-bottom proposition has an atom below it.
- **¬ Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.
- **¬ Atoms are strong atoms (type t).** Every atom is a strong atom.
- **¬ □Potential Infinity (type t).** Necessarily, for every natural number there could be at least that many propositions.
- **¬ Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **¬ Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Infinity Schema (type e).** There are arbitrarily many pairwise distinct entities of this fixed type; one sentence for each positive integer n.
- **¬ Possible Infinity (type e).** Possibly there are not finitely many individuals: the Axiom of Infinity at this type, under a diamond.
- **¬ Potential Infinity (type e).** For every natural number, there could be at least that many individuals: each number counted at type $e$ possibly holds of some property of individuals.
- **¬ Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ □McKinsey.** Necessarily, whatever is necessarily possible is possibly necessary.

## Definition

There are two objects: a root $r$ and a last object $l$, which has two loops, the identity and one that is its own inverse.

The arrows from $r$ to $l$ are four, $v_0,v_1,h_0,h_1$; the loop at $l$ exchanges $v_0$ and $v_1$ and fixes $h_0$ and $h_1$. The loops of $r$ are words. Each letter acts on the arrows to the later objects by a function that respects the loops there, and every such function is the action of some letter. There are also uncountably many *dummy* letters, which act as the identity.

There is one individual. Every intension is admitted at $l$, and at a middle object with finitely many arrows. Where the arrows include words, an entity must be unaffected by deleting all dummy letters outside some countable set. The model is evaluated at $r$, at the empty word.

The constant is true at $v_1$ and $h_1$ and false at $v_0$ and $h_0$. Each pure description of a proposition that is to be possible has a dummy letter to itself; on the words that begin with it and then with a suitable further letter, the constant behaves as a chosen proposition of that description.

*A member of the group Doubled passages, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibly Witnessed Possibility.

Reserve prefixes also for witnesses at any other site with free paths. The four terminal arrows already give all four possible terminal values.

*Write-up: [one-name-visible-pair](one-name-visible-pair.html). Address: `one-name-visible-pair-construction-direct#possible-witnesses`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Self-atoms are strong atoms.

Under an equivariant map the inverse image of a visible singleton is empty or a visible singleton. The terminal loops permute their singletons.

*Write-up: [one-name-visible-pair](one-name-visible-pair.html). Address: `one-name-visible-pair-construction-direct#preservation-on-direct-exits`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Countable Boolean Completeness. Fails Actuality, Atomicity (type t), Atoms are self-atoms (type t), Boolean Completeness (type t).

A proposition at $r$ that is true at some word is entailed by a stronger one that is not $\bot$: add that a dummy letter outside its countable set has not occurred. So no proposition true at a word is an atom, and in particular no truth entails every truth. The proposition that the arrow leads to $r$ is thus entailed by no atom. The proposition true at the arrow $h_0$ alone is an atom; at $h_0$ it is carried to the proposition true at both loops of $l$, which is not one. So it is not a self-atom, and as nothing below it is a self-atom either, Self-Atomicity fails with Atoms are self-atoms. For Boolean Completeness, let $d_\xi$, for $\xi<\omega_1$, be distinct dummy letters, and let $a_\xi$ be true at just the arrows to $r$ in whose word $d_\xi$ occurs exactly once and no $d_\eta$ with $\eta<\xi$ occurs. The property of being one of the $a_\xi$ is given by an actual extension. Suppose $u$ were a least upper bound, unaffected by deleting dummy letters outside a countable set, which meets the $d_\xi$ only in some with $\xi<\alpha$. Then $u$ is true at every word without any of the $d_\eta$ for $\eta<\alpha$, since deleting from it every $d_\xi$ and then inserting $d_\alpha$ once does not affect $u$, and gives a word at which $a_\alpha$ is true. In particular it is true at $d_\alpha d_\alpha$. But the proposition like $u$ except that it is false at the words in which $d_\alpha$ occurs more than once and no $d_\eta$ with $\eta<\alpha$ occurs is admitted, and it is still entailed by every $a_\xi$: those with $\xi<\alpha$ require $d_\xi$, those with $\xi>\alpha$ exclude $d_\alpha$, and $a_\alpha$ requires it just once. So $u$ was not least. Countably many entities, on the other hand, are together unaffected by deleting the dummy letters outside a countable set, and so is their union, which is their least upper bound. Every set of tuples is an extension, so that the numerals are standard wherever there are infinitely many entities, and a countable property has countably many instances. Where every intension is admitted every property has a least upper bound. So □Countable Boolean Completeness holds at every type.

*Address: `one-name-visible-pair-construction-direct#dummy-letters`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Atoms are strong atoms (type t).

Some letter acts on the four arrows to $l$ by sending $h_0$ and $h_1$ both to $h_0$. The proposition true at $h_0$ alone is an atom at the empty word. Carried along that letter it is true at both $h_0$ and $h_1$, and so is no longer an atom, but it is not $\bot$.

*Address: `one-name-visible-pair-construction-direct#merged-exits`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails □Potential Infinity (type t).

At the indicated point the fifth successor of zero at type $t$ belongs to every inductive property. An instance of it requires five distinct propositions by the successor definition, deleting one member at each step. The fixed numeral is the same closed term at every continuation. Hence it cannot possibly have an instance there.

*From the group *Doubled passages*, shared argument `doubled-passages#fifth-numeral`. It requires that There is a possible point at which necessarily there are at most four propositions. Here: The terminal has full tables on its two-element loop group and no further exits, so it has exactly four propositions throughout. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Arithmetic Necessitism.

The numbers at a type $\sigma$ are the instances of $\mathbb N_\sigma$, the least property containing $\mathbf 0_\sigma$ and closed under $\operatorname{Suc}_\sigma$ (Background); the numerals $\mathbf 0_\sigma$, $\operatorname{Suc}_\sigma\mathbf 0_\sigma,\ldots$ are closed terms, so each denotes at every object, and transport along an arrow carries its denotation at the source to its denotation at the target. At any object $v$ reachable from the evaluation point, extensional fullness gives a property whose extension at $v$ is exactly the numerals there; it contains $\mathbf 0_\sigma$ and is closed under successor, so the numbers at $v$ are exactly the numerals, every numeral being an instance of every inductive property. Persistence of $\mathbb N_\sigma$ and, given $\Box I^*_\sigma$, the necessary distinctness of the numbers are theorems of C (the proof of necessary-rigid-comprehension-implies-arithmetic-necessitism). Inextensibility, $\Box\forall X\,.\,(\forall n\,.\,\mathbb N_\sigma n\to\Box Xn)\to\mathbb N_\sigma\le X$: at a reachable $v$ and for an arrow $j$ from $v$ to $u$, the numbers at $u$ are the numerals there, which are the transports along $j$ of the numbers at $v$, so any $X$ that necessarily holds of the numbers at $v$ holds at $u$ of the numbers there. So $\mathbb N_\sigma$ is rigid, and Arithmetic Necessitism holds at every type. No choice is used.

*General argument `arguments/arithmetic-necessitism-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: An extension that is the same at all arrows to a given object is unaffected by deleting letters. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

### Holds McKinsey.

At a dead end $h$ the only world seen is $h$ itself, so for every proposition $p$ at the evaluation object, $\Box p$ holds at $h$ if $p$ does and $\Box\neg p$ if not. So $\Diamond(\Box p\lor\Box\neg p)$ holds at the evaluation point for every $p$: the settled form of McKinsey. No fullness is needed.

*General argument `arguments/dead-end-mckinsey`. It requires that Some arrow $h$ out of the evaluation object is a dead end, a world that sees only itself: $m\circ h=h$ for every arrow $m$ out of its target. Here: $h_0$, which both loops of $l$ fix. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-09.*

### Fails Finite Rigidity.

As in [[finite-rigidity-codomain-constants-individuals]], with propositions in place of individuals: the codomain-constant entity $C$ of type $(tt)t$ whose value at each arrow is the set of codomain-constant properties of propositions at the arrow's codomain is rigid, its actual extension is infinite since each set of the infinitely many propositions is the value at the identity of such a property, and it is not [[finite-relations|finite]] in the model. So Finite Rigidity fails at type $(tt)t$.

*General argument `arguments/finite-rigidity-codomain-constants-propositions`. It requires that The model is an action model, its domains perhaps restricted, and at every object reachable from the evaluation point the domain contains every intension whose value at an arrow depends only on the arrow's codomain. (As for extensionally-full, this excludes models whose tables are compared only up to a filter.) Here: Deleting letters does not change the target. It requires that There are infinitely many propositions at the evaluation world. Here: “The dummy letter $d$ has occurred”, for different $d$. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-07.*

### Holds Axiom of Infinity (type t), Infinity Schema (type t).

As for individuals (the argument infinitely-many-individuals), at type $t$: the Infinity schema holds, and by extensional fullness the property of cardinalities that hold only of properties with finite extensions is in the domain, has every finite cardinality, and excludes those holding of the universal property of propositions, whose extension is infinite.

*General argument `arguments/infinitely-many-propositions`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: An extension that is the same at all arrows to a given object is unaffected by deleting letters. It requires that There are infinitely many propositions at the evaluation world. Here: “The dummy letter $d$ has occurred”, for different $d$. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-06.*

### Holds □Intensional Choice.

For each object $U$ and type $\sigma$ fix a well-ordering $<_U$ of the domain $D^\sigma_U$, and let $W$ be the intension of type $\sigma\to\sigma\to t$ with $W(h):={<_{\operatorname{cod}h}}$. Its value depends only on the arrow's codomain, so by the condition it is in the domain, and at every world its extension well-orders that world's type-$\sigma$ domain. Given $F$ with $\Box\exists x\, .\,Fx$, put $G:=\lambda x\, .\,Fx\land\forall y\, .\,(Fy\to\neg Wyx)$, the $W$-least $F$. It is definable from $F$ and $W$, so in the domain; $G\le F$, and its extension at every arrow is the singleton of the least element of $F$'s. So Intensional Choice holds, and the same at every reachable object gives $\Box$Intensional Choice. Cian Dorr's observation that such models are qualitatively full, made precise.

*General argument `arguments/intensional-choice-well-ordering`. It requires that The model is an action model, its domains perhaps restricted, and at every object reachable from the evaluation point the domain contains every intension whose value at an arrow depends only on the arrow's codomain. (As for extensionally-full, this excludes models whose tables are compared only up to a filter.) Here: Deleting letters does not change the target. By Claude Fable 5.1 (Anthropic), prompted by Cian Dorr, at Cian Dorr's suggestion, 2026-10-03.*

### Holds □Relational Choice, □Transversal Choice.

At any reachable object $W$, let $U$ be a serial relation in the domain there. Using the axiom of choice, pick for each $x$ a $y$ with $(x,y)$ in the extension of $U$ at the identity, and let $S$ be the intension whose value at every arrow $W\to W$ is the graph of this choice and whose value at arrows with any other codomain is empty; it depends only on the codomain, so the condition puts it in the domain, and at the identity it is a functional subrelation of $U$. Likewise a set of representatives of an equivalence relation at $W$, made into such an intension, is a transversal. Since $W$ was any reachable object, both principles hold at every world.

*General argument `arguments/necessary-relational-choice-codomain-intensions`. It requires that The model is an action model, its domains perhaps restricted, and at every object reachable from the evaluation point the domain contains every intension whose value at an arrow depends only on the arrow's codomain. (As for extensionally-full, this excludes models whose tables are compared only up to a filter.) Here: Deleting letters does not change the target. By Claude Fable 5.1 (Anthropic), at Cian Dorr's direction, 2026-10-14.*

### Holds Necessity of Arithmetic.

At each type $\sigma$. At any object $v$ reachable from the evaluation point the numbers at $\sigma$ are the numerals there, as in the argument arithmetic-necessitism-extensionally-full. If the numerals are pairwise distinct at $v$, as they are when $\sigma$ has infinitely many entities there, the $n$th being the cardinality of the properties with $n$ instances, then $\operatorname{Sum}_\sigma$ and $\operatorname{Prod}_\sigma$ are the least relations closed under their clauses, and by extensional fullness the relations whose extensions are the graphs of addition and multiplication on the numerals are present and closed under them, so the two are standard. So an arithmetical sentence $A$ at $\sigma$ has at $v$ its truth value in the standard model. If two numerals coincide at $v$, then $I^*_\sigma$ fails at $v$, since zero is a numeral other than every successor and successor is injective on the numerals only when they are pairwise distinct; and then $I_\sigma=\Diamond I^*_\sigma$ is false at $v$ too, $I^*_\sigma$ being true if possible (Background, [[potential-infinity-forms]]). So $\Box(I_\sigma\to A)$ holds when $A$ is true in the standard model and $\Box(I_\sigma\to\neg A)$ when it is false. No choice is used.

*General argument `arguments/necessity-of-arithmetic-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: An extension that is the same at all arrows to a given object is unaffected by deleting letters. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-11-24 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* The case of a type with finitely many entities at $v$ had argued that two numerals then coincide at every object $v$ sees, the type being finite at each by the condition finite-types-stay-finite. That needs a finite bound on those objects, not only that each is finite: in [[full-omega-chain-new-individuals]] every object has finitely many individuals and the numerals at type $e$ are pairwise distinct at each. The cases are now divided by whether the numerals are pairwise distinct at $v$, and the condition is no longer required: where they coincide $I^*_\sigma$ fails, and with it $I_\sigma$, which is Potential Infinity at $\sigma$.

### Fails Axiom of Infinity (type e), Infinity Schema (type e), Possible Infinity (type e).

No two individuals are distinct, and the numeral $\operatorname{Suc}_e\mathbf{0}_e$ holds of the universal property at type $e$ at every world.

*General argument `arguments/one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. By Claude Opus 5.5 (Anthropic), at Cian Dorr's direction, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Fails Potential Infinity (type e).

The numeral $\operatorname{Suc}_e\operatorname{Suc}_e\mathbf{0}_e$, a finite cardinality, holds of no property at any world: a property it holds of has two distinct instances, and no two individuals are distinct. So Potential Infinity (type $e$) fails, at that number. This is the strongest of the failures of infinity at type $e$ in such a model, the Axiom of Infinity and Possible Infinity each implying Potential Infinity.

*General argument `arguments/potential-infinity-one-individual`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. By Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell, 2026-11-24.*

### Fails Grz.

$p$ is true at the evaluation point, and at every $p$-world it can be lost and then regained, so $\Box(\neg p\to\Box\neg p)$ fails at every $p$-world and Grz fails for $p$. This is the self-recurrence form of Grz, read off a single proposition.

*General argument `arguments/recurrent-proposition-grz`. It requires that Some proposition $p$ at the evaluation object contains the identity and recurs: after every arrow in $p$ there are a later arrow outside $p$ and a later arrow in $p$ after that. Here: “The arrow is a word in which $d$ occurs an even number of times”. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: In the version `finite`, `direct`: Fix a letter that may be used in the loops of $r$. Take the proposition true at the words with an even number of occurrences of it and false at the later objects. Another occurrence makes it false and makes the truth that there had been no more than there were impossible; one more makes it true again. In the version `free`: Take the proposition true at the paths ending at $r$ and false at the others. A step to $b$ makes it false, and makes the truth that $b$ had not been entered since then impossible, since paths are freely generated; a step back to $r$ makes it true again. Neither proposition depends on the letters that count for nothing. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Necessity of Second-Order Analysis.

Let $v$ be any object reachable from the evaluation point and $\mathfrak R$ a real number structure at $v$ (Background, Analysis). Its clauses are tested against the properties present at $v$, and by extensional fullness every set of entities of its type there is the extension at the identity of one of them. So the extension of $N$, the least property containing $0$ and closed under $S$, is the closure of $0$ under successor, that set being the extension of a property, and the numbers with $0$ and $S$ are a copy of the natural numbers. Every set of numbers is the set of members of exactly one real, each such set being the extension of a property, so the reals with membership are a copy of the sets of natural numbers. The structure's sum and product are those of the natural numbers, the relations that define them being all the relations on the numbers. A second-order analytical sentence $A(\mathfrak R)$ quantifies over the relations among entities of the structure's type at $v$, applied to the structure's numbers and reals, and their extensions at the identity are all the relations on these, again by extensional fullness. So $A(\mathfrak R)$ holds at $v$ exactly when $A$ holds of the natural numbers with all their sets under full semantics, which depends neither on $v$ nor on $\mathfrak R$. Hence $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to A(\mathfrak R)$ holds when $A$ is true of them and $\Box\forall\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\to\neg A(\mathfrak R)$ when it is false: every instance of the Necessity of Second-Order Analysis holds, and with it the Necessity of Analysis and the Non-contingency of the Continuum Hypothesis, as recorded. No choice is used.

*General argument `arguments/second-order-analysis-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: An extension that is the same at all arrows to a given object is unaffected by deleting letters. By Claude Fable 5.1 (Anthropic), prompted by Zachary Goodsell, 2026-10-23.*

*Revised 2026-11-26 by Claude Fable 5.2 (Anthropic), prompted by Zachary Goodsell:* Reworded for real number structures as numbers and reals with a membership relation (Background, Analysis), in place of complete ordered fields. The verdict is unchanged. Huntington's theorem is no longer used: the structure is standard because its numbers are the closure of zero under successor and its reals correspond to all the sets of them.

### Fails □McKinsey.

The argument split-proposition-mckinsey at the identity of that object refutes McKinsey there; an arrow into it is a world at which McKinsey fails.

*General argument `arguments/split-proposition-necessary-mckinsey`. It requires that At some object reachable from the evaluation point, some proposition is split, as in split-proposition. Here: At $l$: the proposition true just at the identity. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*

### Holds Countable Boolean Completeness.

*Withdrawn 2026-10-16 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction: Countable Boolean Completeness now measures countability at every type, not only by the finite cardinalities of individuals. The argument shows only the instance counting at $e$; at a type with infinitely many entities a countable property may have infinitely many instances, so the verdict no longer follows.*

The natural numbers are the finite cardinalities at type $e$ (Background, after Goodsell), and with a single individual there are three: $\mathbf{0}_e$, true of the empty property; $\operatorname{Suc}_e\mathbf{0}_e$, true of the universal one; and the empty cardinality, which is $\operatorname{Suc}_e$ of the second and of itself. By extensional fullness the property of being one of these three is in the domain, so it bounds natural numberhood. A countable property therefore has at most three members in its extension, and their join is its least upper bound.

*General argument `arguments/three-numbers`. It requires that There is exactly one individual, at every world. Here: There is one individual at every object. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: An extension that is the same at all arrows to a given object is unaffected by deleting letters. By Claude Opus 5.5 (Anthropic), on Cian Dorr's question whether the failure of Boolean Completeness at type $t$ refutes its countable form here, 2026-10-02.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic.

### Holds Transversal Choice, □Transversal Choice, □Relational Choice.

Take any object reachable from the evaluation point. For an equivalence relation there, a transversal of its extension, chosen in the metatheory, is by extensional fullness the extension of an element of the domain. For a serial relation there, so is a function, chosen in the metatheory, that picks for each input one of its outputs. The equivalence, transversal, serial and functional conditions contain no modal operator, so extensions at the object are all that matters. The condition is about every object, so both principles hold necessarily.

*General argument `arguments/transversal-choice-extensionally-full`. It requires that The model is an action model, its domains perhaps restricted, that is extensionally full at every object: every set of tuples from the domains at an object is the extension, at the identity arrow, of an element of the domain of the matching relational type there. (A model whose tables are compared only up to a filter is not an action model: what is necessary need not hold at any one arrow, and the arguments that use this condition can fail.) Here: An extension that is the same at all arrows to a given object is unaffected by deleting letters. By Cian Dorr (observation); recorded by Claude Fable 5.1 (Anthropic), on a question of Zachary Goodsell, after an observation of Christopher Sun, 2026-09-25.*

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* The Relational Choice and Transversal Choice arguments merged into one, stated for every extensionally full model.

*Revised 2026-10-02 by Claude Opus 5.5 (Anthropic), at Cian Dorr's direction:* Moved from the group finite-support-one-object to the topic. Its first sentence, deriving extensional fullness from ideal fullness, is now the group's reason for meeting extensionally-full.

*Revised 2026-12-26 by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr:* The necessary forms added: the condition is about every object, and so is the argument.


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, one-name modification of the doubled passage in Self-atoms, invisible passages, and witnessed possibility, 25 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, direct exits and free paths realizing possible witnesses, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/one-name-visible-pair.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models
