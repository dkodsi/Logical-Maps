# Atomless substitution tables before an ultrapower

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **Boolean Completeness.** Every property of entities of a relational type has a greatest lower bound in that type.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.
- **¬ Arithmetic Necessitism.** Given that necessarily zero is not a successor and successor is injective on numbers, the numbers at $\sigma$ form a rigid property. One sentence for each type $\sigma$.
- **¬ Independence (signature Σ).** No constant of Sigma is a pure operation applied to other constants: for a closed pure term A and distinct constants c, d_1,…,d_n with n ≥ 0, c differs from A applied to the d’s. With n = 0, no constant denotes a pure entity.
- **¬ Witnessed Possibility.** For pure-formulas P with free variables among a finite tuple x, and distinct matching nonlogical constants c, a witness to P entails that P at those constants is possible.
- **¬ Separated Structure.** For each typed nonlogical constant c and closed same-typed terms F,G not containing c, equality after application to c implies equality of F and G.
- **¬ Maximalism (signature Σ).** The Maximalism schema for the fixed nonlogical signature Σ: every closed identity of its language not provable in C(Σ) is false.
- **¬ Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

There are three objects $a\to b\to c$, with $c$ belonging to the ultrapower of the set-theoretic universe by a free ultrafilter on the natural numbers. Fix a countably infinite set $I$ divided into two infinite colours. Each object has a loop for every function from $I$ to $I$. A *table* assigns an extension to each such function; it must depend on the values of the function at only finitely many members of $I$, and must be [[symmetry-constraint|equivariant]] under permutations of $I$ that preserve colour. The extension of a table is its value at the identity. So the base is the single position $a$, with the middle point $b$ after it, as in [[three-object-diagonal-ultrapower]]. At a relational type, an entity of $c$ is a table in the sense of the ultrapower. An entity of $b$ is a table together with an entity of $c$ whose support lies in the image of a finite subset of $I$. An entity of $a$ consists of a table at $a$, a table at $b$, and a table $W$ of the kind used at $c$ but in the original universe. The arrow to $b$ keeps the second and sends $W$ to its image under the diagonal embedding; the arrow from $b$ to $c$ keeps the last part. Individual constants denote zero and relational constants top. Evaluate at $a$. The individuals are the natural numbers, unaffected by substitution.

*A member of the group Chains ending in an ultrapower, with diagonal values at the start, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Boolean Completeness, □Atomlessness. Fails Arithmetic Necessitism.

Fresh substitutions split every possible proposition, while saturation over substitutions fixing a finite support computes initial greatest lower bounds.

*Write-up: [a-compressed-terminal-ultrapower](a-compressed-terminal-ultrapower.html). Address: `atomless-substitution-tables-with-terminal-compression#construction`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □Axiom of Infinity (type e).

The individuals are the natural numbers, in the last object those of the ultrapower, and substitutions do not affect them. For each $n$, a natural number in the sense of the object, the property of having $n$ instances is given by a table that does not depend on any index. The set of these is the extension of an entity, contains zero and is closed under successor. So every finite number of individuals is one of them, and none of them is the number of all individuals.

*Write-up: [a-compressed-terminal-ultrapower](a-compressed-terminal-ultrapower.html). Address: `atomless-substitution-tables-with-terminal-compression#infinitely-many-individuals-at-every-object`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds □.2.

Let $p$ be a proposition of an object that can be reached, and suppose that $\Diamond\Box p$ and $\Diamond\Box\neg p$ are both true there. Then $p$ is necessary at one world seen and impossible at another. So $\neg p$ is not possible at the first, and $p$ is not possible at the second, against the condition. Hence $\Diamond\Box p\to\Box\Diamond p$ is true for every $p$ at every such object, and .2 is necessary.

*General argument `arguments/compatible-futures-necessary-dot-two`. It requires that At every object that can be reached, the evaluation object included, the following holds: if two worlds are seen from there and $p$ is a proposition there, then either $p$ is possible at both worlds or $\neg p$ is. This is so if some one world that sees only itself is seen from every world seen from the object, as when each object has exactly one arrow to a certain [[terminals|extensionalist sink]]; and if any two worlds see later worlds at which, up to a symmetry of the target, everything pinned down by a given admissible set has the same value. It is not so in general if there are several such worlds, even if they belong to one object and every other world sees them all. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Every world sees $c$ after the function with one constant value $x\in I$, and what came before then makes no difference. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Independence (signature Σ), Witnessed Possibility, Separated Structure, Maximalism (signature Σ).

Let $c$ be the constant, of relational type $\tau$, and $A$ a closed pure term with $c=A$ true. True identities are necessary, so $\Box(c=A)$. Independence (signature Σ) fails, since its instance with no further constants says that $c\ne A$. Witnessed Possibility fails for the pure formula $x\ne A$: some entity of type $\tau$ is distinct from $A$, its complement for one, but $c\ne A$ is impossible. Separated Structure fails, since $\lambda x\, .\,x$ and $\lambda x\, .\,A$ agree on $c$ but not on the complement of $A$, and neither contains $c$. Distinctness Maximalism (signature Σ) fails, since $c=A$ is true but not provable in C(Σ), where $c$ may be interpreted by any entity of its type. Nothing is assumed about the arrows, or about whether the model is literally an [[action-model|action model]].

*General argument `arguments/pure-named-constant`. It requires that Some relational constant of Σ denotes, at the evaluation object, the same entity as some closed pure term of its type, for instance the top or the bottom element. Here: Every relational constant denotes the top element of its type. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Irrecoverability.

Irrecoverability says that if $p$ is true, then it is possible that $p$ is true and that every truth $q$ is such that, necessarily, if $p$ has become false then necessarily, if $p$ is true again, $q$ is still possible. Let $w$ be the evaluation point or any world seen from it at which $p$ is true, and let $v$ be as in the condition, and $q$ the proposition true at $w$ and impossible at $v$. From $v$ one sees a world at which $p$ is false, and from this a world at which $p$ is true. At the latter $q$ is not possible, since it is impossible at $v$. So at $w$ the truth $q$ is a counterexample to the generalization. As $w$ was any such world, Irrecoverability fails for $p$.

*General argument `arguments/regained-truth-irrecoverability`. It requires that Some proposition $p$ of the evaluation object is true there, and the following holds of the evaluation point and of every world $w$ seen from it at which $p$ is true. From $w$ one sees a world $v$ such that (i) some proposition true at $w$, which may be any proposition of the object at which $w$ is, is impossible at $v$, and (ii) from $v$ one sees a world at which $p$ is false and from which one sees a world at which $p$ is true. (The model need not be an action model.) Where entities are compared up to a filter or on trees, worlds are counted as they count for necessity: a set of arrows that necessity disregards is left out. In a Boolean-valued model a world includes a generic filter. Here: Take $p$ to say that a certain point of the first colour is sent to a point of that colour. At any world it is true that two given points have not been identified; a constant function with value of the second colour makes this impossible and $p$ false, and one with value of the first colour makes $p$ true again. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails McKinsey.

Every world sees a $p$-world and a $\neg p$-world, so $\Box\Diamond p\land\Box\Diamond\neg p$ holds, against McKinsey. This is split-by-a-point-mckinsey for a split proposition of any kind.

*General argument `arguments/split-proposition-mckinsey`. It requires that Some proposition $p$ at the evaluation object is split: after every arrow out of the evaluation object there are a later arrow in $p$ and a later arrow outside it. Here: Fix an index $i$. Take the proposition true at a function when its value at $i$ is of the first colour, with the same table at each of the three objects. It depends on one member of $I$ and is unchanged by permutations that preserve colour. After any arrow a further substitution can send the present value to a member of either colour. By Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-12-11.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Ultrapower countermodels for Arithmetic Necessitism, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/atomless-substitution-tables-with-terminal-compression.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
