# Two sufficient conditions for Necessity of Second-Order Analysis

## Modal collapse for closed pure sentences

Use the normal modal laws of C, in particular transitivity, ◇◇U → ◇U. In the identity-with-truth presentation of necessity, the corresponding 4 law follows by substituting U for ⊤ in □□⊤ under the assumption U = ⊤. No distinctness principle is needed.

Let P be any closed pure sentence. Suppose P and ◇¬P. Apply B for pure sentences to two different closed pure sentences, namely P and ◇¬P. This gives

> □◇P,       □◇◇¬P.

By transitivity and normality the second entails □◇¬P. By McKinsey the first entails ◇□P. These contradict one another. Consequently

> P → □P

for every closed pure P. This is a schema-level argument: the second B instance is essential. We have neither necessitated a premise nor assumed that B itself holds necessarily.

Fix a type σ and a second-order analytical sentence A. Write P for the closed sentence asserting that every real number structure at σ satisfies A, and Q for the analogous sentence with ¬A. Both are pure: the structure parameters are bound, and the structural and analytical vocabulary is expanded by its definitions.

At the current world P ∨ Q holds by nonmodal categoricity of real number structures (see [the analytical definitions](../index.html#background/arithmetic)). For the second-order extension, an isomorphism transports the admitted relations in either direction by relational composition with its graph and inverse, using lambda abstraction. The resulting relations agree on the relevant structure tuples, which is all that the analytical formulas inspect. Induction on formulas therefore gives invariance also for the unrestricted second-order quantifiers. This does not require all external subsets to be admitted, or coextensive relations to be literally identical. If no structure exists, both universal sentences hold.

The collapse schema applied separately to P and Q now gives □P ∨ □Q, as required.

## Finiteness excludes a rigid necessary number domain

First recall the following entirely current, nonmodal consequence of finite-cardinality induction: a finite property admits no relational injection into itself missing a member.

Here are details to ensure the induction needs no choice or unrestricted external collections. Let D(X) say that every relational self-injection of X is onto X. Use the inductive test on cardinalities

> K(Z) := ∀X (Z(X) → D(X)).

This is an admitted lambda predicate. Zero passes. For the successor step it suffices to show that D(X minus {a}) implies D(X) whenever a belongs to X. Indeed, this is precisely the deletion step in finite cardinality successor; D is invariant under relational bijections by composition and inversion of their graphs.

Suppose f is a self-injection of X missing b. On Y = X minus {a} form the graph g which sends x to f(x) when f(x) ≠ a, and to f(a) when f(x) = a. These are graph abbreviations: the graph is defined by lambda abstraction using the graph of f, with no function-choice operation. If f(a) = a, the second case never occurs on Y. Otherwise its output is in Y and cannot collide with an ordinary output, by injectivity of f. Thus g is a self-injection of Y. If b ≠ a it misses b. If b = a it misses f(a), since no input maps to a and only a maps to f(a) under f. This contradicts D(Y). Finite-cardinality induction with K proves the assertion.

In particular the number property N of any real number structure is not finite: its successor graph is a self-injection missing zero. This uses only the natural-number-structure clauses, not any assertion about the size or well-orderability of the continuum.

Now fix σ and suppose a real number structure at σ is possible. By Analytic Necessitism choose a rigid witness that is necessarily a real number structure. At the current world it is a real number structure by reflexivity. Its number property N is inextensible by the rigidity clause, hence weakly inextensible by reflexivity of the leading box in inextensibility. Necessary Finite Weak Inextensibility, instantiated at the unary relation type σt and specialized to the current world, yields Finite(N). This contradicts the preceding nonmodal lemma.

Thus for every σ we have

> ¬◇∃R Real_σ(R).

Consequently every universal analytical assertion about real number structures at that type holds necessarily, including each unrestricted second-order instance and CH. The conclusion is vacuous at each type, but it is the stronger impossibility assertion that explains why.

In fact the second argument needs only current finiteness of inextensible unary properties at the relevant carrier type. Neither necessary finiteness nor the extension of the finiteness condition to all weakly inextensible relations is required.
