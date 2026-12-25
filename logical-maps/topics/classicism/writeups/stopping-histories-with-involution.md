# Automorphisms invisible at an earlier point

In each construction some accessible point has a truth that fails to be 5-necessary. In the last two constructions the offending automorphism fixes all entrances from the evaluation point.

## Common semantics

Use the action-table interpretation of [lexicographic delays](lexicographic-integral-delays.html) and [ordered-tree exits](ordered-tree-exits.html), with singleton individuals and identity individual transport. At each object, a relation of type σ₁…σₙt assigns to each outgoing arrow an extension on the entire product of the target argument domains, recursively by type. For t these are bits. Transport precomposes the table with continuation. Models B and C admit every table. Model A imposes the restriction proved below.

Truth reads the identity row. Application uses transported arguments at each row. Abstraction computes the body with transported parameters and arbitrary local arguments. Composition gives substitution, beta and eta. All current extensions are available by tables constant per target, so Leibniz identity separates literal table elements, not merely current extensions. Quantifiers range over the local domains. These clauses validate H. An H-provable equivalence agrees at every arrow and on every local argument tuple, giving Logical Equivalence and C. Necessity tests all outgoing arrows. Constant-per-target well-orders give Modal Well-Ordering. In the unrestricted models arbitrary pointwise intersections give Boolean completeness at t at every object.

In all three models the automorphism groups give an admitted S5 operator: its row at target V accepts exactly the propositions true at every automorphism of V. This is a constant-per-target table. At any arrow it universally quantifies over the equivalence class obtained by postcomposition with target automorphisms, hence satisfies the S5 laws, and ordinary necessity implies it. A proposition true at identity but false at a target automorphism therefore refutes the claim that all truths are 5-necessary, and hence also the claim that all truths are two-hat necessary, since two hats imply 5-necessity in C.

## A. Stopping histories

Take one object. Let G be the two-element group and choose an infinite alphabet large enough to index all signature sentences. Histories are alternating words

$g_0 a_1 g_1 \ldots a_n g_n$,

with gᵢ in G and aᵢ letters. Compose chronologically by concatenation, multiplying adjacent group entries. A prefix of length n specifies the n pairs (g₀,a₁),…,(gₙ₋₁,aₙ), leaving the final group entry unrestricted. Its cylinder includes all continuations with that prefix.

Admit exactly the tables such that along every infinite sequence of pairs some finite prefix has a constant table row throughout its cylinder. There is no uniform bound on stopping lengths. Transport preserves this condition: prepend the fixed history to an infinite sequence, combining the boundary group entries, and take a sufficiently long stopping prefix. On a constant cylinder the *whole transports* of the table agree, since every continuation stays in that cylinder. Consequently finitely many parameters simultaneously have constant transports on some prefix along every infinite sequence. This proves closure under abstractions and residual applications, even with local quantification, completing the C verification.

Every proposition can be settled by extending along an infinite sequence to a stopping prefix. Thus necessary McKinsey holds. For irrecoverability take a truth p. If it holds anywhere on a stopped cylinder, choose that occurrence, where it persists. Otherwise the prefixes of true occurrences have no infinite strictly increasing chain: its union would encounter a constant cylinder, necessarily true. Choose a maximal such prefix and a true occurrence there. Any continuation regaining p must have added no letters, by maximality. It is therefore invertible, so every truth at the chosen occurrence remains possible there. This is exactly the required irrecoverability clause.

For each signature sentence satisfiable at the object under some interpretation choose a realizing interpretation Jₐ and a distinct letter a. For each relational constant c glue its table on the cylinder with first pair (1,a) by copying Jₐ(c) on the remaining history, including its initial group entry. Use empty rows elsewhere. These tables are admitted: after the first pair the stopping condition reduces to that of the chosen table or a constant. Individuals are unique. At history 1 a 1 all constants simultaneously take their chosen values. Conversely any history supplies an interpretation at the same object. Thus possibility of a sentence is exactly satisfiability under some interpretation. Applying this to negated pure instances with distinct matching constants proves Logical Necessity, and the two witnessed schemas follow directly by the same realization argument.

The proposition true just at the identity is admitted (every one-letter cylinder is constantly false). The nonidentity group element refutes its 5-necessity.

## B. Invisible automorphisms with return

Take the category freely generated by a:W→V, b:V→W and g:V→V, modulo g²=1 and ga=a, evaluating at W. Interpret relation names by top and individual names uniquely. The number of a,b edges is additive and invariant under the equations. The only zero-length arrows are identities and g, which is distinct from identity (for example represent V by a three-element set with a transposition fixing the image of a).

Every arrow W→V is fixed by left multiplication by g. Hence every transported proposition from W is invariant under all target automorphisms. At either target use as ND guard the proposition testing zero length. It is true, and can be restored only at zero length. Consequently every true transported proposition is ND-necessary, proving that every proposition entails its own ND-necessity and that all truths here are ND-necessary. Every target can return to W, with all names restored, proving signature B and pure B. Yet at V the unrestricted proposition true just at identity distinguishes g. This proves both necessary failures.

## C. Invisible automorphisms with termination

Delete b from B and add a terminal object with unique absorbing entrances. Every proposition settles at the terminal, giving necessary McKinsey. For a true W-proposition, if its terminal bit is true choose the terminal as Grz witness. Otherwise choose W itself: its V image is constant on the two automorphisms since ga=a, and any loss is permanent. The V counterexample remains unchanged.
