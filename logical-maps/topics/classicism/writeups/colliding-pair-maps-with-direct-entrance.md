# Functional Choice and the two-hat test with colliding block maps

## The ordinary sites

Use W with countably infinitely many pairs, and V with such pairs and countably infinitely many singleton blocks. Between these sites allow every map of sites taking each pair either bijectively onto a pair or constantly to a site. Singletons are unrestricted. In particular different blocks may have overlapping images. These maps compose. Use as symmetries all block permutations preserving sizes, with arbitrary pair flips.

## The return construction

There is also a root r. Model D has one entrance index; model F has indices in ℕ, compared modulo the cofinite filter. In D comparison is exact. The following simultaneous recursion is on types, with one individual everywhere.

At a core site A a relation consists of ordinary rows and a return coordinate. A row at f:A→B is a subset of the product of the argument domains at B (a bit for propositions). Require a finite pin S of source blocks: agreement on its sites, with the same target, gives identical rows. Require the row at πf to be the π-translate of the row at f for target symmetries π. Transport along ordinary arrows is precomposition on rows and leaves the return coordinate unchanged. The latter is a whole r-entity of the same type.

An r-relation consists of an arbitrary current extension and a family of entrance extensions E(n,B), each invariant under all symmetries of B, modulo eventual agreement of whole extensions. These data use only lower argument types, so define the r-domain before adjoining the return coordinate at this type. Choose representatives. The nth lift of an r-entity x to A has return x and row E(n,B) at every f:A→B. Thus lifts are fixed by symmetries, transport to the corresponding lifts, and are injective by return. Individuals use the unique maps. This specifies the recursion without any same-type fixed point.

## Semantic verification

Use current rows for truth and whole entities for identity. For application, slice rows by the transported argument, slice the return by the returned argument, and at r slice entrance extensions by the corresponding argument lifts. Eventual equality makes this independent of representatives. For abstraction evaluate the body at every ordinary arrow with transported parameters and all target arguments, at return with returned parameters, and at root entrances with lifted parameters and all arguments there. Current extensions use the current assignment.

Here are the coherence checks, particularly for F. Ordinary transport preserves pinning by taking image blocks, and agreement on a pin gives identical transported entities by considering all continuations. The symmetry action is bijective by inverse arrows. Induction on terms gives commutation with ordinary transport and return, and commutation with lifting for almost all indices, for each fixed assignment. For abstraction the return of its evaluation on lifted parameters is exactly its root evaluation, since returning lifts recovers the parameters. Its ordinary rows are exactly the stipulated entrance extensions, since ordinary transport preserves lifts. Consequently the only discrepancy is eventual representative agreement of the abstract itself, not a separate exceptional set for each fresh argument. For application use the finite intersection of the relevant agreement sets and the slicing rule. Formula rows, including identity and quantification, test the whole local entities and domains. Equivariance follows by change of variables under the bijective actions; the union of parameter pins suffices for ordinary abstract rows. Entrance extensions are invariant because lifted parameters are fixed. These checks give substitution and beta and eta, including at the quotient. Interpret relational names by top and individual names by the sole individual. Thus the ordinary H interpretation works, and H-provable equivalences give identical abstract rows at every evaluation, including return and entrances, validating Logical Equivalence and hence C. Necessity is equality to top. In particular the relational order is coordinatewise inclusion, using eventual inclusion at entrances. In D these are simply exact rows throughout.

## Functional Choice at r

For a currently serial U choose externally a literal root output y(x) for every root input x. Give the selecting operation the current slices of these outputs. At each entrance give it, at the nth lift of x, the corresponding entrance slice of y(x), using chosen representatives simultaneously; use empty slices elsewhere. Distinct inputs have distinct lifts, the lifts are fixed, and the assigned slices invariant. This defines an admitted operation whose value at x is literally y(x), not just currently coextensive with it, at every allowed output type.

## Completeness in D

At r arbitrary external joins exist by unions, including of invariant extensions. At A let E be the current extension of a property with pin S. It is invariant under source symmetries fixing S pointwise. Join the return coordinates externally. For the ordinary row J(f) take the union of x(k) over x∈E and k having the same target as f and agreeing with f on S. This has pin S, is equivariant and bounds E.

For leastness let b bound E, with pin P, and consider a contribution x(k), with x pinned by L. Enlarge both pins by S. Move L outside P off S by a source symmetry σ fixing S pointwise. The prescriptions f on P and kσ⁻¹ on σL agree on their overlap and extend to a map m: there are no cross-block output restrictions. Hence

b(f)=b(m) ⊇ (σx)(m)=x(mσ)=x(k).

Crucially no target symmetry moves the tested tuple. This proves joins at every relational type, and complements give meets. It applies at all sites, giving the necessary schema.

For weak inextensibility, given a current extension E take the join J of the literal singleton relations of its tuples (the abstracts testing tuple identity). This family is invariant under the same pin stabilizer, so the preceding join proof applies without needing any additional comprehension assumption; at r use external joins. J contains E currently. Any X necessarily true of each current tuple bounds each singleton and hence J. Intersect J with the original relation. The result is currently coextensive and weakly inextensible. This works also in arity zero and at every site of D.

## Atoms in F

The entrance factor at r is atomless: split the infinitely many occupied indices of any nonzero element into two infinite parts. Thus root atoms are exactly current singletons with zero entrance factor. The ordinary factor at either core site is atomless at every arity: at an occupied row alter the image of a fresh unpinned pair independently to a bijective pair image or a constant. Both rows retain the identical occupied tuple. The scalar survival test splits the relation into two nonzero parts. Consequently core atoms have empty ordinary part and a root atom as return. A root atom lifts almost everywhere to precisely this form; ordinary moves preserve it and return recovers the root atom. The local decision test against every same-type entity therefore holds throughout the necessary evaluation of each atom, including almost all entrances. Thus at every observation each atom is a strong atom. In particular every root atom is a self-atom.

## Common modal failure

At W give Y on propositions full return, accept everything at ordinary W targets, and at V accept exactly propositions admitting an ordinary-pairs-only pin. This is empty-pinned and equivariant. At the inclusion h:W→V, P=∀z Yz fails: the test that a specified singleton maps into a singleton at V has no ordinary-only pin.

For each W proposition z take a true guard requiring an ordinary W target and bijective survival of its pin pairs, with bottom return. Wherever the guard is distinctness-preservingly possible it is possible, so those pairs have survived and z has an ordinary-only image pin. At returns Yz is top. Thus Yz is two-hat necessary. By the C implications two hats imply 5-necessity and 5-Barcan at t, used in [dense paired cuts](dense-paired-cuts.html), P is 5-necessary.

Nevertheless every W truth q is distinctness-preservingly possible at h. For any V truth u return by f:V→W fixing all ordinary pairs in the two pins and sending u's pinned singletons to distinct fresh pairs' members. Follow by g:W→V fixing those ordinary pins and collapsing the fresh pairs onto the respective singletons. Then fh realizes q and gf realizes u, exactly the return test. Hence P is not two-hat necessary. The closed implication fails at W. Its necessitation fails at r in both models because its W entrance bit is false at every index.
