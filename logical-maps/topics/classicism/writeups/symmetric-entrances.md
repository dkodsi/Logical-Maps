# Injective entrances with root permutations

Work in ZFC. Change the root symmetry group in [injective entrances to old and new individuals](injective-entrances-to-old-and-new-individuals.html), keeping the upper objects of [one new individual at the upper point](one-new-individual-upper-point.html). The resulting root has Strong Atomicity and Barcan at all relational types and necessary Boolean Completeness. At an upper point Inextensible Comprehension and the implication from 5-necessity to ND-necessity both fail.

## The arrows and the domains

Let R and E each have countably many individuals, O those of E and one extra point $\ast$. From E and O use all injections to E or to the old part of O, together with permutations at O fixing $\ast$. From R take all injections to E and O without restriction. Take all permutations of R as its endomorphisms and as its symmetry group. Use no entrances back to R. At E use the full symmetric group and at O the permutations fixing $\ast$. These arrows compose.

At a relation type use rows on all arrows, with full local argument domains. Require finite pinning at the source (arrows with the same target agreeing on the pin have identical rows) and target equivariance (postcomposing by a symmetry acts on the row by direct image). Transport is by precomposition. The image of a pin pins the residual. Arrows agreeing on a pin transport the object identically by postcomposition. At the identity this implies invariance of the row under the pointwise stabilizer of the pin. Conversely, for an invariant current row on a given pin, propagate the row to each endomorphism agreeing on the pin with a symmetry by using that symmetry. This gives the same answer for all such symmetries by invariance. Use empty rows elsewhere. In particular at E every endomorphism agrees on the finite pin with a permutation, even when the map is not surjective. At O include the marked point in the pin. In particular singletons are available. Calculating terms on the transported assignments gives admitted rows because finitely many parameter pins suffice and target permutations relabel all local arguments, including quantified ones. Application takes sections, abstraction takes whole local tables. Composition gives substitution and conversion. Current classical evaluation gives H, and H-equivalence gives identical tables under abstraction, hence C. Interpret relational names by top and individual names by designated individuals at R, transporting the latter as parameters along each arrow.

## Boolean completeness

At E and O apply [the Boolean Completeness argument for the upper objects](one-new-individual-upper-point.html), whose outgoing arrows and domains are unchanged. At R let a current family A of relations have pin S. For a move f put
$$
 J(f)=\bigcup\{P(k):P\in A,\ k|S=f|S,\ \text{k and f have the same target}\}.
$$
These rows are S-pinned and equivariant, and form an upper bound. For any upper bound L enlarge its pin T and the pin U of a contributor P to contain S. Match each common value of f[T] and k[U] by mapping its k-preimage in U to its f-preimage in T. This partial bijection fixes S. Send unmatched U elements outside T and extend to a permutation π of R. The prescriptions a=f on T and aπ=k on U form an injection on their combined finite domain. Extend to an arrow a to the same target, a permutation if that target is R. This is exactly where the unrestricted access to $\ast$ from R matters. Since πP belongs to A,
$$
 P(k)=(πP)(a)\subseteq L(a)=L(f).
$$
This proves leastness and gives necessary Boolean Completeness at all relational types.

## Strong atoms at the root and Barcan

For a current member take its singleton, propagated by the new permutations, empty elsewhere. This is a strong atom, since all its occupied rows are related by symmetries and every proper entrance kills it. For an occupied proper entrance use the following finite extension of the pin. Keep the source pin, alter the map off it so its range covers a finite support of the chosen tuple and also $\ast$ when the target is O. Enlarge the pin by preimages of these points. Take the singleton orbit of this tuple on entrances matching that finite pattern up to target symmetry, empty elsewhere. It is a subrelation by the original pin. Any two occupied entrances align by a target symmetry even on the additional finite pin of any proposed subrelation, since the preimage of $\ast$ is specified when relevant. This proves atomhood. On a proper entrance the E case leaves a singleton propagated on maps ending at E. The finite marked restriction determines a single tuple up to symmetry at every occupied row, and any two extensions of this restriction still align on additional finite pins. The O case can survive only if $\ast$ is already hit by its designated preimage. Then it survives only on the group at O. Hence every residual is an atom or bottom. Permutations of R preserve atomhood and merely relabel this argument. This proves Strong Atomicity at R.

To verify Barcan at R, consider a possible counterexample to the universal claim, with a witness at the target. For a proper entrance, replace its map by a bijection $f$ to the same target agreeing on the finite pin of the tested property. Its entire extension at that target is therefore unchanged. To lift a target relation b, pull back its finite pin along f. Use at each proper entrance the row of b at a continuation whose composite with f agrees on that pulled-back pin, or empty if none. This is unambiguous, equivariant and finitely pinned. Use empty rows on all root permutations. Its f-image is b. Individuals lift directly, and root permutations are invertible. This proves local BF.

## The obstruction at E

For a supposed inextensible spelling of all individuals, every E endomorphism agrees on its pin with a permutation, hence the extension there is all of E. At the inclusion to O the spelling must omit $\ast$ by the tester accepting all individuals at E and only old ones at O. But now all its local members necessarily differ from $\ast$, whereas on returning by an injection to E the row includes the image of $\ast$. Thus weak inextensibility fails there.

At E take p true exactly at E. No ND guard works since every true guard can be restored by returning from O. Yet p witnesses its own two-hat necessity. At any move to O the true test supported on O permutations becomes impossible on leaving that group, so its possibility entails the falsity of the transported p. The latter is therefore not ND-possible there. Since two-hat necessity implies 5-necessity, $p$ is 5-necessary. These two failures refute the corresponding necessities at R.

At E the scalar supported on maps to O is an atom. Any two such maps agree up to a target symmetry on any prescribed finite pin. Its image at the inclusion into O is true, yet properly contains the nonzero scalar supported on permutations at O. Both permutation and old-range arrows lead to O, and the former are detected by the image of $\ast$. Thus necessary Atoms are self-atoms fails already at t.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
