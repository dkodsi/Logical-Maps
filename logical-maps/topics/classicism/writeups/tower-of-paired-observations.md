# Paired observations and restoration of Barcan

At S, Strong Atomicity and Weakly Rigid Power hold necessarily, but Barcan fails at the type of propositions. At its predecessor R, Strong Atomicity still holds necessarily and Barcan holds at every type.

## Observations

Let H₀ be terminal. Recursively Hⱼ₊₁ has two arrows to Hⱼ, with all continuations and no identifications. Thus its observations form a finite binary tree.

Put I = ℕ ∪ {∞}, with ℕ starting at zero. A site S has exits sⱼᵢ to Hⱼ for every j and i ∈ I. Identify the two child composites of sⱼ₊₁,ᵢ with the level-j exits whose indices are given by

$\infty\mapsto(\infty,\infty),\quad 2n\mapsto(n,\infty),\quad 2n+1\mapsto(\infty,\infty)$.

These are the only identifications, apart from those required by composition. In particular, the two exits of a pair remain distinct observations even though one has repeated children. The important feature is that every level has its own paired tests at the next level.

Finally R has an arrow b to S with all its composites. For each j,i add arrows aⱼᵢₖ to Hⱼ, k ∈ ℕ, with mutually independent full binary subtrees, disjoint from the composites through b. Include identities throughout.

## Interpretation and closure

Use singleton individuals. Inductively on argument types, a relational object has a row at each observation, a set of tuples of the target site's argument domains. For propositions this is a bit. Transport is restriction along composition.

At H sites all rows are unrestricted. At S allow an arbitrary current row and independent rows at the exits, subject only to this condition: for each j the rows at sⱼₙ equal the row at sⱼ∞ for all sufficiently large n. Child rows are the designated lower-level rows. Consequently, for each object x and fixed j, the entire Hⱼ objects sⱼₙx eventually equal sⱼ∞x. This follows by induction on j from the child equations: a finite exceptional set downstairs gives only finitely many exceptional even indices upstairs.

An R object consists of an arbitrary current row, an arbitrary S object bx, and Hⱼ objects aⱼᵢₖx satisfying, for each fixed j,i,

$a_{jik}x=s_{ji}(bx)$ for all sufficiently large $k$.

This is equality of whole objects. No uniform bound over j,i is required. Interpret relational names by top and individual names by the singleton.

Use classical rowwise operations, quantification over the local domains, and abstraction by tabulating at each observation over all its local tuples with the transported parameters. These operations commute with transport: at a composite the parameters and the target domains are the same whichever presentation is used. For closure at S, finitely many parameter images eventually agree as whole objects at each fixed level, so term evaluation agrees there, including the entire current extension of an abstraction over all local tuples. The same argument at R gives agreement of whole term values at the approximating copies. Thus neither restriction removes any required abstraction. The usual table verification gives substitution, beta, eta and H. Arbitrary current separating predicates are admitted at every site (other rows can be full), so Leibniz identity is literal identity, not current coextension. H-equivalent abstractions have identical rows at every observation, giving C. In particular necessity tests every observation, and necessary inclusion is rowwise inclusion throughout.

## Necessary Strong Atomicity

At H sites single tuple entries at single observations are strong atoms: their residuals are bottom or single entries. At S use single entries at the current observation or at one finite-index exit, leaving all other independent rows empty. These are admitted. In any H subtree projected from S, at each lower level at most one path reaches a finite index: an infinite-index vertex has only infinite-index descendants, and a finite-index vertex has at most one finite-index child. Consequently every residual of such a singleton is bottom or a single entry. This establishes the boxed decision condition against every local relation. Every nonzero S object contains one of these singletons, since a nonempty infinite-index row repeats at finite indices.

At R use single entries at R current, S current, or any observation in an independent added subtree. These are admitted, including the S-current singleton with all exits empty. Again every residual is bottom or a single entry. Every nonzero object contains one: a nonempty exit through S repeats in an added copy by the whole-object convergence requirement. This proves Strong Atomicity at every relational type at every site.

## Weakly Rigid Power at S and its successors

As in [paired observations over Cantor space](paired-cantor.html), call a relation with current extension E exact when its row at every arrow h is h[E], the direct image on tuples. Exactness implies rigidity by composition: every original tuple persists, and a tester necessarily accepting all original tuples contains every prescribed image. Weak persistence gives h[E] contained in the h-row of any weakly rigid F with current extension E.

At H sites weak inextensibility gives the reverse inclusion by arbitrary single-entry omission tests. At S it gives the reverse inclusion at every finite-index exit: a tester full except for omitting one offending tuple at that independent row is admitted. Its dependent child occurrences are precisely the designated composites, so it necessarily accepts every original tuple.

Now fix j. For all sufficiently large n the current rows of F at sⱼ₊₁,₂ₙ and sⱼ₊₁,₂ₙ₊₁ agree, by the S restriction. Both are exact by the preceding paragraph. Every tuple in the odd row has equal child projections. Thus every e ∈ E satisfies

$s_{jn}(e)=s_{j\infty}(e)$

as whole Hⱼ tuples, outside a single finite exceptional set independent of e. This holds at **every** j. In particular it controls even the current components of argument objects at the paired observations themselves.

For every external subset B ⊆ E the direct-image prescription $D_B$ is therefore admitted: at each level its rows eventually agree with the infinite-index row by this uniform equality. Child compatibility follows by composition. Taking B = E, weak inextensibility against the admitted $D_E$ gives F ≤ $D_E$, hence exactness everywhere.

The weakly rigid power of F is now exact. Its current members remain members by exactness and composition. Conversely, at h let G be weakly rigid below hF, with current extension C. Then C ⊆ h[E]. Set B = {e ∈ E : h(e) ∈ C}. The admitted $D_B$ is rigid and below F, and h$D_B$ = G because both are exact with current extension C. This proves the reverse image inclusion. At H sites the same lift is unrestricted. Exactness of the power proves necessary Weakly Rigid Power at S, including the empty-tuple case.

## Failure and restoration of Barcan

At the exit s₁,₁ both children are s₀∞. Choose an H₁ scalar y with unequal child bits. No S scalar projects to y there. The S predicate full except for omitting y at that exit's current row is admitted by a single finite-index edit. It necessarily accepts every S scalar but fails universally at that exit. Thus Barcan at t fails at S.

At R, however, b is surjective at every type: extend any S object using its prescribed images on all copies. Every aⱼᵢₖ is likewise surjective, since one whole independent subtree can be edited freely. Its continuations are surjective by fullness of the H tables.

Suppose an R predicate X necessarily accepts every current argument. At every surjective observation its row must be full. For each composite through S ending at sⱼᵢ, the transported predicate sⱼᵢ(bX) equals aⱼᵢₖX for sufficiently large k. Hence its current row too is full, even where argument transport through S is not surjective. These exhaust the observations. Thus Barcan holds at R at every type. Nevertheless necessary Barcan at t fails there because b reaches S. Both counterexamples are therefore realized simultaneously in this one interpretation.
