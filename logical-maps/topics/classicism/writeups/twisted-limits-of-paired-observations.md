# Twisted limits of paired observations

At S, necessary scalar Atomicity and necessary Rigid Power hold. Relational Atomicity fails at type tt and the Barcan Formula fails for propositions.

Use the full-table interpretation of [Paired observations over a Cantor set](paired-cantor.html), with the following different observation system. The crucial modification is a family of symmetries of a lower site.

## Full sites

There is one individual everywhere. A terminal site L has full relations at every type. A site K has a current observation and arrows to L indexed by (n,i) in ℕ × {0,1}. Put H₀ = K; Hⱼ₊₁ has a current observation and two arrows to Hⱼ. Include identities and all composites.

Inductively on type, a relation at any of these sites consists of an arbitrary current set of local argument tuples and an arbitrary object of the same type at each immediate successor. For propositions the row is a bit. Transport selects the indicated subtree. Thus the independent rows are completely unrestricted at these sites.

Let gₙ interchange the two exits (n,0),(n,1) of K. On objects at K it interchanges those L components and acts on the current row by direct image under its componentwise action on argument tuples, defined inductively on type. It fixes the individual. These are commuting involutions. In particular, current application is equivariant, and projecting gₙU to a leaf gives the projection of U to the permuted leaf.

## Root S

Write Z for a convergent sequence with isolated points dₙ,bₙ and limit ∞, and enumerate its isolated points without repetition as aₙ. There is a basic projection k to K and, for every j ≥ 1 and z ∈ Z, a projection hⱼ,z to Hⱼ. Specify their two child projections as follows:

- At level 1, dₙ and ∞ have children (k,k); bₙ has children (k,gₙk).

- At level j+1 for j ≥ 1, dₙ and ∞ have children (hⱼ,∞, hⱼ,∞); bₙ has children (hⱼ,aₙ, hⱼ,∞).

Use all composites, with these equations interpreted as equalities of transport maps. In particular gₙk is an observation to K, not a new modality at K.

An S relation has an arbitrary current row, a K object kU fixed by all but finitely many gₙ, and continuous maps z ↦ hⱼ,z U into the discrete spaces of whole Hⱼ objects, subject to the child equations. Equivalently, independently choose the current row, the indicated K object, and each level's continuous current-row map. At level 1 the children are eventually the limiting children by the fixing condition. At every higher level this follows from aₙ → ∞. Thus the whole-object maps are continuous by induction. In particular any single isolated current row can be edited, recomputing dependent children.

## Validation of C

Use classical current evaluation, quantification over the indicated local domains, and necessity over all observations, including identity. Interpret names by top relations and the unique individual as in [Paired observations over a Cantor set](paired-cantor.html). The full-site term calculation commutes with projection: abstraction records the extension over all local tuples at each observation. At K it also commutes with gₙ, by induction on terms: application uses direct image, quantification uses bijectivity, and necessity permutes the leaf observations. For abstraction the same bijection reindexes the entire argument table.

Consequently the K value of a term with S parameters is fixed by every gₙ fixing their finitely many K values, hence cofinitely many. At each level the finitely many parameter maps are locally constant as whole objects, so the term's whole-object map is locally constant, including for abstraction over all local tuples. Projection and equivariance give exactly the prescribed child equations. This proves closure and transport for the new root. The remaining table verification is as in the paired observation construction: substitution, beta and eta hold rowwise; arbitrary current predicates separate distinct objects; agreement of extensions at every observation gives literal table identity. Thus H-equivalence gives identical abstracted tables and Intensionality holds. The observation system is reflexive and closed under composition. Necessary inclusion is row inclusion at every observation.

## Rigid Power

Call a relation exact if at every observation h its row is h[E], where E is its current field. Recall the direct tester argument from [Paired observations over a Cantor set](paired-cantor.html): exactness suffices for rigidity, also after transport; weak persistence gives inclusion of h[E] in the observed row; weak inextensibility gives the reverse if the direct-image prescription itself is an admitted tester. At the full sites every such prescription is admitted, for every subset of E.

At S let F be weakly rigid with current field E. At every isolated level observation its row is exactly the projected field: a tester full except for omitting one offending tuple at that independent row is admitted by the editing property. Its dependent occurrences are repetitions of that observation, so it necessarily accepts every original tuple.

Compare the level-1 rows of F at dₙ and bₙ. They agree for all sufficiently large n by continuity. Both are exact, and every tuple in the diagonal row has equal children. Hence

  gₙk(e) = k(e) for every e ∈ E, simultaneously for all sufficiently large n.

Likewise comparison at level j+1 gives

  hⱼ,aₙ(e) = hⱼ,∞(e) for every e ∈ E, simultaneously for all sufficiently large n.

The cutoff may depend on j but not on e.

Now for **every** B ⊆ E the table with rows h[B] is admitted. Indeed its K current row is k[B], with leaf rows the corresponding projections. This whole K object is fixed by all sufficiently large gₙ: each tuple of k[B] is fixed, so its two projections at the swapped leaves agree. The higher current-row maps are continuous by the second simultaneous equality. Child equations follow by composition, including the twisted K projections. This establishes admission, not merely existence of external image sets. Taking B = E proves exactness of F by weak inextensibility.

At any site, therefore, for rigid F the property of being rigid and below F is exact. Forward transport follows from exactness. Conversely, at h let G be rigid below hF with current field C ⊆ h[E]. Use the admitted exact relation on B = {e ∈ E : h(e) ∈ C}. It is rigid and below F, and its h-image equals G since both are exact with current field C. This proves Rigid Power at every site, including nullary relations.

## Atomicity and its failure

At full sites scalar atomicity follows by selecting a single independent bit. At S every independent K bit can likewise be selected alone: a leaf singleton is fixed by cofinitely many flips. The S current bit and every isolated higher-level bit can be selected alone too. A true limit bit forces true isolated bits by continuity. These singletons are atoms because all dependent observations are determined by the independent data. Thus necessary scalar atomicity holds.

At K let D be the set of propositions whose two leaf bits differ at every n. It is nonempty and invariant under every flip. At S take X of type tt with only the independent K current row nonempty, equal to D. Its K leaf rows are empty, so this K object is invariant and X is admitted.

Any nonbottom Y ≤ X has just a nonempty independent K current row C ⊆ D, fixed setwise by cofinitely many flips. Choose n with gₙ[C] = C. Splitting C according to bit (n,0) gives two nonempty parts, since gₙ exchanges them. Each part remains fixed by all sufficiently large flips, since the other flips commute with gₙ and preserve the chosen bit. Each therefore defines an admitted nonzero proper subrelation of Y with all other independent rows empty. No atom lies below X.

The obstruction to the Barcan proof is genuine: at a level-1 diagonal isolated observation, a local proposition with unequal children cannot be the image of any S proposition. The tester omitting just that proposition there refutes scalar Barcan. Uniformity was forced only for weakly rigid fields, not for the field D.
