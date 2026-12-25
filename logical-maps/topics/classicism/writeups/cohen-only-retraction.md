# Rigid power with new reals and changing analysis

Take only the forcing part of the [continuum collapse retraction](cardinal-ideal-retraction-with-continuum-collapse.html). Delete the high-index germ and all its arrows. Use the ground and forcing of [Cohen returns](cohen-returns-and-countable-joins.html) with ℵ₂ Cohen reals. Now every ground field has a rigid copy. A new subset might have no rigid copy at a forcing site, so Rigid Power can hold even when CH and first-order analysis change.

## Sites and terms

Work in ZFC with M the transitive collapse of a countable elementary substructure of a sufficiently large regular H in L as in the cited constructions. Let B be the ground Boolean completion of the Cohen forcing. Start at R over M. For each M-generic G take a site F over M[G], one entrance h_G from R and one return j to R. Compose to all finite histories. Individuals are the natural numbers with identity maps. Use zero and top for names.

At each relation type, including scalars, a root relation has a ground extension E on the root tuple domain and a B-name for an extension on the site tuple domain modulo forced equality. A site relation is a pair (T,A) with T any extension in M[G] and A in the checked root carrier. The entrance h_G evaluates the extension and attaches the original whole root entity as its tag. The return j reads the tag. Thus j h_G is identity. The opposite composite can change a site argument.

Use bounded names for subsets of the already defined forcing tuple domain, assigning a Boolean membership value per name in a fixed set of names covering its elements. This defines each root sort before taking the forcing pairs at that type. Application slices extensions at observed arguments. Abstraction at R takes its actual extension and the name for the full extension of the body on all site tuples with transported parameters. At F take the actual extension and the root abstract on the returned parameters. As in the cited retraction, current term rules at the two modes use the evaluations of proper subterms. The ground evaluator on returned parameters is a checked table. The forcing theorem gives the required names without a truth predicate for M. These rules commute with each entrance and return, including on entire abstractions, by j h_G = identity. This gives substitution and the conversions. A disagreement of names on a positive condition appears in a generic through it. A difference of tags appears on return, possibly followed by another entrance. Thus identity tests all extensions throughout, and rowwise Logical Equivalence follows from H at every assignment. This is a C model.

## Exact images

For a ground extension E let K_E have current field E and the name for h_G[E] elsewhere. This has exact images across every step. Any relation whose current members map onto its successive fields throughout a history is persistent and inextensible. Each member persists, and any future member comes from a present one to which the necessary tester applies. Thus K_E is rigid. A weakly rigid root relation coextensive with it equals it. In each direction apply weak inextensibility to the other relation using weak persistence. This gives Rigid Comprehension at R.

At F a weakly rigid (T,A) must have current return field j[T]. Weak persistence gives inclusion of the image. For a ground tuple y outside that image use the tester full at F and returning the ground predicate of differing from y. Distinct ground tuples remain distinct because of the tags. The tester necessarily accepts each member of T, excluding y on return. Hence Q = j[T] is ground, even if T itself is new. Weak persistence along further arrows gives h_H[Q] inside the H-field of A for every generic H. The site tester full at F and returning K_Q gives the reverse inclusion by weak inextensibility. Thus A = K_Q. Conversely every such pair has exact images and is rigid. This proves necessary Tame Rigidity. Inextensible Comprehension holds at F via any desired extension with bottom tag, so holds necessarily at R. At F a new subset of the individuals cannot have a weakly rigid copy, since its return image would have to be ground.

Consider the property of being a rigid subrelation of a given rigid relation. It too has exact images.

* At an entrance a rigid subrelation of h_G K_E has current field T contained in h_G[E]. Consequently T = h_G[j[T]] and its tag is K_{j[T]}. It is the image of that ground subrelation of K_E.
* On returning from (T,K_Q), a rigid subrelation of K_Q has the form K_D for ground D contained in Q. Lift it to (T ∩ j⁻¹[D], K_D). The intersection belongs to M[G] and projects onto D. This is a rigid subrelation with exactly the desired return. Using h_G[D] instead might miss T entirely.

The forward inclusions hold by persistence of the defining conditions. Thus Rigid Power holds necessarily, as does its weak version by necessary Tame Rigidity.

## Choice, joins and atoms

Both modes have all current extensions internal to their respective set structures. Use a well-order of each ground sort and a name for a forced well-order of the corresponding site sort. Their combination gives Modal Well-Ordering, supplying necessary Modalized Relational Choice by taking least outputs. For Functional Choice choose literal outputs f(x) in M. In the root operation use the chosen current extension on each x and at site input u prescribe the site extension of h_G f(ju). This prescription has a ground name and gives the whole chosen output on application because j h_G x = x.

At R an admitted family has a ground set of members, so take the union of their current extensions and a name for the union of their forcing extensions. This is a join by the coordinate order. At F choose disjoint nonzero ground Boolean values b_n and a new real S. Take the countable family with current bits zero and tags the root scalars (0,b_n) for n in S. Any upper bound has a tag whose Boolean component b covers b_n for a ground set of n containing S. Some covered index is outside S. Removing that b_n decreases the bound. This refutes necessary Countable Boolean Completeness at t.

At R a nonempty forcing coordinate splits by dividing its positive Boolean support. Only current singletons can be atoms. At F the only atoms are current singletons with zero tag and empty-current pairs with an atomic tag. These forms transport to each other or bottom. Hence atoms are necessarily strong at all relational types and Strong Actuality holds necessarily. Atomicity at t fails at R. At both modes the inductive set of standard numerals forces the Frege numbers to be standard at e and t. All finite sizes occur there, giving both necessary Axioms of Infinity.

## Necessity operators

At R all transported parameters return intact, which gives 5. The .3 comparison holds there because a nontop scalar cannot become necessary. At F if both scalars are nontop, failure of □(□p → q) requires jp top and jq nontop, precluding reverse failure. Thus .3 is necessary. At F a true current-only bit becomes impossible on return, refuting necessary 5. Barcan at t fails at R by the tester full currently and accepting exactly h_G[R_t] at each entrance. It necessarily accepts each original, but a true current-only bit with zero tag is outside this image.

Let a be the root scalar true only in its actual coordinate. Every actual truth can be regained from every entrance, so a is not ND-necessary. But a witnesses its own two-hat necessity. At an entrance the current-only true bit dies permanently on return, and a can be true only after return. Thus the ND dual of a fails at every entrance. At R the consequent a holds, giving □($\Diamond_{\mathrm{ND}}$ a → a). By the general comparison theorem a is also 5-necessary. Hence neither implication to ND holds.

## Analysis

The argument in the final section of Cohen returns applies without high steps. At t there are at least ℵ₂ distinct ground coordinate events, retained by the tags. The continuum at F is ℵ₂ by the countable chain condition and counting nice names over GCH. Both modes thus have real structures at t. Full internal current relations give the local analytical theory and CH verdict on every such structure. The first-order analytical sentence that every real is constructible and the second-order CH sentence are true in M and false in M[G]. This refutes Necessity of Analysis and Non-contingency of CH. No rigid ground structure can be a real structure necessarily. Its exact number, real and membership images only give traces of ground reals, whereas the new subset of its number labels is admitted at F. This refutes Analytic Necessitism.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
