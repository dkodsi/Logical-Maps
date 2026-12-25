# Countable ordinal priorities and a failure of Transversal Choice

Every weakly inextensible extension at the initial point is finite. Signature Possibility+ holds there, yet a partition of propositions has no transversal.

Work in ZFC. Take the old signature Possibility+ point v used in [the Stone terminal construction](stone-terminals-over-bounded-partial-injections.html), with individual domain I. We retain its whole coordinate but construct a new core. Products of arrows are chronological.

## Priorities and symmetry

Let M have generators H(i,n), R(i), for i < ω₁ and n∈ω, with reductions H(i,n)uR(i) → 1 whenever u uses only priorities strictly above i. Reduction terminates and is confluent: overlapping redexes are nested, and reducing the inner one preserves the outer reduction. Deleting priorities above b < ω₁ induces an endomorphism $d_b$. Moreover, deletion preserves reducedness: any newly exposed redex would already have been a redex with the deleted higher letters intervening.

Let A have ℵ₁ equivalence classes of size ℵ₁, and let G=Aut(A,E), allowing class exchanges. Adjoin probes $T_a$ to G with $gT_a=T_{g^{-1}a}$, $T_a g=T_a$, $T_aT_c=T_a$. These associative rules give a monoid N. Put W=M×N.

A broad tree of generator paths contains the empty path and allows at each node every unit, probe and pop, and cofinitely many pushes at each priority separately. A set of products is broad if it contains the products of such a tree. These sets form a proper filter by intersecting trees. Every broad set contains 1. If two functions agree broadly, their left residuals agree broadly at every product of a witnessing tree, by continuing from its witnessing path.

## Domains

Individuals are I, unchanged by W. Recursively, an entity of relational type has a whole old coordinate at v and a profile Q assigning to each w∈W a set of tuples of the argument domains (including the empty tuple). Require:

1. Q(wg)=gQ(w), using the already constructed unit actions;
2. Q factors through ($d_b$,id) for some b<ω₁;
3. Q(gw)=Q(w) for every g fixing some countable pin P pointwise.

Identify profiles agreeing broadly with identical old coordinates. Current extension is Q(1). Write a[w] for residualization of a chosen representative, $Q_w$(s)=Q(ws), preserving the old coordinate. Residuals remain admissible: conjugate the pin through a unit coefficient, whereas a probe coefficient absorbs subsequent units. Residualization by units and pops is independent of representatives, since every tree allows these edges. Thus units act genuinely, a[wg]=g(a[w]), and a[wR(i)]=a[w][R(i)]. For general w we fix representatives. Changing them changes residuals only off a broad set.

## C verification

Application inserts a[w] into Q(w), with ordinary old application. Abstraction with parameters a uses at w the current truth of its body on a[w] and the local arguments, with ordinary old abstraction in the old coordinate. Use current Boolean and quantifier clauses, literal equality, and necessity as equality to top. Logical constants have their invariant current tables throughout the core and ordinary old coordinates. Relational names have empty core tables and prescribed old coordinates. Individual names retain their old values.

These operations are well defined by induction. Unit equivariance of current satisfaction gives condition 1. The maximum bound and union of pins of the finitely many parameters give conditions 2 and 3. Quantified arguments range over the entire current domain, not a bounded subdomain: only the residual parameters determine the table. Changes of representatives give broadly equal tables.

Term operations commute broadly with residualization. Indeed, residualizing a defining table at w uses a[ws], whereas recomputing uses a[w][s]. These agree broadly in s by the tree continuation observation applied to the representative of a[w]. Replacing the defining table itself costs only a broad set of w. Old coordinates commute exactly. This argument applies to application and abstraction, including quantified bodies.

To realize genuine action worlds, expand the base many-sorted structure by term operations and current satisfaction. Core worlds are iterated ultrapowers, flattened to index J and ultrafilter U, starting with a singleton. Include a successor for every ultrafilter V on J×W projecting to U and containing every set whose fibers are broad U-almost everywhere. Such filters exist by finite intersections. Transport [$a_j$] to [$a_j$[w]]. Broad commutation and Łoś's theorem give natural term interpretation. Include also the exit to the U-ultrapower of v by old coordinates, followed by the old action unfolded coordinatewise, allowing all indexed families of old arrows. Take the tree of these steps and composites. Old action clauses follow coordinatewise by Łoś, choosing witnesses coordinatewise.

Distinct relations are detected at an arrow and tuple. For old-coordinate difference on a U-large set, use the exit and old detection. Otherwise, on a U-large set the profiles disagree on a set meeting every broad set. Include this fiberwise disagreement set in V, possible by finite intersections, and choose distinguishing tuples there. Equal entities remain equal. This verifies the identity and necessity clauses. Current application and abstraction give the required tables, and naturality and detection give their intensional equations. Hence this is a C action model, without requiring every product to act on all germs.

The root exit preserves every eligible individual assignment and the names in the instance. Signature Possibility+ transfers, and hence pure Possibility+ by conservative signature expansion. Both distinctness schemas follow by applying empty-tuple possibility to negations of non-theorem identities and using persistence of literal identity.

## Omission

Suppose F has externally infinite current extension. Choose distinct member tuples $y_n$. The bounds of F and of all coordinates of all $y_n$ form a countable set of countable ordinals. Choose i<ω₁ strictly above them all.

Define L with bottom old coordinate. At (m,g) with unit g its table is empty unless $d_i$(m)=H(i,n), in which case accept exactly z satisfying z[R(i)]=g $y_n$. At probe coefficients accept nothing. This is admissible: pops commute with units, its bound is i, and the union of the pins of the $y_n$ is countable.

For each fixed current tuple a, L(a) is bottom. At every path prefix with priority product u prune the push H(i,n) if a[(u,1)]=$y_n$, removing at most one label. If a surviving path has unit coefficient g and truncated normal form H(i,n), its surviving push occurred after some prefix u. By preservation of reducedness under truncation the full reduced word has only higher letters on either side of that push. Prefix and suffix reduce independently around the surviving push. Appending R(i) therefore restores exactly u. Acceptance would give g a[(u,1)]=g $y_n$, contrary to pruning. Thus emptiness is broad, not merely current.

Nevertheless every first push H(i,n) has the current F-table, and L there accepts $y_n$ itself: $y_n[R(i)]=y_n$ by the common bound. Hence joint instantiation meets every broad set, witnessed at a successor by an ultrafilter containing the first pushes and the corresponding varying tuples. This contradicts the weak-inextensibility omission condition: a test necessarily false of each current tuple cannot possibly hold of an F-tuple.

Consequently every weakly inextensible relation has externally finite current extension, hence is internally finite by finite adjunction using tuple equalities. This includes propositions. The other three local finiteness signs follow by strengthening the antecedent. No uniform bound in arbitrary ultrapowers is asserted or needed.

## Failure of Transversal Choice

Let $p_a$ test coefficient $T_a$, with bottom old coordinate. These propositions are distinct since probes are compulsory, and g $p_a$=$p_{ga}$. The equivalence relation on propositions whose nonsingleton cells are the E-classes of these codes, with noncodes singleton, has an invariant constant core table and bottom old coordinate. A transversal would have a countable pin P. Choose a class disjoint from P. Its unique selected code can be moved within that class by a permutation fixing P, contradicting invariance of the transversal's current extension.
