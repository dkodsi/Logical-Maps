# Strong atomhood without Tame Rigidity

The first construction uses the extension property of the countable random graph. The second uses a return through an ultrapower. In each, distinctness is necessary at the initial point and atoms are necessarily strong.

## Graph pins

Use two sites E,O, designating E. Their auxiliary vertex sets carry countable random graphs; O has a distinguished vertex $\ast$. These vertices are not individuals: the individual domain is a singleton throughout. Write old(O)=O minus {$\ast$}, and old(E)=E. Both old graphs are countable random graphs. We use their extension property and its back-and-forth consequence that every finite partial isomorphism between countable random graphs extends to an isomorphism.

The arrows from either site into B are all induced graph embeddings into old(B). Additionally allow the automorphisms of O fixing $\ast$. Symmetries are all graph automorphisms at E and those fixing $\ast$ at O. These arrows compose. Call arrows landing in old(O) old arrows, as distinguished from the O symmetry arrows.

Recursively at every relational type, including t, take all tables assigning to each outgoing arrow f an extension on the entire target tuple domain. Require equivariance under postcomposition by target symmetries and a finite source pin N, containing $\ast$ at O, such that arrows to the same target agreeing on N have identical extensions. Current extension is the identity row. Transport precomposes tables.

This validates C by the pinned-table semantics, as follows. Image pins enlarged by distinguished vertices pin transports. Agreement on a pin gives equality of whole transports, by postcomposition. Evaluate terms rowwise on transported assignments with full local domains at binders. The union of the parameter pins suffices. Equivariance follows inductively by relabelling the full domains. Application slices the rows at transported arguments, giving substitution and both conversions. Transported singleton tables separate distinct whole values, so equality is literal. Equivalent matrices give identical abstracts in every row. Necessity tests all arrows, and entailment is rowwise inclusion. Constants may be the unique individual and relational tops.

Distinctness is necessary at E. Given f:E→B and distinct tables, choose a distinguishing row w:E→C and a common pin P. Extend the partial isomorphism f(v)↦w(v), v∈P, to an isomorphism from B onto old(C). This is an allowed arrow k, and kf still distinguishes the tables.

Atoms. The row families targeting E, targeting O by old arrows, and targeting O by symmetries (when available) can be restricted independently. No nonzero table supported on old arrows into O is an atom. Take an occupied row and a vertex v outside its pin. Split by whether f(v) is adjacent to $\ast$. Both extensions of the pinned embedding exist by the random graph extension property, and extend to embeddings of the whole source into old(O). Both parts are admitted and nonzero.

For the family targeting E, fix an isomorphism b of the source graph onto E. Every arrow in this family agrees on any finite pin with gb for a target symmetry g. Thus a table on this family is determined by its b row. Moreover any singleton in that row can be spelled separately: use the translates of the singleton, interpolating on the inverse image under b of a pin of its tuple. This is well-defined by equivariance and finite support. The same argument with the identity works for the O symmetry family. Consequently atoms are exactly the single-family singleton tables on these two unsplit families.

A targeting-E atom transports to a targeting-E atom: every row of that family remains singleton, and the other rows remain empty. An O symmetry atom transports to another such atom or to zero. Thus every transported atom decides every test (zero also decides). This proves necessary strong atomhood at all relational types.

Weak Rigid Comprehension. Let A be the current extension of a table pinned by N. It is invariant under source symmetries fixing N. Prescribe at h the extension

$W_h=\{fx:x\in A,\ f\text{ agrees with }h\text{ on }N\text{ and has the same target}\}$.

This is equivariant and pinned. At identity, every contributing f can be interpolated on the pin of x together with N by a source symmetry fixing N. Hence the current extension is exactly A. Weak persistence is immediate.

Let a tester pinned by P necessarily accept every member of A. Consider a contributor f x at h. If h is an O symmetry take k=h. Otherwise extend h restricted to P∪N to an isomorphism k of the source graph onto the old target graph. In either case f has range in the range of k, and k⁻¹f is an embedding fixing N. Interpolate it on N and the pin of x by a source symmetry u fixing N. Then ux∈A and k(ux)=fx. The tester accepts this at k, whose row equals its h row. This proves weak inextensibility. Crucially, this interpolation works even for tuples of arbitrary relational types. There is no assumption that independent decorations preserve their current membership. Both sites therefore satisfy the full comprehension schema.

Failure of Inextensible Comprehension. At either site encode each vertex v by the proposition $b_v$ whose f row is true exactly when the target is O and f(v) is adjacent to $\ast$. These are admitted, transport by f $b_v$=$b_{f(v)}$, and are pairwise distinct by the extension property using old arrows into O.

At E take the admitted current extension A={$b_v$:v∈E}, for example with targeting-E rows A and other rows empty. Suppose Y inextensibly spells A. Every E endomorphism row of Y equals A by permutation interpolation. At an embedding c:E→old(O), its row must be contained in {$b_v$:v∈old(O)}: use the E tester with precisely these old codes on O rows and A on E rows. Every current member passes necessarily.

At O use the tester excluding exactly $b_{f(\ast)}$ on each outgoing row f. It is equivariant and pinned by $\ast$. Every member of the c row passes necessarily by injectivity. But on any k:O→E the kc row of Y equals A, containing $b_{k(\ast)}$. This contradicts inextensibility. By Weak Rigid Comprehension a weakly rigid spelling of A exists, and cannot be rigid. Both tame conclusions fail.

## Ultrapower return

Fix a nonprincipal ultrafilter D on ℕ and an uncountable I. Write $*$ for ultrapower by D, δ for the diagonal, and ≈ for agreement outside a countable subset of I. Use sites R,S with individuals ℕ at both, designating R. Recursively, with $E_L$ the powerset of the local argument product (bits for scalars), set

$R=E_R\times(E_S^I/{\approx}),\quad S=E_S\times{}^*R$.

Current extension is first projection. Using representatives, entrance $H_i$ sends X=(A,[B]) to ($B_i$,δX), and is identity on individuals. Return j is second projection, diagonal on individuals.

As in [the folded exit](folded-return-atom.html), assemble R evaluations from the current row and S rows on entrance assignments. Assemble S evaluations from the current row and coordinatewise R evaluations on representatives of returned parameters, modulo D. Binders use complete local domains. These clauses work simultaneously by term induction: application slices corresponding rows, including coordinatewise parent slices. Return respects evaluation coordinatewise, and entrance respects it since j$H_i$=δ. Changing representatives alters only countably many entrance indices for the finite parameter assignment, uniformly over fresh bound arguments, or a D-small set on return. Thus substitution, both conversions and identity of abstracts of equivalent matrices hold. Current singletons separate values. Necessity is equality to top, testing current and cocountably many entrance bits at R, current and ultrapower necessary parent bits at S. Consequently entailment is the corresponding product order, with whole-row comparisons in the quotients. This gives C without treating individual $H_i$ as maps on quotient classes.

Necessary distinctness follows from diagonal recovery. For Functional Choice choose whole outputs d(a) externally for current inputs. Use their current sections at R and, on entrance input b, the ith section of d(a) if jb=δa, empty otherwise. Choose representatives once for all outputs. Application recovers d(a) literally.

Every nonzero entrance factor splits by partitioning its uncountably many occupied indices into two uncountable sets. R atoms are thus current singletons with zero entrance factor. S atoms have one nonzero factor, a current singleton or an ultrapower atom. By Łoś the latter is represented almost everywhere by R atoms. R atoms enter cocountably as empty-current diagonal atoms; S atoms return to zero or almost everywhere R atoms. These facts give necessary strong atomhood.

Finally the full individual predicate F at R is weakly rigid: a tester necessarily accepting each natural number has full current row and cocountably many full entrance rows by countability of ℕ. At S its entrance has full current row and parent δF. Use the tester with full current row and parent represented at n by the R predicate with current extension ℕ minus {n} and full entrance rows. Every fixed individual passes necessarily, but δF does not entail this parent. Thus weak inextensibility fails at every entrance and F is not rigid.
