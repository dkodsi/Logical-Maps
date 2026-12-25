# Gallin comprehension and iterated returns

Functional Choice with necessary .2 gives Gallin Extensional Comprehension. We also construct a model with Gallin Extensional Comprehension and necessary finiteness conditions in which even Plenitude fails.

## The positive implication

Work in C at the given point. For an arbitrary relation F code its argument tuples by their tuple-haecceities c(a), necessarily injective as in the background section on rigidity. Let D(u) say that u codes some current F-tuple. Apply Functional Choice to the serial relation selecting the proposition top when D(u), and bottom otherwise (literal identities). Obtain X and put P(a) = X(c(a)). On every current tuple F implies □P, and ¬F implies □¬P, by necessity of identity.

Put Y(a) = ◇□P(a). This is currently coextensive with F. At every future point, for every proposition p, 4 and .2 applied to □p give ◇□p → ◇□□p → □◇□p. Also ¬◇□p → □¬◇□p by 4. Thus Y and its pointwise negation are persistent, including on fresh tuples. The empty tuple causes no change.

## The countermodel

Iterate the return construction of [the folded exit](folded-return-atom.html), imposing a finite-partition restriction only at the first entrance. Work in ZFC at levels l = 0,1,…, pointed at 0. Individuals are natural numbers with identity transports. Edges go from l to l+1, indexed by n∈ℕ except at 0 where they are indexed by (n,k)∈ℕ². ‘Almost all edges’ means all sufficiently large n, uniformly in k where applicable.

Recursively on types, for a relational type ρ let $E_l$ be the powerset of the product of its argument domains at l (bits for propositions). A raw tree at l labels every finite forward path starting there by an element of E at its endpoint. At 0 require a finite partition of ℕ such that for every n the **entire raw child tree** at (n,k) is constant in k on each block. The partition may depend on the tree.

Compare trees by the greatest family of relations satisfying: root labels are included, and almost all corresponding child trees are related. Explicitly take the union of all families obeying this condition. This is a preorder by the identity and composition tests. Quotient by mutual comparison, obtaining $T_l$. Equivalence is equally the greatest such comparison using equality of labels (intersect the two directions). In particular equivalent trees have equivalent whole children almost everywhere. Use domains

$D_l^\rho=T_0\times\cdots\times T_l$.

The current extension is the last root label. Return j deletes the last factor. Choose raw representatives of tree classes. Entrance $H_b$ appends the class of child b of the chosen last tree, keeping all previous factors. Thus j$H_b$ is exactly identity. Representative changes affect only an exceptional set of edges for each value. Interpret individual constants by zero and relational constants by full trees.

## Semantics and closure

Use simultaneous current evaluation as in the folded exit construction. At each level application takes the current slice, abstraction tests all fresh local arguments, and quantification ranges over the whole local domain. Assemble a relational term's factor i≤l by returning the assignment to i and recording its current calculation along every forward path of transported assignments. This is structural recursion on terms: current calculations use already assembled immediate subterms. At 0 the finitely many free parameters have a common finite refinement of their partitions. Within a block their child assignments coincide for each n, hence so do all subsequent calculations. Fresh bound variables do not require a uniform partition of their own.

Here are details of the infinite-tree check. Variables reconstruct their values by the defining greatest-equivalence test: the recorded label is correct and the child calculation reconstructs the appended child class. Evaluation commutes exactly with return, and with almost all entrances: the assembled last tree has precisely the calculated child trees, and replacing it by its chosen representative preserves their classes almost everywhere. The preceding factors agree by return. Two families of values agreeing currently and continuing to agree under returns and almost all entrances are therefore identical, by applying the greatest-equivalence test to their last factors and returning for the others. This gives substitution by structural induction (including arbitrary fresh arguments in the abstraction step), and beta and eta by their current equations and transport. All local extensions are available, so classical H holds and singleton tests separate unequal values. H-equivalent bodies agree on every local tuple at every level, giving identical assembled abstractions as required for C.

Necessity of a scalar is identity with top. Consequently necessary inclusion is exactly componentwise tree comparison: the recorded universal implication tests label inclusion at each node, and comparison with the full scalar tree uses exactly the greatest-family condition above. Likewise, in testing □Z(a) one can use any representatives of Z's factors and test membership of transported arguments along the paths. Replacing equivalent trees preserves the scalar class by the same equivalence test. These observations avoid replacing whole-tree equivalence by separate finite-depth agreements.

## The comparison at the root

Distinct root values remain distinct along all forward paths since their original factors are retained. Hence distinctness is necessary at 0. For any current extension A take the tree whose label at depth d accepts exactly the tuples returning to A by d deletions. It satisfies the partition restriction. Its successive transported versions have these same pullback labels almost everywhere, and return restores the previous version. Membership and nonmembership on every local tuple are preserved under these moves. The greatest-family test therefore gives persistence in both polarities, proving Gallin comprehension.

For each h∈ℕ take a root scalar $p_h$ with current bit zero, child root bit at (n,k) equal to [k=h], and all deeper bits zero. Each is admitted. Take a current binary graph h ↦ $p_h$, available by current fullness. If X of type et represented it, choose its finite partition and distinct h,k in one block. At every n its child rows at (n,h) and (n,k) agree, so their answers on individual h agree. But Xh = $p_h$ requires opposite answers there for all sufficiently large n. This refutes Plenitude, and hence Functional Choice.

## Necessary finiteness

Work at any level l. Suppose F has infinitely many distinct current tuples $x_i$. Write $B_n$ for the child current extension of F, using (n,0) at level zero. If F is weakly persistent, each fixed $x_i$ belongs to j[$B_n$] eventually by transport. The same follows if F is inextensible: almost all child values are weakly inextensible. If $x_i$ is absent from j[$B_n$] at such a child, use there the tester full except at the root label of factor l, where it omits $x_i$. Every member of $B_n$ passes necessarily, but inclusion fails at the returned factor F, a contradiction.

In either case let m(n) be the greatest i≤n with $x_i$∈j[$B_n$], whenever defined. It is eventually defined and tends to infinity. Choose $y_n$∈$B_n$ returning to $x_{m(n)}$. At l use a tester full except for omitting $y_n$ in the indicated child root labels. At 0 this uses only the partition separating k=0 from the rest. Every fixed current tuple passes necessarily: a failure requires that tuple to equal $x_{m(n)}$, hence occurs only exceptionally. All deeper labels and earlier factors are full. Yet F is not included in the tester. Thus F cannot be weakly inextensible.

This excludes infinite weakly rigid and infinite inextensible current extensions at every level. Externally finite extensions are Frege finite by finite adjunction, also with tuple coding. Rigidity implies weak rigidity. Since the universal assertions hold at every level with fresh local quantifiers, their necessities hold at 0. All arguments are uniform in relational type.
