# Two necessitisms without necessity of arithmetic

## Generic classes with a finite exit

There is a model of Analytic Necessitism and Arithmetic Necessitism in which Necessity of Arithmetic fails. The two necessitism schemas hold for different reasons: there is nowhere a real number structure, and there is a single accessible point at which Peano infinity fails at every type.

The construction uses the two old group components of **Generic labelled classes with entrances to two disagreeing arithmetics** (`symmetric-cohen-classes-disagreeing-arithmetic`). We use the following parts of that public result: the components are countable, have singleton individuals, have no possible real number structure at any type, and disagree on an arithmetical sentence at propositional type at points satisfying the arithmetic guard. We retain their entire interpretations, including their higher quantifiers and group actions. The modification is to give the generic source a third, finite exit. Since this changes the domains of the source even at types above the propositions, we verify the obstruction to real structures anew.

## The three components

Write $C_0,C_1$ for the two group components just specified. Let $C_2$ be the ordinary classical hierarchy over a singleton individual domain, with only its identity arrow. Thus its propositions are the two truth values, and at every relational type it has the full classical relation space on the appropriate argument domains. Every one of its type domains is finite, by induction on types.

Use the sole individual for individual names and top for relational names throughout. Take a countable transitive ground $M$ by collapsing a countable elementary substructure of a sufficiently large $H_\kappa$ containing the codes of the components. The countable old structures can thus be retained intact, up to isomorphism. Only the ordinary set constructions for the finite-type hierarchy, regular opens and forcing are needed in the ground. This use of a ground needs no transitive-model existence hypothesis beyond ZFC.

## The source

Use the generic labelled partition construction of the cited result. For clarity, its coordinates can be described as follows. On a countably infinite ground set $A$ of labels, conditions give a partition of a finite set of labels and finite consistent bit information for its classes. Extension preserves the induced equivalence relation on the old labels and the assigned bits. The generic object is an equivalence relation with infinitely many infinite classes, with one Cohen real per class. Let $G$ be ground-generic, and write $\Gamma$ for the group of finite permutations of $A$. It acts on the forcing and its ground regular-open algebra. Use the finitely supported members of that algebra as Boolean values, denoting their collection by $B$. Support by $F$ means invariance under all permutations fixing $F$ pointwise. Truth of a Boolean value is read at $G$.

The source has one individual. Recursively, for a relational type $\rho=\sigma_1\cdots\sigma_k t$, its entities are the ground tuples

$$
(b,c_0,c_1,c_2),\qquad b:D_{\sigma_1}\times\cdots\times D_{\sigma_k}\longrightarrow B,\qquad c_i\in D_\rho^{C_i},
$$

where $b$ is finitely supported for the induced action on functions. This includes $k=0$, with a single Boolean value for $b$. The loops are $\Gamma$, acting on the first coordinate by transport of arguments and values and fixing the other coordinates. A generating entrance $j_i$ projects onto $c_i$ at relational types and takes the individual to the sole individual. Include every composite $g j_i$ for an old arrow $g$ of $C_i$, with $j_i\pi=j_i$ for $\pi\in\Gamma$. There are no returns or arrows between different components. Evaluate at the source identity.

Application at the source takes sections of $b$ and applies the old coordinates to the corresponding projections of the arguments. At full application, current truth is membership of the resulting Boolean value in the generic ultrafilter. In particular, the three old coordinates are not part of the test for current coextension.

## Closure and identity

Sections have finite support, since the support of the function together with supports of the supplied arguments suffices. The application rule commutes with every loop, entrance and composite. The coordinate maps are onto: the old coordinates are independent and the actual table may be empty. The interpretation of the names commutes with all arrows.

Here are some details of comprehension in this hierarchy. In the ground, Boolean evaluation of a formula at the source uses the ground domain of the quantified type; existential quantification takes the regular-open join over that domain. This is a join in the full ground algebra. The family is equivariant under the stabilizer of the parameters, so the result has finite support. Genericity gives precisely the existential truth condition, including for quantification over higher relations. The Boolean operations have the usual interpretation. A box tests all source translates and all three old cones. For a source propositional value $b$, its truth at every translate is equivalent to $b=1$: every nonzero ground regular open contains a finite condition, and some permutation transports that condition into the generic diagram. The latter fact follows from the infinitely many generic classes realizing each prescribed finite bit pattern and the infinitely many labels in each class. The old-cone tests are computed in the given components. Consequently the box test is ground-defined and equivariant.

For abstraction, take as actual table the Boolean evaluations with the arguments supplied, and as old coordinates the three abstractions in the respective old components with projected parameters. The table has support contained in a common finite support of the parameters. These rules give the usual term induction, also for iterated abstraction and partial application. In particular they do not require arbitrary external subsets of the source domains to be admitted.

Literal identity is respected. Different old coordinates are distinguished in the corresponding cone by the old interpretation of identity. If two actual tables differ, their values differ at some tuple by a nonzero Boolean symmetric difference. A source translate makes that difference true, with the tuple transported by the same permutation. Conversely identical data give identical behavior at every arrow and argument. This verifies the necessary coextension test for relational identity, including propositions. It does not identify two entities merely because their current extensions agree.

## No real structure at the source

Suppose there is a real structure at some type $\sigma$. Choose a finite common support $F$ for all its data. Let $H$ consist of the finite permutations preserving the generic diagram, and let $H_F$ be its pointwise stabilizer of $F$. These permutations act by automorphisms of the current interpretation and preserve the structure.

First its numbers are exactly the external finite successor iterates of its zero. Indeed, for each ordinary natural number $n$ the formula for being the $n$th iterate has a ground Boolean table. The pointwise regular-open join of these tables over the ground natural numbers is a ground table supported by $F$; supply empty old coordinates. Genericity makes its current extension exactly the finite orbit. It is an admitted induction test, so induction gives the assertion. Thus $H_F$ fixes each number individually. Extensionality of the real codes then makes it fix each real individually as well.

In fact each of these entities is supported by $F$ in the full ground permutation action. To see this, let $u$ be one of them, with finite support $E$. For $a\in E\setminus F$, swap $a$ with a fresh label outside $E\cup F$ in its generic class. This swap fixes $u$ by the preceding paragraph. Conjugating by permutations fixing $E$ shows that swaps of $a$ with arbitrary labels outside $E$ fix $u$. Together with the pointwise stabilizer of $E$ these generate the stabilizer of $E\setminus\{a\}$. Repeating removes every unwanted label.

The ground collection of $F$-supported entities of type $\sigma$ is therefore sufficient for reading all the numbers and reals of the proposed structure. On tuples from this collection, the Boolean entries of the structure's tables are supported by $F$. Such entries are read in the restricted generic extension obtained from the diagram on $F$: indeed, conditions with compatible restrictions to $F$ can be made compatible by moving their remaining labels apart over $F$, amalgamating classes incident with $F$ and keeping the others separate. Hence an $F$-invariant regular open cannot have opposite decisions over compatible restrictions. This proves the claimed dependence on the restricted diagram.

It follows that every membership trace of a real on the finite numeral orbit belongs to that restricted extension. The restricted tables and the ground collection of candidate entities suffice to compute the orbit and each such trace there.

Now take a label $a$ in a class disjoint from $F$. Its class real is not in the restricted extension: the bits of a fresh class are Cohen generic over the diagram on $F$, as is seen by extending the finite bit diagram independently of those classes. Nevertheless its trace on the numbers is admitted. For each $n$, intersect the Boolean table for the $n$th numeral with the Boolean value that the class of $a$ has bit $n$ equal to one, and take the pointwise ground join over $n$. This table has support contained in $F\cup\{a\}$, and empty old coordinates again suffice. Its current extension is precisely the required subset of the numbers. The representation clause for reals would give a code whose trace is the fresh class real, a contradiction.

The argument is uniform in $\sigma$. In particular the extra classical coordinates, although present at every relational type and available to higher quantifiers, do not invalidate the support argument: they are ground data fixed by all source permutations.

## The three schemas

There is no real structure at any source loop, by the same argument or transport. The first two old cones have none by the cited result, and the third has none because its domains are finite. Thus the possibility antecedent of Analytic Necessitism is false at every type.

At the classical terminal, $I^*_\sigma$ fails for every $\sigma$. In the classical Frege interpretation the numbers form a nonempty finite collection at each type; a successor operation on them cannot be injective while omitting zero. Equivalently, the finite classical hierarchy fails Peano infinity at each type. The single entrance $j_2$ therefore refutes $\Box I^*_\sigma$ simultaneously for all $\sigma$. Every instance of Arithmetic Necessitism holds, without requiring that the canonical numbers be rigid.

Finally the entrances $j_0,j_1$ retain the two old guarded arithmetics at type $t$ unchanged. For their disagreeing sentence $A$, one witnesses $I_t\land A$ and the other $I_t\land\neg A$. Both boxed alternatives in the corresponding instance of Necessity of Arithmetic are false. This proves the separation.
