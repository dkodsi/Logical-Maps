# Arithmetic exits, finite vetoes and reversible classes

There are two useful ways of arranging arithmetic disagreement without a possible continuum. In the first, an additional finite alternative makes Arithmetic Necessitism true without making arithmetic necessary. In the second, reversible moves give necessary vicinity without preventing the acquisition of new numbers.

We use the generic partition construction of **Arithmetic disagreement with Grz and no possible continuum** and the permutation variant of **Generic labelled classes with entrances to two disagreeing arithmetics**. We give the details needed for singleton individuals, the choice of exits, and the different identity tests.

## Two source constructions

Use a countable transitive collapse $M$ of a countable elementary substructure of a sufficiently large regular $H_\kappa$. Include any specified countable exit models and their enumerations before taking the collapse. All finite-type ground constructions below are available in $M$.

On a countably infinite set $A$ force with finite partitions of finite subsets, with a finite partial binary real attached to each block. Extensions preserve old equivalences and inequivalences and extend the bits. Write $B$ for the ground Boolean completion and $H$ for a ground-generic ultrafilter. The resulting classes are infinite, infinitely numerous and have distinct real labels, called colours, by the usual fresh-site and fresh-bit extensions.

A Boolean value supported by a finite set $F$ belongs to the algebra for the restriction of the generic to $F$. Indeed, conditions with compatible restrictions can be amalgamated after moving private sites of one off those of the other by a permutation fixing $F$. Merge blocks linked through $F$. Thus opposite deciding conditions for a supported value cannot have compatible restrictions. Restriction is a complete projection by the same extension argument. Consequently a ground sequence of Boolean values supported termwise by $F$ reads a real in $M[H|F]$. The colour of a class missing $F$ is not in that extension: after specifying the finite partition on $F$ and a site of the new class, its bits are an independent Cohen coordinate.

Use singleton individuals everywhere. The source has either of the following systems of moves:

* **Erasures.** Ground moves $L$ are bijections from cofinite subsets of $A$ onto $A$. Actual moves are external bijections of this form preserving the colour of each surviving site.
* **Permutations.** Ground and actual moves are both the group $G$ of all ground permutations of $A$, without a colour restriction.

In both cases composition puts the later move on the left. For each exit $i$ there is a basic arrow $j_i$ to its one-object model, followed by all its moves, with $j_i h=j_i$ for every source move $h$. There are no arrows between exits or back to the source.

## Names and identity

At a relational type, with tuple set $D$ of lower ground names, take ground tables $P(h):D\to B$ for ground moves $h$, together with an arbitrary coordinate $P_i$ in each exit carrier of that type. Require a finite pin $F$: agreement of moves on $F$, including deaths, gives identical rows. Require $P(\pi h)=\pi P(h)$ for $\pi\in G$, acting on arguments and Boolean values. Shifts are $(hP)(k)=P(kh)$ and leave exit coordinates unchanged. The shifted pin is the surviving image of the original pin. External erasures act by matching their finite prescription on the pin by a ground move. Matching successive prescriptions verifies composition.

For erasures use the Boolean equality test of **Arithmetic disagreement with Grz and no possible continuum**. For a joint pin of $P,Q$, meet over all finite prescriptions on it, conditionally on colour agreement at every surviving site and its image, the requirements

$$\bigwedge_{b\in D}\big(P(h)(b)\leftrightarrow Q(h)(b)\big),$$

where $h$ extends the prescription. Require also equality at every exit. This Boolean value $E(P,Q)$ tests exactly agreement on all actual transported applications and exit coordinates: every colour-compatible prescription extends by infinitude of each class, and genericity computes the indicated ground meets. Thus the test is independent of the chosen pin and equivariant under ground relabelling.

For permutations use ground literal equality, with Boolean value zero or one. This too is exactly observational equality. A difference between ground rows reduces by equivariance to a nonzero Boolean difference on an identity-row tuple. Some ground permutation moves that difference into $H$: the orbit of the generic meets every basic condition, since every finite labelled pattern is realized somewhere in the generic partition. Transport the tuple by that same permutation. Distinct exit coordinates are distinguished by exit observations.

In both constructions admit only tables whose ground rows respect lower Boolean equality with value one. This inductive requirement is shift-stable and equivariant. Take the quotient by equality in $H$ and read current extensions by $P(1)(b)\in H$. Actual equality persists by composition. In particular, current coextension alone is not the identity test.

Every finitely supported ground row respecting lower equality is available currently. On moves live on its support take its translate by a matching permutation; on the other moves take the empty row. Give it arbitrary exit coordinates. This also works for the empty tuple.

## Interpretation and closure

Compute current formulas in the ground by Boolean connectives, the indicated equality tests and joins or meets over entire ground sorts. Genericity gives classical truth on the quotient, including for higher quantifiers. The row of an abstraction at $h$ computes its matrix with shifted parameters and fresh argument names. Its exit coordinates are the corresponding abstractions on the exit parameters. Application takes sections with transported arguments, and at exits uses exit application.

These clauses are justified simultaneously by induction. Ground computation is equivariant, including quantification by bijective relabelling, so abstraction rows satisfy the permutation law; the union of parameter pins suffices. At each ground row the matrix respects equality of fresh arguments, by induction at every generic, giving the Boolean row requirement. Independence of representatives of the resulting abstraction is tested only along actual arrows, where parameter equality persists, and at the exits. The same argument with sections covers partial application. Composition proves transport, including through each absorbing exit. Singletons are supplied by equality rows. Thus substitution, conversion and the classical clauses hold; agreement of equivalent bodies at every transported observation gives identity of abstracts, as required by Logical Equivalence. No preservation of equality by arbitrary ground erasures at a fixed generic is assumed.

## Absence of real structures

Suppose a real structure at the source has parameters jointly pinned by $F$. For standard $m$ let $T_m(z)$ be the ground Boolean computation of reachability from its zero in $m$ successor steps. The countable join of these rows is supported by $F$ and respects equality, so is an admitted current property. Induction in the structure gives exactly the standard orbit as its numbers.

Colour-preserving finite permutations fixing $F$ preserve current satisfaction. Indeed, ground computations on finitely pinned parameters are supported by the union of their pins, and the restricted generic is preserved under matching colours. Such permutations fix each number, hence by extensional representation each real of the structure.

Each such fixed object has a name pinned by $F$. For erasures take a name pinned by $S\supseteq F$, move its private sites to fresh sites of the same colours, and then erase the copied private sites while fixing $S$. Equality of the two names persists under this move, and the copied name now has pin $F$. For permutations, equality is ground literal equality. For each private site its transposition with a fresh classmate fixes the name. Conjugating by permutations fixing $S$ gives the same assertion with any fresh site. Together with the fixers of $S$ these transpositions give invariance under all fixers of $F$, by matching finite restrictions. Equivariance then makes $F$ a pin.

For a real representative $x$ so pinned, its membership bits are computed by the ground sequence

$$c_m(x)=\bigvee_z(T_m(z)\land J(z,x)),$$

where $J$ computes membership. Each bit is supported by $F$, so the represented real belongs to $M[H|F]$. But for a site $a$ in a fresh class the row $\bigvee_m(T_m(z)\land b_{a,m})$, using its colour bits, is admitted with support $F\cup\{a\}$. Its trace is the missing real. This contradicts representation. The argument works at every type and with any of the specified exits.

## Standard sources and nonstandard exits

At propositional type both sources are infinite: use separate site-liveness tables for erasures, and site colour-bit tables for permutations, distinguished in the latter case by ground literal equality. Finite adjunction and finite bijection graphs give the ordinary finite Frege computations. The ground countable join of equality with the pure numeral iterates is an admitted current property, since those terms have empty pins. Induction therefore gives exactly the standard canonical numbers at $t$, with both arithmetic guards true. Independent exit coordinates do not alter this argument.

The erasure source without exits satisfies Grz. For a currently true scalar choose a truth-preserving move deleting maximally many sites of its pin. Truth depends only on which pinned sites survive: surviving images of the same colours are matched by a colour-preserving permutation, and locality gives the same truth. After the chosen move falsity cannot be followed by renewed truth. With exits the argument still works if the scalar cannot hold at any exit observation; otherwise use Grz in an exit where it can hold.

For each variant separately form the recursive first-order action theory of its one-object construction without exits, as in **Arithmetic disagreement with Grz and no possible continuum**. Use sorts for moves and each finite type, action and term equations in all finite contexts, classical current clauses and separation by transported applications on all local tuples. Require singleton individuals, absence of real structures at every type, the two guards at $t$ and interpreted PA there. Require Grz in the erasure theory and group moves in the permutation theory. These are recursively enumerable requirements, witnessed by the respective standard sources just constructed.

The arithmetical consequences at $t$ form a consistent recursively enumerable extension of PA. Its consistency sentence $C$, using finite proof certificates, is true in the standard numbers but unprovable in that extension by the second incompleteness theorem. Hence the action theory with the translation of $\neg C$ has a countable model $K$. Use this model as an exit in a fresh run of the corresponding construction, including its code in the ground. In each run the source and $K$ disagree on $C$ with the arithmetic guard true at both. This refutes Necessity of Arithmetic.

## The finite veto

In the erasure run add a second independent exit, the full classical one-point model on singleton individuals with identity moves. Every finite type there is finite, so no real structure exists and every Peano infinity guard $I^*_\sigma$ fails. Thus at the source **every** antecedent $\Box I^*_\sigma$ fails. Arithmetic Necessitism holds. Both exits satisfy Grz, so the preceding erasure argument proves Grz at the source. There is no real structure at any observation, giving Necessity of Analysis and Second-Order Analytic Necessitism vacuously. The finite exit does not remove either observation witnessing arithmetic disagreement.

## The reversible alternative

In the permutation run use only $K$. The scalar with all source rows full and exit coordinate bottom witnesses vicinity: from any source loop one can return by its inverse to any current truth. At the exit, top witnesses vicinity by the group law there. Thus vicinity holds necessarily. Again there is no possible real structure.

Here $\Box I^*_t$ holds. Take the tester on canonical numbers with full source rows and exit coordinate the pure property of not being a contradiction-proof certificate for the arithmetical theory above. For every standard numeral that assertion is provable in PA by finite verification. Consequently the tester necessarily accepts each current number, including through every exit continuation. But $K$ has a canonical number failing the test since it satisfies $\neg C$. By the necessary-test criterion for weak inextensibility, the canonical number property is not even weakly inextensible, hence not rigid. This refutes Arithmetic Necessitism.

In both runs the pure constructions extend to arbitrary signatures by the unique individual and top relations, which transport correctly on all arrows.
