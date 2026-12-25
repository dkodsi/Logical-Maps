# Cohen cuts with an elementary arithmetic exit

Barcan holds necessarily at every type and the arithmetic sentences agree everywhere. Nevertheless Arithmetic Necessitism fails because the number property at the source need not exhaust the numbers at the exit.

Use the construction of [Arithmetic disagreement with Grz and no possible continuum](cohen-cuts.html), with its unordered sites and cofinite-domain colour-preserving bijections. Write B for its one-object model without an exit. We change the choice of exit, and prove the additional signs, including the lifting assertion needed for rigidity of rigidity.

## The elementary exit

Use the many-sorted first-order action presentation in the source: carriers at all types, arrows, transport, current applications, term equations in finite contexts, classical clauses and separation by transported applications. Take the complete first-order theory of B in this presentation, using the pure language. Add a constant d of the type of the Frege numbers at t, with the axioms

$$
N_t(d),\qquad \forall h\,(hd=d),\qquad d\ne\bar n\quad(n\in\omega).
$$

Every finite subset is realized in B by a sufficiently large ordinary numeral. Pure numeral terms are fixed by transport. Compactness and downward Löwenheim–Skolem therefore give a countable one-object action model K satisfying these requirements and elementarily equivalent to B in the old presentation. In particular K retains surjectivity at every type, identity transport at e, Grz, the infinity and Peano requirements, and absence of real structures at every type. This use of complete theory requires neither effectiveness nor a consistency assumption.

## The new source

Take a fresh ground as in [Arithmetic disagreement with Grz and no possible continuum](cohen-cuts.html) containing K and its enumerations, and run precisely its construction with the single absorbing basic exit j to K. Denote the resulting source by W. In particular source individuals are K individuals, j is identity on them, and every relational name has an unrestricted whole K coordinate independent of its ground table. Source shifts leave this coordinate unchanged.

The admission and term-interpretation lemmas of that construction apply unchanged: their exit hypotheses are a countable ground one-object action model of the indicated classical clauses, separation and term laws, with identity individual transports. They do not require arithmetic disagreement. Specifically, at each relational type the ground rows respect lower Boolean equality, literal equality tests all actual observations and whole exit equality, abstractions use fresh local tuples and the K abstraction on projected parameters, and application uses transported arguments. Thus the quotient interpretation satisfies C at all types, not just at the arithmetic types. Constants can be assigned as in the source. The source's proof of absence of real structures applies with this coordinate, since permutations and erasures leave it unchanged. Its surjectivity proof applies to every ordinary arrow; j is onto by the unrestricted coordinate, and K arrows are onto by elementary equivalence. Consequently necessary Barcan at all types holds. The source's maximal-deletion argument with the Grz exit gives necessary Grz. Absence of real structures everywhere gives both analytical necessitisms and Necessity of Analysis.

## Arithmetic agreement

The standard-numeral argument in [Arithmetic disagreement with Grz and no possible continuum](cohen-cuts.html) extends from e and t to every type, in both B and W. Here are the details of that extension. Every carrier is infinite: this is already proved for e and t, and at any positive-arity relation type one can use the constant-in-the-tuple lifts of the infinitely many distinct liveness scalars, with empty exit extensions when applicable. They are distinguished by ordinary observations on nonempty tuple domains. At each type finite sets and finite bijection graphs are available by the supported-current-row lemma, using finite combinations of lower equality tests. Hence the ordinary numeral iterates have the correct distinct finite cardinalities and the ordinary finite successor, sum and product computations hold. For that type the ground countable join of the equality tests with the pure numeral iterates is a ground current row with empty support, respecting equality. Genericity makes its current extension exactly the external numeral orbit. It contains zero and is successor closed, so induction excludes additional Frege numbers. This argument works separately at every finite type; it uses no claim that arbitrary external subsets are admitted.

Thus B and W have standard arithmetic at each type. K agrees with B on each translated arithmetic sentence and guard by elementary equivalence. Every observation from W is either at W or at the one object K, so for each arithmetic sentence the same guarded alternative holds everywhere. This proves the entire Necessity of Arithmetic schema, not just agreement on a particular consistency sentence.

## Rigidity of rigidity

Two useful sufficient facts are that rigid relations remain rigid under transport (by the leading boxes), and that every rigid relation at the target of a move has a rigid preimage. Together they make the predicate D(R):=Rigid(R) persistent and inextensible: for the latter, if each current instance of D necessarily passes a tester, lift any target instance to a current instance and apply that hypothesis. Applying these facts at all observations gives the required boxed rigidity. This argument includes nullary relations.

First establish the lifting fact in B. For any ordinary arrow h and target relation R with finite pin U, h is onto on sites. The finite prescription u↦h⁻¹u on U extends to an actual colour-preserving permutation π. Then h(πR)=R, by agreement on the pin. Actual permutations are automorphisms of the current interpretation, with arrows conjugated, by the locality and transport lemmas of the source; hence πR is rigid if R is. This proves necessary Rigidity of Rigidity in B and, more particularly, rigid-preimage existence for each arrow and relation type. The latter is a first-order assertion in the action presentation, so it also holds in K. The same permutation argument works for ordinary arrows of W, since the extra coordinate is unchanged and jπ=j.

It remains to prove rigid lifting through j. Given a rigid R in K, use exit coordinate R and, on every ordinary ground row, the Boolean-valued function with value one precisely on tuples b for which R holds currently of jb in K, zero otherwise. This is a ground table with empty pin: projection is invariant under ground relabelling, and lower equality entails equality of projections. Call the resulting relation S. It is fixed by ordinary source shifts and its current extension is exactly the pullback of the current extension of R.

Persistence of S follows from jh=j and persistence of R. For inextensibility let a tester Y pass necessarily on each current S-tuple. At an ordinary arrow h, any S-tuple b there has a preimage a by tuple surjectivity; ja=jb implies Sa, so the transported tester passes on b. At K every current R-tuple has an S-preimage by surjectivity of j. Thus jY passes necessarily on every current R-tuple, and inextensibility of R gives the required inclusion throughout K. These arguments repeat after every ordinary move since S is fixed, and its exit is already rigid. Thus S is rigid, not merely currently coextensive with a pullback. Composing lifts handles all arrows through j. This proves necessary Rigidity of Rigidity throughout the model.

## Failure of arithmetic necessitism

The Peano infinity guard at t holds necessarily. Use a tester with every ordinary row full and K coordinate the property λx.x≠d. This is admitted by the unrestricted-coordinate construction. Every current W-number is an ordinary numeral, hence passes necessarily: its exit is that same numeral term, and in K both it and d are fixed by every arrow and distinct. But at the basic exit d is a number and fails the tester. Thus the canonical number property fails even weak inextensibility at W.

In particular elementary agreement of the two arithmetic interpretations does not repair the failure: the separating tester uses the new parameter d, whereas Necessity of Arithmetic concerns sentences. Nor does surjectivity contradict the example: d has source preimages as an object, but none of those preimages is a source number.
