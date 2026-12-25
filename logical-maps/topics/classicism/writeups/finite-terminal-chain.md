# Arithmetic variation above a finite terminal object

Both constructions separate the local infinity guard on arithmetic from the necessary infinity antecedent of Arithmetic Necessitism. They can even use the same arithmetical sentence for their disagreement.

## Arithmetic and the Henkin construction

Let $L$ be the full one-world model on one individual. Every type there is finite, by type induction. The canonical numbers contain zero and are closed under successor, so successor cannot be injective on them while omitting zero. Thus $I^*_\sigma$ fails for every $\sigma$ at $L$. Any root seeing $L$ satisfies Arithmetic Necessitism at every type.

Here is a sufficient test for standard arithmetic at another object. Require infinitely many individuals, all finite current properties of individuals, and an admitted property whose current extension is exactly the set of standard numeral intensions. Require also the ordinary arithmetic graph tables on these intensions. The zero and successor clauses, by deleting one member at each successor step, show that the $n$th numeral counts precisely the currently $n$-membered properties. Thus the numerals are distinct. Their characteristic property is inductive, and every inductive property contains them by external finite induction. Consequently these are exactly the canonical numbers. The recursion clauses, or the inductive graph definitions using the admitted graphs, give ordinary arithmetic. In particular $I^*_e$ and hence $I_e$ hold.

We use recursively axiomatized many-sorted first-order theories of action models. Include domain sorts at each object and type, arrow sorts, the category and transport laws, current application, and extensionality of intensions: agreement on every target tuple after every outgoing arrow implies identity. Include the abstraction scheme with parameters, specifying application after each arrow by the translated formula with transported parameters. Here quantifiers range over domain sorts and modalities over outgoing arrows. These are effective schemes. The finite domains and operations of $L$ can likewise be specified recursively by type.

Such descriptions give genuine action models. Recursively replace each relational entity by its entire table of extensions along outgoing arrows. Extensionality makes the replacement injective, transport becomes restriction along composition, and the abstraction scheme gives lambda closure. This argument does not enlarge the Henkin domains.

For any finite list of these recursive theories having standard-arithmetic witnesses at $V$, the union of their sets of provable arithmetic translations at $V$ is recursively enumerable and contained in true arithmetic. It cannot exhaust true arithmetic, since that would decide halting by enumerating proofs of a computation sentence or its negation. Choose a true arithmetic sentence $A$ outside this union. Each theory admits the additional assertion $\neg A$ at $V$, and first-order completeness gives a countable model of each augmented theory.

## The linear construction

The first theory has frame $V\to L$, with identities, and asserts $I^*_e$ at $V$. Include at every type the assertion that all real-number structures at $V$ have the ambient CH verdict. This is one of two recursive schemes; choosing the true ambient verdict requires no effective decision of CH.

For a standard witness, give $V$ countably infinite individuals mapping constantly to $L$. At each relational type take all pairs of an arbitrary current extension and a tail in the corresponding domain at $L$. Abstractions are admitted because their current extensions are unrestricted and their tails are the component abstractions. The arithmetic test applies. With all current relations available, second-order induction gives standard natural numbers and the real-number structures have the ordinary continuum. All subsets, injections and bijections relevant to CH are available, proving the chosen scheme.

Take the countable Henkin model with $\neg A$ supplied by the preceding argument. Prepend $W\to V$, with its composite into $L$, using countably many individuals mapping constantly to a chosen individual of $V$. At every relational type take all current extensions paired with tails in $V$. The same abstraction argument works for Henkin tails. Arithmetic at $W$ is standard and the CH verdict is again the ambient one. There are no real-number structures at $L$.

The propositional domains are the full powersets of the remaining chains. At $V$, truth, falsity and the proposition $I^*_e$ separating $V$ from $L$ suffice by Boolean closure. At $W$ the current bit is unrestricted. Intersections and unions therefore witness both Boolean completeness principles, including every boxed countability instance.

The singleton of each current point is a vanishing actuality. The last accessible point satisfying a given truth witnesses Grzegorczyk and Irrecoverability: after that truth is lost it cannot be regained. This works at every point. Finally, failures of both disjuncts of .3 would give witnesses to $\Box p\land\neg q$ and $\Box q\land\neg p$ at incomparable points, impossible on the chain.

Thus all the indicated positive principles hold, whereas $W$ and $V$ witness $I_e\land A$ and $I_e\land\neg A$ respectively.

## A symmetric extension of a countable component

For the second theory we need a different standard witness. The following construction works over any countable rooted component $K$ with root $V$.

Adjoin $W$ with individuals $D=\mathbb N$ and endomorphisms the group $G$ of finite permutations of $D$. Add arrows $kj$ indexed by arrows $k$ out of $V$, where $j:W\to V$, with $jg=j$ for every $g\in G$ and composition inherited from $K$. The individual map of $j$ is constant. These prescriptions are associative and respect identities.

Let $P$ consist of partitions of finite subsets of $D$ with a finite binary string assigned to each class. Extension preserves the old partition on old names and extends the strings. New names may join existing classes. Let $B$ be its regular-open completion, with the natural renaming action. A finite set supports an object if its pointwise stabilizer fixes it.

Construct ground domains by type recursion. A relational entity is a pair $(f,y)$, where $y$ is an entity of the same type at $V$ and $f$ is any finitely supported Boolean-valued table on ground argument tuples. Put

$$g(f,y)=(gf,y),\qquad (gf)(\bar a)=g\bigl(f(g^{-1}\bar a)\bigr),\qquad j(f,y)=y.$$

This includes nullary tables for propositions. Partial application restricts the table to the supplied arguments and applies the tail to their images. The action laws follow immediately.

Take a countable elementary substructure $M$ of a sufficiently large $H_\theta$ containing the construction and all its domain and operation sequences. Retain the ground entities in $M$. All names, finite permutations, conditions and elements of the countable component are retained. Choose a filter meeting every dense subset of $P$ in $M$, inducing a Boolean ultrafilter $U$ on $B\cap M$. Current application means $f(\bar a)\in U$.

Compute ground Boolean truth values using Boolean operations, joins over ground domains for existentials, and joins over permutation and component arrows for possibility. Component truth values are zero or one. Equality is ground identity. These computations are equivariant, including the component clauses since $jg=j$. A formula's table is therefore supported by the union of its parameters' supports; its tail is the corresponding abstraction in $K$. The pair belongs to the ground domain and, for retained parameters, to $M$.

For a joining family in $M$, conditions disjoint from its join or below some family member are dense. Elementarity supplies retained witnesses. Genericity thus proves the truth lemma by induction, including higher quantifiers and modal joins. Equivariance gives the abstraction clause at every permutation; the component tail gives it at every $kj$.

Distinct tails are distinguished in the component. Distinct tables differ on a retained tuple by a nonzero Boolean element $b$. The translates of $b$ have join one: move a condition below $b$ off the finitely many names of any prescribed condition and amalgamate. Genericity puts some $gb$ in $U$, distinguishing the tables at arrow $g$ on the permuted tuple. Ground identity is consequently literal identity of intensions.

Finite individual properties are admitted. The standard numeral intensions are invariant ground data, with their prescribed tails. The characteristic table of their set, and the ordinary graph tables on them, can be taken two-valued with arbitrary component tails. These tables are retained by elementarity. The arithmetic test applies.

## The obstruction to real-number structures

We spell out the real-structure content of the argument. In number-and-set notation the relevant clauses are second-order induction for $N,0,s$, distinct finite successor iterates, and the following representation and extensionality clauses for the real carrier $R$ and membership relation $E$:

$$\forall X^{\sigma t}\,\exists r\in R\,\forall n\in N\,(E(n,r)\leftrightarrow Xn),$$

$$\forall r,r'\in R\,\bigl(\forall n\in N\,(E(n,r)\leftrightarrow E(n,r'))\to r=r'\bigr).$$

Only current representation of admitted subsets is needed. The equality in the uniqueness clause is identity of carrier entities. We give the ordered-field completeness argument as well, so the obstruction does not depend on choosing binary-set rather than ordered-field coordinates for reals.

The generic partition has infinitely many infinite classes, with distinct total binary sequences on distinct classes, by the dense sets extending any finite condition. Write $r_i$ for the sequence of name $i$. Finite permutations within these classes preserve the generic evaluation and act as automorphisms of current application.

Two facts about supports are useful.

1. An entity fixed by all within-class permutations fixing a finite $S$ is supported by $S$ under the whole group. Indeed, move its finite support off itself outside $S$ by such a permutation. The intersection of the two supports is a support: the two pointwise stabilizers generate the stabilizer of their intersection, by factoring transpositions through fresh names.
2. A retained sequence $(b_n)$ of Boolean elements each supported by $S$ cannot evaluate to $r_i$ if the class of $i$ misses $S$. Otherwise some condition separating $i$ from $S$ could force agreement at every bit. Duplicate the entire finite class of $i$ in that condition onto fresh names by a permutation fixing $S$. The renamed condition forces agreement with the duplicate sequence. Amalgamate the conditions and assign opposite bits at a fresh position to their two classes. This is impossible. Thus the Boolean meet expressing agreement is zero below separation, and genericity for the retained sequence proves the claim.

Suppose a structure has parameters supported by $S$. Its finite successor iterates exhaust its numbers: the table for these iterates is admitted by taking the Boolean join of their finite-iterate tests and applying induction. Every number is therefore fixed by the within-class automorphisms fixing $S$. Extensionality fixes every real under these automorphisms as well. Fact 1 gives each real full permutation support contained in $S$.

Choose $i$ in a class missing $S$. The table coding $r_i$ on the numbers is admitted: join the finite-iterate tests conjoined with the corresponding Boolean bit tests for $i$. It has support contained in $S\cup\{i\}$ and belongs to $M$. Its representing real would yield a retained sequence of Boolean membership tests supported by $S$, contradicting Fact 2.

For a complete ordered-field presentation, the completeness clause needed is existence of a least upper bound for each admitted nonempty bounded property of field elements. The finite positive multiples of one form an admitted table by the same join construction. They are unbounded, since subtracting one from a putative supremum would still give an upper bound. Hence the field is Archimedean, and rational cuts distinguish its elements. Within-class automorphisms fixing the field parameters fix every rational and therefore every field element. Fact 1 applies again.

Take the supremum of the admitted table of finite sums $\sum_{k<m}2r_i(k)3^{-k-1}$. This table is obtained by joining the tests for finite binary prefixes and the corresponding rational values. Each bit is recoverable from the supremum by a finite rational-interval test: the closed intervals of width $3^{-m}$ beginning at the distinct length-$m$ prefix sums are disjoint. The resulting retained sequence of tests is supported by $S$, again contradicting Fact 2. Both arguments work at arbitrary carrier type.

## The second Henkin component

For the second recursive theory allow endomorphisms at $V$, a single arrow from $V$ to $L$, and no return arrows. Assert $I^*_e$ at $V$ and the absence of real-number structures at $V$ at every type. The symmetric extension over $L$ just constructed supplies a standard-arithmetic witness. This completes the justification for applying the common incompleteness argument to both theories.

Take a countable Henkin model of the second theory with $\neg A$ at $V$. No external support or genericity condition is imposed on this component. Apply the symmetric extension construction to it, obtaining the final root $W$. Arithmetic is standard at $W$, and the obstruction excludes real-number structures there. The component excludes them by its axioms, and $L$ is finite. All instances of Necessity of Second-Order Analysis and Non-contingency of CH therefore hold vacuously. The terminal object gives Arithmetic Necessitism, while the two locally infinite points disagree on $A$.

In both models additional signature constants can be interpreted by a fixed individual and the empty relational intensions at the root, with transport along the specified arrows. The parameterized abstraction verifications in fact permit arbitrary root interpretations. All the verdicts above concern pure sentences and are unchanged by these expansions.
