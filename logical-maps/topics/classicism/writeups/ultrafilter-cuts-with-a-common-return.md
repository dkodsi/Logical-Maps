# Ultrafilter cuts with a common return

There is a model of C in which Countable Boolean Completeness at type $t$ and Finite Inextensibility both hold necessarily, but Tame Rigidity fails. The construction uses the common return of *A common return for invariant extensions*, with a different component algebra. No permutation restrictions on extensions are needed.

The distinction exploited here is between comparing a family of bits modulo an ultrafilter and comparing a family of whole extensions modulo that ultrafilter. The former gives just one bit. The latter still permits a diagonal omission invisible to every fixed argument.

## The cuts

Fix a free ultrafilter $U$ on $\mathbb N$. Take a monoid $M$ consisting of the identity $1$, plain cuts $P_\alpha$ and tagged cuts $T_{\alpha,n}$, for $\alpha<\omega_1$ and $n\in\mathbb N$. Order the levels lexicographically by $(\alpha,0)$ for plain cuts and $(\alpha,1)$ for tagged cuts, with the identity above everything. All the columns at a tagged level have the same level.

Write products in observation order. A product retains the factor of lower level, retaining the first factor in a tie. This is associative: a word retains the first occurrence of its lowest level. In particular, after any tagged cut, a strictly lower plain cut gives that plain cut independently of the column.

For rows indexed by $M$, agreement means literal agreement at the identity and every plain cut, and, separately for each $\alpha$, agreement on a $U$-large set of columns at $\alpha$. For extension-valued rows the agreement required in a column is equality of the **whole extension**. There is no requirement of one large set working at every rank.

## Carriers and observations

Use sites $R,W$ with the same countably infinite individual domain and identity observations on individuals. Construct relation carriers in order of type complexity. For a relation type with argument tuple $\bar\sigma$, write $A_R,A_W$ for the already constructed tuple domains. For propositions these are singleton tuple domains.

At $R$ take all pairs
$$
x=(E_x,B_x)\in\mathcal P(A_R)\times\mathcal P(A_W).
$$
At $W$ take a parent $jx$ in the corresponding root carrier and a row $D_x:M\to\mathcal P(A_W)$ satisfying
$$
D_x(m)=D_x(1)\quad\text{at every cut of sufficiently high ordinal rank}.
$$
The bound may depend on the entity. Compare parents literally and rows by the agreement convention above. Thus these carriers are sets of equivalence classes; a row used for calculation is a representative. The current extensions are $E_x$ and $D_x(1)$ respectively.

The root observation $h:R\to W$ gives $x$ parent $x$ and constant row $B_x$. Return $j:W\to R$ takes the parent. A core observation $m$ at $W$ preserves the parent and shifts the row to
$$
k\longmapsto D_x(mk).
$$
It is convenient to carry out these shifts on representatives. A shifted row is admissible: for a nonidentity cut $m$ it is constant at its new actual value above the level of $m$.

Here and below tagged observations are evaluated with the large-set convention, not as separately specified maps on the quotient. Indeed, if two representatives agree, their shifts agree as entities at every plain cut and at $U$-almost every column of each tagged level. At a cut $m$, the lower levels of the shifted rows are the old lower levels; the remaining levels have the value at $m$. Agreement at $m$ therefore suffices. This also proves the assertion simultaneously for any finite tuple of representatives.

The observation equations on representatives are
$$
j(hx)=x,\qquad m(hx)=hx,\qquad j(mx)=jx.
$$
Together with the monoid law they reduce observations from $R$ to the identity and $h$, and observations from $W$ to the core cuts, return, and return followed by $h$. In particular the latter observation at $W$ need not be the identity.

## Interpretation of C

Use one fixed individual for individual names and top relations for relational names. The current application of a fully supplied relation tests membership in its current extension. For an abstract at $R$ take its entire current body extension on the root tuple domain, and for its second coordinate take the body extension at $W$ on the transported free assignment, allowing every bound tuple at $W$. At $W$ take the parent calculated at the parent assignment, and at each core cut take the whole current body extension there on the shifted free assignment, again allowing all current bound tuples.

These clauses give admissible entities. In fact every representative is fixed by every sufficiently high cut: below that cut the rows are unchanged, and above it they already have their actual value. A finite free assignment has a common such bound. Above this bound the entire extension of an abstract is its actual extension, without any bound on the ranks of the newly quantified arguments.

For well-definedness, changing representatives of the free parameters leaves their shifted entities unchanged at every plain cut and on a common large set at each tagged level. On that set the body extensions agree for **all** bound arguments, by induction on the body. No intersection of large sets indexed by the bound domain is being taken. The parent calculation is independent of representatives as well.

For clarity, the shift verification uses whole rows, not just the current application clause. For an abstract calculated on a free assignment $a$, shifting by $m$ gives at $k$ the extension calculated on the assignment shifted by $mk$. This is exactly the extension obtained by first shifting the free representatives by $m$ and then calculating the abstract at $k$, by associativity. The parent calculations agree because core shifts preserve parents. At $h$ the row stays constant on the core and has the original root calculation as parent; at $j$ the assertion follows from the parent clause. For partial application the same calculation slices the row at the observed supplied arguments. These checks prove the shift and substitution identities by induction, including partial applications and abstraction over relational arguments. They give beta and eta with literal equality of the resulting entities.

All current extensions are available at both sites: at $W$ use a constant row and any parent. In particular singleton tests separate distinct quotient entities, so current Leibniz identity is literal carrier identity. The classical current clauses validate H. H-equivalent bodies agree on every assignment used for the extension calculations, and hence give equal abstracts, validating Logical Equivalence and C.

Consequently the box at $R$ tests current truth and truth at $h$. At $W$ it tests current truth, truth at every plain cut, truth on a large set at each tagged rank, and the full root box on the parent. Equivalently these are the conditions for the proposition to equal top. Relational entailment has the corresponding whole-extension inclusion conditions, as is also seen by applying the box to the universally quantified pointwise implication. This explains why tests with fresh arguments at a component must not be replaced by tests just on the incoming root arguments.

## Countable Boolean completeness

At the root the scalar algebra has two independent bits. At the component it has the parent scalar, an actual bit, a bit at each plain level and a bit at each tagged level. Indeed every sequence of bits has a unique constant representative modulo $U$. The only restriction on these coordinates is that both kinds of level bits eventually equal the actual bit. Conversely every such list is realized by using constant columns at each tagged level. The order is coordinatewise, including the parent order.

A countable family of these lists has a coordinatewise join: the supremum of its countably many ordinal bounds is still countable, and above it the joined level bits equal the joined actual bit. The parent join exists at $R$. The empty family gives bottom. The resulting entity satisfies the stated upper-bound equivalence against every proposition in the component carrier.

To relate this calculation to the internal countability condition, all current fields and all current comparison and injection relations are available. Frege finiteness is ordinary finiteness: the ordinary finite fields constitute an admitted inductive collection, and each ordinary finite field is obtained by finitely many adjunctions. Equinumerosity of current fields is ordinary equinumerosity, since all current bijection graphs are available. Thus the finite cardinalities at any parameter type are indexed by a subset of the natural numbers, with equal finite sizes counting only once. An injection into those cardinalities gives an externally at most countable field. This uses cardinalities, not a count of the many literal relations that can have a given finite extension.

The join calculation therefore proves the countable completeness schema at both sites, hence necessarily at $R$.

## The finite bound

At $W$ we prove the stronger local assertion that every weakly inextensible relation has finite current extension. Recall the weak test: a relation necessarily accepting each current instance separately must be entailed by the relation under test.

Suppose $F$ has infinitely many current instances. Choose distinct tuples $x_n$ among them. Choose a plain cut $P_\beta$ above common bounds for all their representatives and for $F$, and choose $\alpha>\beta$. This is possible by countable cofinal boundedness in $\omega_1$.

Make a tester $G$ with top parent and full rows except at $T_{\alpha,n}$, where its extension omits exactly $x_n$. This is an admitted row, constant above rank $\alpha$. Every fixed current tuple $y$ necessarily passes it. Indeed the only possible exceptions are columns in which
$$
T_{\alpha,n}y=x_n.
$$
Applying the lower plain observation to such an equality gives $P_\beta y=x_n$, by the product law and fixation of $x_n$. Thus at most one column is exceptional. Its complement belongs to $U$, and the parent tests are unrestricted.

Nevertheless $F$ does not entail $G$. At every column of rank $\alpha$ the row of $F$ is its actual extension and contains the omitted tuple. Whole-extension inclusion fails on the entire level. This proves the local assertion, with no restriction on argument types. The nullary case is finite outright.

Now let $F$ be inextensible at $R$. Its incoming value $hF$ is weakly inextensible at $W$, so its current field is a finite list $u_1,\ldots,u_k$. The finite disjunction of the tuple haecceities of these instances necessarily accepts each of them, by identity under observation. Weak inextensibility bounds $hF$ by this disjunction. Returning gives a bound on $F$ by the haecceities of $ju_1,\ldots,ju_k$, allowing repetitions and the empty list. Thus the root field is finite too. At $W$ inextensibility implies local weak inextensibility by reflexivity. Together the two bounds prove necessary Finite Inextensibility at $R$.

## Failure of tame rigidity

At $R$ take the universal property of individuals, with full extensions in both coordinates. It is weakly persistent. If a root tester necessarily accepts each of its current instances, the tester is full at both coordinates, since the individual domain is constant and individual transport is the identity. Thus the universal property is weakly inextensible as well.

Its current field is infinite. The finite bound just proved excludes its inextensibility, and therefore its rigidity. More explicitly, its incoming field at $W$ admits the diagonal tester above, which is not a root test. This is the required failure of Tame Rigidity at the same root where both necessary premises hold.
