# Directed continuations and supported sections in action models of C

Two constructions separate the conditions on self-atoms. The first uses a full action model. The second restricts the domains at one object by a support condition, while retaining enough unrestricted tables at another object to distinguish two transient continuations.

## Semantic conventions

Use the relational action semantics of Classicism, Appendix D. An entity of type $\bar\sigma t$ at an object assigns to each outgoing arrow an extension of tuples of the argument types at the target. For propositions these extensions are bits. The current extension is the identity row. Transport along an arrow restricts the table by composing that arrow with each further continuation. Individuals will always form a singleton.

In particular, the order on relations is inclusion at every row and every tuple, not inclusion of current extensions alone. We verify below that the restricted domains are closed under the term operations and have current predicates separating distinct entities. Thus identity is literal equality of entities. In both constructions the domains and transports are specified before interpreting any constants. Arbitrarily chosen values of constants at the evaluation object are transported along arrows, just as parameters are. No additional principle concerning the realization of assignments to names is required.

## 1. Directed pairs of natural numbers

Take one object with monoid $M=\mathbb N^2$ under addition. At every relational type admit all tables on $M$ with extensions in the indicated argument domains. Transport is $F_a(b)=F(a+b)$. These full domains admit abstraction by evaluating the body at each arrow on every current argument, and application by taking the appropriate slices at transported arguments. Composition gives substitution and the abstraction identities. All current predicates, in particular singleton tests, are available. This is the full action interpretation of C.

Suppose $\Diamond\Box p$ holds, witnessed by $a$. For any $b$, the continuation $a$ from $b$ reaches $b+a=a+b$, where $p$ holds. Hence $\Box\Diamond p$. This argument applies to every proposition at the sole object, so the universally quantified .2 axiom holds necessarily.

The proposition supported on $\{(1,0),(0,1)\}$ has exactly two true rows. At either, its residual is the identity-only proposition, an atom. It is therefore a self-atom, but either singleton support gives a proper nonzero part. This already refutes the relational schema at its propositional instance, and by reflexivity refutes its necessitation.

### The ordinal benchmark and small algebras

We give the singleton-individual argument for forcing possibilism, as in the public construction Settling words with glued constants, noting the domain facts needed here.

At type $\rho=(eet)(et)t$ consider the finite collection $Z$ of tables given at every arrow by the same Boolean function of the two current bits of the order and field on the sole individual. Membership in $Z$ is available as a current predicate. Inexact ordinal zero belongs to $Z$: well-orderhood on the singleton is a test of those bits. Successor preserves $Z$, since restricting the order and field to a predecessor segment is likewise determined by the two bits and the sole possible individual.

For the limit clause, a rigid family $L$ satisfies
$$
L(a)=s_a[L(0)],
$$
where $s_a$ denotes transport on its arguments. Indeed persistence gives inclusion of the images, and weak inextensibility gives the reverse: a missing preimage could be detected by the tester omitting precisely the offending entry at $a$, which is available in the full domains. Every member of $Z$ is fixed under transport. Consequently a rigid subcollection whose current members belong to $Z$ has the same finite extension throughout. Its limit tests well-orderhood and the conjunction of the same members' tests, again a uniform Boolean function of the current bits. Thus $Z$ is an induction predicate for the inexact ordinal constructors, and the benchmark $H$ is finite.

All actual subsets and relational graphs on the domains are available. If a carrier is infinite, choose a countably infinite subset $Y$. It strictly exceeds $H$. Every $A\subseteq Y$ strictly smaller than $Y$ is finite, so take a finite $C\subseteq Y$ of size $2^{|A|}$. Use a bijection from the actual subsets of $A$ to $C$, with the coding relation assigning to each predicate representing a subcollection the code of its current extension. This includes nonrigid predicates and identifies codes exactly according to coextension. Its current graph is admitted. Hence $Y$ is power-closed in the required sense, contradicting smallness.

It follows that every small complete Boolean algebra at any admitted carrier type is finite. With $k$ atoms it is isomorphic to the interval below a proposition supported on $k$ distinct arrows: all subsets of that support are available, and the interval order is inclusion. The isomorphism has an admitted current graph. Bottom handles $k=0$ if the trivial algebra is allowed. This proves forcing possibilism.

## 2. A supported family of sections

Let $I=\mathbb R\setminus\mathbb Q$. Let $G$ be the group of increasing bijections of $\mathbb Q$, acting on $I$ by their extensions to Dedekind cuts. An object of a $G$-set is supported if it is fixed by the pointwise stabilizer of some finite subset of $\mathbb Q$.

Use two objects $O,V$, with arrows

- $i:O\to V$ for each $i\in I$;
- $r:V\to O$;
- the words $u:V\to V$ in the free monoid $W$ on two letters $a,b$.

Impose $ri=1_O$, $ui=i$ and $ru=r$, writing composition right to left. Besides the listed arrows and identities there are just the arrows $ir:V\to V$. Indeed a path containing a return reduces by cancelling each section followed by a return, and words adjacent to a section or return reduce by the displayed laws. Equivalently these normal forms compose by concatenation and these reductions, whose overlapping reductions agree. The empty word is $1_V$.

### Domains and transport

Construct the domains by induction on type. At a relational type let $P_O,P_V$ be the products of the argument domains at the two objects. For nullary relations these products are singletons. At $O$ admit precisely the supported pairs
$$
x=(A,(B_i)_{i\in I}),\qquad A\subseteq P_O,\quad B_i\subseteq P_V.
$$
The group acts on tuples componentwise, on subsets by direct image, and on the indexed family by simultaneously moving indices and tuples. At $V$ admit every pair
$$
y=((C_u)_{u\in W},x),\qquad C_u\subseteq P_V,\quad x\in D_O,
$$
where $D_O$ is the domain just constructed at this type. The group acts on this pair by moving its entries, leaving word indices fixed. No support restriction is imposed at $V$.

The current rows are $A$ and $C_{1_V}$ respectively. Define
$$
s_i x=((B_i)_{u\in W},x),\qquad s_r y=x,\qquad
s_v y=((C_{uv})_{u\in W},x),
$$
where $uv$ denotes $u$ following $v$. Thus the word rows of $s_i x$ are constant. Transport along $ir$ is $s_i s_r$. These operations satisfy all the composition laws. In particular the row at $r$ of $y$ is $A$, and that at $ir$ is $B_i$ for its stored $x$. The pairs record exactly their complete outgoing tables.

### Closure and identity

The group action respects the entire interpretation, moving an arrow $i$ to $gi$ and fixing the other generators. Transport commutes with this simultaneous action. Current Boolean operations, quantification over the indicated whole domains, and evaluation are equivariant, since the group maps each domain bijectively onto itself.

For abstraction at $O$, compute the body at the identity on current arguments and at each $i$ on arbitrary arguments at $V$, transporting the parameters. The resulting pair is supported by the union of the finite supports of the parameters: any group element fixing these parameters preserves the identity row and carries the row at $i$ to the row at $gi$. This argument uses equivariance of evaluation, not a support assumption on the bound arguments at $V$. At $V$ the word rows of an abstraction are unrestricted; its stored pair is precisely the abstraction at $O$ with parameters transported by $r$. All further rows agree by the composition laws. The same row calculation applies to application, including partial application. Induction on terms therefore gives closure, equivariance and compatibility with transport, with the usual substitution and abstraction identities. In the induction constants can be treated as additional transported parameters.

At $O$ a singleton current predicate on an entity is supported by any support of that entity, taking empty section rows. At $V$ arbitrary singleton current predicates are available. Thus Leibniz identity separates whole tables at both objects. An equivalence valid under all assignments at all rows gives equality of the corresponding abstracts, as required for C.

### Gallin comprehension at $O$

For any $X$ at $O$ with current extension $A$, form $Y$ with current extension $A$ and every section row equal to
$$
B_i=\{z\in P_V:s_r z\in A\}.
$$
Here and below transport of tuples is componentwise. This family is supported by a support of $A$, since $r$ is fixed by the group. At $O$, membership is preserved and reflected along each section because $s_r s_i=1$. At $V$, membership in the transported relation is determined by the return image of the tuple. Word continuations leave that image unchanged, and returns and return-section composites preserve the same test. These exhaust the arrows. Hence both $Y$ and its pointwise negation are persistent. Only current coextension with $X$ was used. The construction works at every relational type, including the nullary case.

### Atoms and the counterexample at $V$

At $O$ the proposition algebra consists of a current bit and a supported subset of $I$. The latter algebra is atomless: a supported subset is a union of the open intervals of irrational cuts determined by a finite rational support, since its stabilizer acts transitively within each interval. Any nonempty such interval can be split by adding a rational to the support. Thus the only atom at $O$ is $d=(1,\varnothing)$.

At $V$ the proposition algebra is the product of the full powerset of $W$ and the proposition algebra at $O$. Its atoms are precisely the single-word supports with bottom stored pair, and the empty word-support with stored pair $d$. A single-word atom is true only at its designated word, where its residual is the identity-only atom. The atom storing $d$ is true only at the return $r$, where its residual is $d$. Finally $d$ itself is true only at $1_O$. Each of these atoms is therefore a self-atom. This verifies the universally quantified propositional premise at both objects, hence necessarily at $O$.

At $V$ take the proposition with word-support $\{a,b\}$ and bottom stored pair. Each of its true residuals is the identity-only atom, but the proposition splits into two nonzero parts. It is a self-atom and not an atom. Since every section reaches $V$, the necessary relational conclusion fails at $O$.
