# Cohen classes on priority profiles

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

**Claim.** In ZFC there is a model of C satisfying Second-Order Analytic Necessitism and necessary Finite Weak Inextensibility, with infinitely many propositions. Both Analytic Necessitisms hold because **no real number structure is possible at any type**. The construction combines the map's generic labelled classes with priority profiles. Countable supports let a tester omit a sequence of different values. Conditions decide a countable partition at a time, so a new class can still avoid the entire support of a proposed continuum.

## Labels and Boolean values

As in *Generic labelled classes and a successor with new Frege numbers*, work in a countable transitive collapse $M$ of a countable elementary substructure of $H_\theta$ for sufficiently large regular $\theta$. One can take $\theta>\beth_{\omega+\omega}$. The ground constructions use finite type recursion, sets of words, completions, countable sequences and permutations, all available there. All sizes and supports in the construction are ground sizes and supports. The natural numbers are standard.

In the ground let $A=\omega_1^M$ and let $G$ be its full permutation group. A condition consists of a partition of a **countable** subset of $A$, with bits assigned to **finitely many** pairs (block, natural number). Stronger conditions extend the carrier, preserve all equivalences and inequivalences on the old carrier, and extend the assigned bits. Read this also as a two-step description. First choose a countable partial partition, then prescribe finitely many bits of reals indexed by the resulting classes. A generic filter gives a total labelled partition. Conditions deciding any prescribed countable carrier are dense, as are conditions assigning any particular bit to a given label's class. Two conditions agreeing with the resulting data are compatible by taking the restriction of the partition to their combined ground carriers, decided by a condition in the filter. Thus the data determine the filter.

Let $B$ be the Boolean values in the ground regular-open completion fixed by the pointwise stabilizer of some countable set. Write $H$ for a ground-generic ultrafilter on the completion. Joins of ground families supported as sets are supported, and a ground join is in $H$ just when some term is in $H$, by genericity. Nonzero values occur in some generic, since the ground is externally countable. We will use all generics to check the logic.

For any countable ground $F$ the partition on $F$ is decided in the ground below a condition. Restriction to $F$ keeps the bits on classes meeting $F$. This is a forcing projection, since any strengthening of the restriction can be lifted by attaching the private blocks to their old intersections and leaving disjoint blocks separate. Equivalently, after deciding the partition on $F$, its restricted generic consists of Cohen bits on its blocks.

A Boolean value supported by $F$ belongs to this restricted complete algebra. Indeed if a condition for it and a condition against it have compatible restrictions, enlarge their carriers to include $F$, lifting a common stronger restriction. Permute the private labels of one off those of the other while fixing $F$. They can now be amalgamated by identifying blocks only as required through $F$, a contradiction. Thus the join of the lifted restrictions of conditions for the value equals the value. The argument uses the full group, which can move a countable carrier. In particular a ground sequence of Boolean values supported coordinatewise by the same $F$ reads as a real in $M[H|F]$.

There is a class missing $F$, by density of extending a partition containing $F$ with a fresh block. If $a$ belongs to such a class, its real is outside $M[H|F]$. Restrict to $F\cup\{a\}$ below the decision of its partition. The finite bit conditions on the extra block give an independent Cohen factor.

## Typed domains and semantics

Use one individual. Inductively let $D$ be the product of the previously constructed argument domains of a relational type, including the singleton empty product. A profile $P$ in $M$ assigns to each finite word $w$ a ground function $D\to B$. Require a common countable support of the entire profile for the action
$$
 (gP)(w)(z)=g(P(w)(g^{-1}z)).
$$
Words have letters $H_{i,n}$ and $R_i$ of priority $i$, for natural $i,n$. For $P_w(v)=P(wv)$ require at every residual $Q=P_w$ the following identities.
* Above a finite cutoff every single letter fixes $Q$.
* $Q_{H_{i,n}R_i}=Q$.
* After $H_{i,n}$ every letter of priority greater than $i$ fixes the resulting residual.

Identify profiles agreeing as whole functions on a ground broad tree, a prefix-closed tree containing the empty word and retaining at each node every return and cofinitely many entrances of each priority. Take the classes as domain. Agreement trees intersect finitely and have broad continuations at retained nodes. The action descends and the return $R_i$ is well-defined on classes. The entrance sequence at fixed $i$ is independent of representatives up to a finite set. Every supported ground table has a constant-in-word profile. This includes crisp singleton tables and every supported raw Boolean predicate used below.

Current application at a full tuple reads the value at the empty word through $H$. In the ground compute current truth values by Boolean operations, crisp equality of classes, and joins and meets over the whole ground quantified domains. At all words compute term tables by the priority rule. For a raw parameter tuple $a$ at $w$ use its shifted classes $[a_w]$. At those classes application takes the current slice at the operand's class, and abstraction gives the current Boolean table of the body at **all** bound arguments. At a variable this returns its supplied profile. Use the unique individual and top relations for the signature.

Here are details checking this combination. All current rules are equivariant, so the finite union of the parameter supports suffices even for quantification. Each output is supported and the Boolean joins exist as just explained. At any word the maximum of the residual cutoffs works for a rule on the shifted classes, and the two entrance identities hold coordinatewise. Changing representatives gives identical classes on a common broad tree, hence equality of the rule's output there for all bound arguments simultaneously. The representative calculated from $a$ and shifted by $w$ is the representative calculated from $a_w$, by concatenation. This proves substitution by term induction and gives beta and eta by table evaluation, including beta with a nonvariable argument. Ground-genericity computes the ordinary truth clauses, including the two directions for quantification. Identity tests literal class equality and can also be tested by singleton tables.

These clauses give H, the underlying higher-order logic, at every generic. An H-provable biconditional therefore gives identical Boolean values at every current assignment, since any nonzero difference would occur in some generic. This applies at every shifted assignment and every bound tuple. Thus the abstractions are identical, giving Logical Equivalence and C. In particular a box tests equality with the top profile. It requires the ground Boolean value **one** on a broad tree. Any pure closed formula has a constant-in-word profile and a permutation-invariant Boolean value. That value is zero or one by locality with empty support. Consequently every true pure closed sentence is necessary.

## The omission test

The standard numerals at any tuple type form a supported ground set of entities, so its crisp predicate is admitted and inductive. Conversely each numeral belongs to every inductive extension. Their current extensions count the usual finite sets, by induction removing one tuple at a time. In particular internal and external finiteness agree. There are infinitely many distinct propositions, for instance the separate stacks described below with the exceptional output false at each different priority.

Suppose $F$ has infinite current extension. In the ground,
$$
 E=\{z:F(\epsilon)(z)\ne 0\}
$$
is infinite. Choose $j$ above the cutoff of $F$. In the ground choose $b_n\in E$ so that $[a_{H_{j,n}}]=b_n$ only finitely often for each fixed raw tuple $a$. Indeed, if the return at $j$ on $E$ has infinite image, use pairwise distinct returns, since any hit returns to $[a]$. Otherwise take an infinite fibre, a representative $u$ of its common return, and choose $b_n$ there different from $[u_{H_{j,n}}]$. Any hit requires $[a]=[u]$, and the two entrance sequences then agree eventually. All $b_n$ together have a countable support, by taking the union of their ground supports.

Use the priority tester. It is a stack with full crisp output at the base of cutoff $j$ and at an absorbing state. Letters above the current cutoff do nothing. Other entrances push a frame of their own priority as cutoff, with full output except when pushed directly from the base at priority $j$, when the output omits just $b_n$. An effective return pops a frame of matching priority, going to the absorbing state if no matching frame is on top. The absorbing state never changes. The three word laws hold by push and pop. For any fixed raw tuple at every retained base node $w$ prune precisely the exceptional entrances for the then current tuple $a_w$. This defines a ground broad tree. While an omission frame is exposed the tuple is unchanged from its allowed entrance, since higher priorities stutter there and matched excursions restore the raw tuple. Thus this tester necessarily accepts each current tuple. Nevertheless on **every** $H_{j,n}$ directly from the base, $F$ has the original nonzero Boolean value at $b_n$, where the tester has value zero. The universal inclusion lacks Boolean value one there, so cannot be necessary. Nonzero suffices even when that bit is false at the chosen generic. This proves Finite Weak Inextensibility and, by the closed-sentence observation, its necessity.

## No real number structure

Suppose there is one at a fixed type. Take a common countable ground support $F$ of its five parameters. Form Boolean tables $T_i(z)$ for being the $i$th successor of zero by the ordinary finite recursion starting with crisp identity at zero and using Boolean joins for the next step. Their countable join has support $F$ and a constant-in-word name, hence the actual standard orbit is an admitted inductive property. Therefore the Peano laws make this exactly the number domain. Any ground permutation fixing $F$ and preserving the generic labelled partition fixes each of those numbers by uniqueness and then each real code by extensionality.

In fact each such entity $x$ has $F$ as a support in the ground. Take a countable ground support $K$ of $x$ enlarged by $F$. Densely, first decide the partition on $K$, then add distinct fresh twins for all elements of $K\setminus F$ in their respective classes. Thus there is a **ground permutation** swapping those elements with their twins, fixing $F$ and preserving the entire actual labelled partition. It fixes $x$, so the moved support $K'$ supports $x$ as well, and $K\cap K'=F$.

For clarity, the two pointwise stabilizers generate the stabilizer of $F$. For $g$ fixing $F$, first move $g(K\setminus F)$ away from $K'\setminus F$ by a permutation fixing $K$, using the uncountable reserve. Write $g'$ for the adjusted permutation. Its restriction to $K$ extends to a permutation fixing $K'$ because source and target outside $F$ avoid $K'$ and are countable. The remaining factor fixes $K$. This proves the support assertion without assuming a least countable support.

For each real code $x$ the Boolean sequence
$$
 i\longmapsto\bigvee_z(T_i(z)\wedge J(z,x))
$$
uses only support $F$, where $J$ is the current Boolean membership table. Its actual trace belongs to $M[H|F]$. Choose a label $a$ in a class missing $F$ and write $b_{a,i}$ for the bit values of its real. The table $z\mapsto\bigvee_i(T_i(z)\wedge b_{a,i})$ is supported by $F\cup\{a\}$. It supplies a property of the numbers whose trace is exactly the fresh real, using distinctness of the finite iterates. No code has this trace, contradicting fullness.

The exclusion holds at every type. Its closed sentence is necessary by the semantics above, so even the antecedents of the two analytical principles fail. This leaves the infinite propositional domain intact.

## A countable family without a join

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Work in $M$. Partition $\mathbb N$ into the infinite sets $B_k$ on which the exponent of two in $n+1$ is $k$. For a ground $C\subseteq\mathbb N$ form a cutoff-zero stack, initially empty. Positive priorities stutter. While live, $H_{0,n}$ pushes $n$ and $R_0$ pops, with a return at the empty stack causing permanent death. Let $P_C$ have Boolean value one exactly at live stacks with a single entry in $C$, and zero elsewhere. Matching pairs restore the state and higher priorities stutter, so these are ground profiles with empty label support.

The $x_k=[P_{B_k}]$ are distinct since different blocks give infinitely many disagreements on first entrances of priority zero. The crisp property of these $x_k$ and the crisp graph pairing each $x_k$ with the $k$th Frege numeral at $t$ are constant-in-word ground tables with empty support. The numerals are invariant and count current finite extensions as above. The crisp predicates of the first $k$ members distinguish their sizes. Hence the graph witnesses countability relative to $t$.

Take any upper bound $z=[Z]$. For each $k$, the boxed comparison $x_k\le z$ requires $P_{B_k}(w)\le Z(w)$ in the Boolean algebra throughout some ground broad tree. Thus $Z(H_{0,n})=1$ for cofinitely many $n\in B_k$. This is literal Boolean one, so in $M$ take the least such $n_k$ and put $D=\{n_k:k\in\mathbb N\}$. The construction uses only $Z$ and the blocks, with no sequence of witnessing trees.

The ground profile $Q=Z\land\neg P_D$ retains the support of $Z$ and satisfies the priority laws by pointwise combination. For fixed $k$ delete $H_{0,n_k}$ at every node and intersect the resulting broad tree with a witness for $x_k\le z$. The two stack tests $P_{B_k}$ and $P_D$ cannot both be one there, since their common entry would have to be $n_k$. Thus $x_k\le[Q]$ for each $k$ separately. Yet $[Q]\le z$ is strict, since $Z$ is one and $Q$ zero at infinitely many distinct first entrances $H_{0,n_k}$. No broad tree omits them all. This rules out a least upper bound and refutes [[countable-boolean-completeness-t]] at the empty word for every ground-generic $H$.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
