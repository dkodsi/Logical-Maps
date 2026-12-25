# A Barcan entrance with maximal possibilities

There is a single model of C satisfying Barcan at $t$, both the pure and the signature Distinctness schemas, and strengthened Possibility Maximalism, but failing Barcan at $et$.

The idea is to replicate counterexamples to a proposition-property test at fresh entrance arrows. This gives Barcan at $t$ even when a particular composite arrow does not transport every proposition onto its target. A separate branch imposes a symmetry restriction at higher types.

## 1. A supply of targets

We use the action semantics of *Classicism*, §3.4, Definition 3.19 and the satisfaction clauses following it. We first describe the small category of targets needed in the construction, including the realization property that matters here.

Take witnessed complete consistent C theories in countable parameter languages, with parameters available at every type. Here consistency and completion are local: theorems of C are included, but necessitation is not applied to hypotheses. Use a fixed countable stock, renaming parameters as necessary. Every consistent finite condition has such an extension, by the ordinary Henkin construction: successively decide sentences and add fresh witnesses to existential sentences accepted in the construction. The same construction works over a countable consistent set after reserving a fresh parameter stock.

At a theory $V$, take the domains of closed terms modulo the identities belonging to $V$. Interpret pure terms under assignments by substitution of representatives. Identity substitution makes this independent of representatives. Truth of a proposition is membership of a representative in $V$; the witness property gives the ordinary quantifier clauses.

Take as arrows all families of maps preserving the values of pure terms under assignments. These include identities and are closed under composition. Preservation concerns denotations, not truth at the current point. All the structures and arrows form sets.

For clarity, the modal separation argument for this presentation is as follows. If $\Box B$ is absent from $V$, the set

$$\{D:\Box D\in V\}\cup\{\neg B\}$$

is consistent, by normality of necessity and finite conjunction. Extend it to a witnessed theory $W$, retaining the old parameter names before renaming. Sending each old term to its class in $W$ is well defined by necessity of identity, and preserves pure term evaluation by substitution. Thus there is an arrow witnessing failure of $B$. Conversely, if $\Box B$ belongs to $V$, every arrow preserves the denotation of this necessity, which is top, so $B$ holds at its target under the transported assignment.

Consequently these structures have the action-model presentation by profiles. For a relational entity record its extension at every outgoing arrow, using **all** argument tuples of the target. This representation is faithful: for propositions use the C equivalence of identity with necessary biconditional; for operation types use Modalized Functionality, iterating down the output type. In detail, failure of identity of operations yields a successor and an argument there at which the outputs differ; continue with those outputs and compose the arrows. The resulting complete tuple distinguishes the profiles. Transport of profiles is precomposition, by functoriality. Application and abstraction have their usual profile clauses by term evaluation and beta conversion. This also establishes closure under the pure terms, including quantifiers, with the stipulated identities of abstractions.

Write $\mathcal K$ for this action category. In particular every consistent pure existential sentence has witnesses at some object of $\mathcal K$. No fullness assumption about its domains is being made.

## 2. The entrance and its domains

Adjoin a disjoint target $M$ with just its identity arrow, four individuals, and the full one-world relational hierarchy. Fix an individual $a$ there and let $G$ be the permutation group of the other three individuals, acting on every type by the induced action. Pure term evaluation commutes with this action, by induction on terms; in the quantifier step the permutations are bijections of the entire quantified domain.

Introduce a formal parameter list consisting of an individual $i$, a parameter $z_c$ of the appropriate type for each $c\in\Sigma$, and countably many further proposition parameters $b_0,b_1,\ldots$. These are indexing devices, not additions to the signature whose schemas are being considered.

Adjoin an entrance $r$ with only its identity as an incoming arrow. For each $V\in\mathcal K$ and each assignment $\rho$ of the whole list at $V$, freely adjoin a generating arrow

$$d_{V,\rho}:r\longrightarrow V.$$

Thus the arrows into this component are the pairs consisting of such a generator and an arrow $u$ out of its target, written $u d_{V,\rho}$. Composition on the left is composition in $\mathcal K$. In particular a direct generator is not identified with a composite having the same destination. Add one arrow $m:r\to M$.

There is one individual at $r$. It goes to $\rho(i)$ under $d_{V,\rho}$, to its further transport under composites, and to $a$ under $m$.

Define the relational domains at $r$ by induction on types. At type $\tau=\bar\sigma t$ admit exactly the profiles specified by the following three independent data:

1. An arbitrary current extension on the argument tuples at $r$.
2. A table of values at the direct generators given by a **single** pure term $T$ of type $\tau$ in finitely many parameters from the indexing list: the value at $d_{V,\rho}$ is $T^V[\rho]$. At $u d_{V,\rho}$ the value is its transport under $u$.
3. An arbitrary $G$-fixed entity of type $\tau$ at $M$, as the value at $m$.

Only the resulting profiles are entities; different terms giving the same table do not produce different entities. The extension at a nonidentity arrow is the current extension of the indicated target value. Faithfulness of the target profiles and the availability of all continuations show that equality of complete profiles is exactly equality of the three data, with tables compared pointwise.

Interpret each $c\in\Sigma$ by the table $z_c$, with empty current extension and top value at $M$. This specifies a single interpretation of the entire signature.

## 3. Closure

Transport is coherent by construction. For any term evaluated at $r$, choose table representatives for its finitely many relational parameters and constants, and use $i$ for its individual parameters. Capture-avoiding substitution in the term gives one pure term representing its entire direct-generator table. At a composite arrow, pure term preservation in $\mathcal K$ gives precisely the prescribed further transport.

At $M$ all the transported parameters are fixed by $G$, so their term value is fixed as well. At the identity of $r$ no extension is excluded. These observations give closure under application, abstraction and the logical operations. In particular, for abstraction the extension at a generator is calculated with arbitrary new arguments from that target, not just transported arguments; for quantification the bound variables range over the whole local domain. Only the free parameters have been substituted in the table representative.

The profile clauses therefore give the action semantics of C. The abstraction identifications required by H hold pointwise, at the current extension and at every target extension. Literal identity is profile identity, not current coextension; the unrestricted current tests also separate any two distinct entrance entities. The added arrows change no outgoing arrows or domains at the old objects.

## 4. Barcan at propositions

Fix any entrance entity $X$ of type $tt$. Suppose $\Box\forall p\,Xp$ fails. We show that $\forall p\,\Box Xp$ fails.

At the identity this is immediate. At $m$ it follows because both propositions of the one-world target are transported from $r$: both are $G$-fixed and the other two profile components are independent.

Otherwise the failure occurs at $u d_{V,\rho}$, with destination $W$, witnessed by some $q\in D_t(W)$. Choose a table representative $T$ for $X$. Its transported value there is

$$T^W[u\rho],$$

where $u\rho$ denotes componentwise transport. Choose $b_j$ not occurring in $T$, and change $u\rho$ at this one coordinate to $q$, obtaining $\rho'$. At the direct generator $d_{W,\rho'}$ the transported property is unchanged. But an entrance proposition with table $b_j$ now transports to $q$. Such a proposition is admitted, with arbitrary current truth value and, for example, bottom value at $M$.

Thus some entrance proposition fails the property at an accessible arrow. This proves Barcan at $t$ for every admitted test $X$, without asserting surjectivity of proposition transport along the composites.

## 5. Failure at a relational type

At $M$ an entrance entity of type $et$ must transport to a subset invariant under all permutations fixing $a$. Such a subset has size $0,1,3$ or $4$.

Take an entrance property $Y$ of entities of type $et$ with universal current extension, constant-top table, and value at $M$ the property of not having exactly two members. The latter is $G$-fixed, so this is an admitted test. Every entrance predicate necessarily passes it. At $m$, however, a two-element subset is available to the new quantifier and fails it. Hence

$$\forall Z^{et}\,\Box YZ\quad\text{but}\quad\neg\Box\forall Z^{et}\,YZ.$$

This refutes Barcan at $et$ and therefore relational Barcan.

## 6. The schemas

If a closed signature identity $A=B$ is not a theorem of $C(\Sigma)$, replace its distinct nonlogical constants by distinct matching variables. The existential closure of the resulting inequality is C-consistent, since otherwise universal generalization and instantiation would give the original theorem. Take witnesses in an object $V$ of $\mathcal K$ and assign them to the corresponding $z_c$ coordinates. At the resulting direct generator the transported denotations differ. They therefore differed already at $r$. This proves the signature schema simultaneously for all its instances, and in particular the pure schema.

Finally consider an instance of strengthened Possibility Maximalism. For the empty tuple, realize its consistent pure sentence at an object of $\mathcal K$. For one individual variable, realize the consistent condition with a witness there and assign that witness to $i$. In either case the direct generator gives the required possibility. For two or more displayed variables the pairwise-distinct antecedent is false at the singleton entrance. This covers the entire schema, including formulas omitting some displayed variables.

All three separations thus hold at the same entrance with the same domains and interpretation.
