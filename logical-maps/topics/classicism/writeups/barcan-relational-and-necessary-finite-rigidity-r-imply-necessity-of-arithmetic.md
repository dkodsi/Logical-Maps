# Barcan, finite universal properties, and the Peano guard

The useful intermediate result concerns **current** finiteness. There is no need to transport a finite enumeration through a box, or to suppose that current coextension of two properties makes them identical.

Write $U_\rho=\lambda x^\rho.\top$. For a fixed arithmetic type $\sigma$, write $\nu$ for the type of its Frege cardinalities, namely $(\sigma t)t$. Both $t$ and $\nu$ are relational types, even when $\sigma=e$.

## The finite-domain consequence

At a type $\rho$ satisfying Barcan, the universal property is inextensible. Indeed, its upper-bound test, for an arbitrary property $X$ of arguments of type $\rho$, reduces to
$$
 (\forall x^\rho.\Box Xx)\ \longrightarrow\ \Box\forall x^\rho.Xx.
$$
Here the conclusion is precisely $U_\rho\le X$, and restriction of the antecedent to current members of $U_\rho$ imposes no condition. This is the Barcan instance itself. The universal property also satisfies persistence, since every application of it is identically true. Thus it is rigid as well. This calculation uses the universal property, not an arbitrary currently universal property.

Consequently either of the following combinations gives current finiteness of $U_t$ and $U_\nu$:

* relational Barcan and necessary finite rigidity;
* relational Barcan and necessary finite inextensibility.

For the second premise in either combination, use factivity to obtain the current universal assertion and then instantiate it. No necessitation of Barcan is involved.

We prove that these two current finiteness assertions, together with Barcan at $\nu$, preclude $\Diamond I^*_\sigma$, where $I^*_\sigma$ is the unmodalized Peano guard.

## Selecting a minimal possibility

Use the Boolean order on propositions, $a\le b$ iff $\Box(a\to b)$. Its zero is $\bot$, and being nonzero is possibility. In particular, this is not the order of implication at the current evaluation.

Suppose $\Diamond I^*_\sigma$. Consider the current property
$$
 B=\lambda q^t.\Diamond q\land(q\le I^*_\sigma).
$$
It is inhabited, by $I^*_\sigma$ itself. Since $U_t$ is finite, $B$ has a minimal member $p$ in the Boolean order. In detail, subproperties of a finite property are finite, and a nonempty finite property in a partial order has a minimal member: on adjoining one member, retain a previously minimal member unless the new member is strictly below it, in which case use the new member. Both statements are finite-induction arguments using the indicated properties as parameters.

We have $\Diamond p$ and $p\le I^*_\sigma$. Moreover, for every proposition $q$,
$$
 p\le q\quad\text{or}\quad p\le\neg q.
$$
For if $p\land q$ is possible, it belongs to $B$ and lies below $p$, so minimality gives $p\le q$. Otherwise $p\le\neg q$. The alternatives are exclusive because $p$ is possible. In particular the choice of $p$ gives a Boolean two-valued test on **all current propositions**, not just on the finitely many subformulas of the arithmetic sentence.

## Reading quantified assertions at the minimal possibility

For a formula $C$ with any displayed parameters put
$$
 [C]_p:=\Box(p\to C).
$$
This is an abbreviation in the language. The preceding calculation shows that the test commutes with negation; the Boolean order gives commutation with conjunction, and hence with the other truth functions.

At a type $\rho$ satisfying Barcan we also have
$$
 [\forall x^\rho.C]_p\quad\longleftrightarrow\quad
 \forall x^\rho.[C]_p,
$$
where $x$ is fresh for $p$. The forward implication is necessary universal instantiation. For the reverse implication apply Barcan to $\lambda x.(p\to C)$, and use the logical equivalence between $\forall x.(p\to C)$ and $p\to\forall x.C$. Commutation with existential quantification follows by negation. This calculation is important: it provides current witnesses to existential assertions read at $p$, without assuming an external domain of possible witnesses.

In particular put
$$
 E(x,y)=[x=y]_p\qquad(x,y:\nu).
$$
This is a current equivalence relation, by the necessary equality laws. It need not be current identity. Every predicate read by the test respects $E$ in its number arguments: apply the boxed substitutivity law under $p$. In the same way every number-valued term respects $E$. All these tests are admitted relations, obtained by abstraction with parameter $p$.

## The finite obstruction

Write $N$ for the Frege number predicate, $0$ for zero and $s$ for successor, at the fixed arithmetic type. The number predicate contains zero and is closed under successor, by its inductive definition. These are logical consequences of the definitions, so the corresponding assertions hold under the test at $p$. The remaining two assertions are supplied by $p\le I^*_\sigma$: zero is not a successor and successor is injective on numbers.

For clarity, the resulting current data are the property
$$
 D=\lambda x^\nu.[Nx]_p,
$$
the equivalence relation $E$ on it, the distinguished member $0$, and the successor graph
$$
 G=\lambda x^\nu y^\nu.[sx=y]_p.
$$
If successor is written by its defining graph instead, use that graph inside the same test. By the preceding quantifier calculation at $\nu$, the graph is total on $D$, single-valued modulo $E$, and invariant under $E$ in both arguments. It is injective modulo $E$, and its range misses the entire $E$-class of zero. In deriving these assertions one need not commute the test with the quantifiers *inside* the definitions of cardinality, numberhood or successor. These definitions can simply be retained as formulas in the tests. The only quantifiers that have to be brought outside are the displayed number-type quantifiers of the elementary successor assertions.

Here is an internal finite-set argument spelling out the quotient step. Since $D$ is a subproperty of $U_\nu$, it is finite. Every equivalence relation on a finite property admits a finite transversal. Induct on the finite property, restricting the equivalence relation at the induction step. On adjoining a member, keep the old transversal if the new member is equivalent to one of its members, and otherwise adjoin the new member. The result meets each class in exactly one member. This only requires property formation, finite induction and existential introduction; it is not an application of a choice schema.

Let $T$ be such a transversal for $D$. Restrict $G$ to $T$ in both coordinates. Totality modulo $E$ and invariance give totality on $T$; uniqueness of representatives gives ordinary current single-valuedness and injectivity there. The representative of zero has no predecessor. This contradicts the finite pigeonhole theorem. In its relational form that theorem follows by finite induction: delete one domain member and its unique image from the codomain of an injection, and use the induction hypothesis on the remaining equally sized finite properties. Equivalently, a total injective endorelation on a finite property is surjective. No representing operation for this endorelation is needed.

This contradiction proves $\neg\Diamond I^*_\sigma$. All uses of finiteness above are finite-induction arguments on admitted properties. In particular the argument does not replace internal Frege finiteness by external standard finiteness, even in the selection of $p$ or of the transversal.

## Arithmetic and scope

The arithmetic guard is $I_\sigma=\Diamond I^*_\sigma$. The modal laws of C give
$$
 \neg\Diamond I^*_\sigma\ \longrightarrow\ \Box\neg\Diamond I^*_\sigma,
$$
by positive introspection of the equivalent necessity $\Box\neg I^*_\sigma$. Thus $\Box\neg I_\sigma$. For every arithmetical sentence $A$ at $\sigma$, both $\Box(I_\sigma\to A)$ and $\Box(I_\sigma\to\neg A)$ follow, in particular their required disjunction.

The argument applies separately to every type $\sigma$. It uses Barcan at $t$ and $\nu$ for the universal-property calculation and at $\nu$ for the quantified test. There is no use of Barcan at $e$, of a nonlogical constant, or of a uniform quantifier over types. Unrestricted Barcan therefore yields the same result with necessary finite rigidity by restriction to its relational instances.
