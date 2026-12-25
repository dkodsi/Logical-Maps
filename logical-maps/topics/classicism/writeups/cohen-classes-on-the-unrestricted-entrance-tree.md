# Cofinite entrances, canonical arithmetic and absent continua

There are two models of C with no possible real number structure at any type and with nonrigid canonical arithmetic at $t$. In the first, every closed sentence of the interpreted signature is settled. In the second, every current distinction is necessary. The distinction between the constructions is whether an entrance has a compulsory return.

## Boolean tables

Use the finite-support version of the generic labelled classes construction, as in *Generic labelled classes with entrances to two disagreeing arithmetics*. We give the details needed for both models.

Work in the transitive collapse $M$ of a countable elementary substructure of a sufficiently large $H_\theta$, for instance with regular $\theta>\beth_{\omega+\omega}$. All domain constructions and supports below are ground constructions. Let $A$ be a countably infinite set of labels, acted on by its finite permutations. Conditions are partitions of finite subsets of $A$ with finitely many bits prescribed on pairs consisting of a block and a natural number. Extensions preserve all old equivalences, inequivalences and bit assignments. Let $B$ consist of the finitely supported elements of the ground regular-open completion. Fix a ground-generic ultrafilter $H$ on that completion.

A ground family of Boolean values supported as a set has its join in $B$. Genericity makes membership of this join in $H$ equivalent to membership of some summand. Every nonzero ground value belongs to some such generic. The generic determines a partition with infinitely many infinite classes and a real on each class, and these data determine the generic filter.

We use two locality facts. A value supported by a finite $F$ belongs to the complete algebra of the restriction to $F$, retaining the bits on its blocks. Indeed, restriction is a forcing projection: strengthenings lift by attaching private parts of blocks to their old intersections with $F$. If conditions for and against the value had compatible restrictions, enlarge their carriers to include $F$, lift a common strengthening, and permute one private carrier off the other fixing $F$. The resulting conditions amalgamate, a contradiction. Consequently the value is the join of the lifted restrictions of conditions for it. In particular an invariant value is zero or one.

Secondly, there is a label $a$ in a class missing $F$ whose real is not in $M[H|F]$. Such classes exist by density. On deciding the partition on $F\cup\{a\}$, the bits of the additional block constitute an independent Cohen factor over the restricted forcing.

## The two domain constructions

Individuals are singletons. At a relational type, write $D_s$ for the product of the already constructed argument domains at site $s$, allowing the empty product for propositions. A current table at $s$ is a ground function $D_s\to B$. Permutations act on tables by acting on the output and contravariantly on the arguments. All profiles below must have a common finite support for the entire raw profile, not merely a separate support at each coordinate.

**The unrestricted tree.** There is one site. A raw profile $P$ assigns a current table to every finite word on $\omega$. Identify profiles agreeing as tables on a ground prefix-closed tree containing the empty word and retaining cofinitely many immediate successors at every retained node. Call such a tree broad. Finite intersections are broad, and continuations at retained nodes are broad. In particular the residual classes $[P_i]$, where $P_i(v)=P(iv)$, are independent of the representative except at finitely many indices.

**The return construction.** There are sites $o$ and $s$. At $o$ take profiles
$$
 (U,(V_i)_{i\in\omega}),\qquad U:D_o\to B,\quad V_i:D_s\to B,
$$
modulo equality of $U$ and eventual equality of the sequence of whole tables. At $s$ take pairs $(V,x)$ consisting of a satellite table and a root entity of the same type. This is a recursion on types: the two argument products are available before constructing the root domain, and the root domain is available before constructing the satellite domain.

The return of $(V,x)$ is $x$. Entrance $i$ of a raw representative of $x$ gives $(V_i,x)$. Thus entrance followed by return restores the root entity exactly. The entrance sequence is well defined modulo finite disagreement. Further paths are obtained by repeating these rules, with no condition that returning and then entering restore a satellite entity. The corresponding individual maps are unique.

In both constructions every finitely supported current table is admitted: use a constant word profile in the first, and fill unused coordinates by top in the second. At the satellite use the root top entity as the unused return. In particular crisp singleton tables are available.

## Interpretation and logical closure

Current application at a full tuple reads the current table through $H$. In the ground calculate Boolean values using Boolean operations, literal equality of domain entities, and joins and meets over the entire respective ground domains for quantification. These rules are equivariant, so the union of the parameter supports supports their outputs, including the families used in quantification. Interpret all signature names by the sole individual or the coherent top relations.

Here are details of the intensional interpretation, also specifying partial application and abstraction. The current-table rule for application takes the slice at the operand's entity. For abstraction it takes the Boolean table of the body at all bound arguments. At a variable it takes its supplied current table. The same rules apply to logical operations, with equality testing the entities, not equality of their current extensions.

On the unrestricted tree perform each rule at every word on the residual classes of the supplied raw parameters. Changing representatives preserves the output tables on a common broad tree, simultaneously for all bound arguments. Concatenation shows that shifting the calculated output is calculating on the shifted parameters.

In the return construction calculate a root output by the current rule at $o$ and by the satellite current rule at every entrance on the lifted parameters. For a satellite output use the satellite current rule and give it as return the root output calculated on the returned parameters. These prescriptions are not a recursion around the sites: the rules for current tables use the interpretations of proper subterms, and the satellite return uses the just-defined root output. Changing root representatives affects at most finitely many entrance tables. Moreover, the lift of a calculated root output at entrance $i$ is the satellite calculation on the lifted parameters: its current table agrees by construction and its return agrees because every lifted parameter returns to the original one. This holds with the chosen representatives, hence modulo the prescribed finite exceptions for arbitrary representatives. Return commutes with interpretation exactly. This checks all composite paths as well.

Thus term induction gives substitution in both constructions. Table slicing and abstraction give beta, including for nonvariable operands, and eta at every coordinate. Literal identity has the required substitutivity and is also detected by the admitted singleton tables. The Boolean quantifier computations give the ordinary truth clauses at every ground generic. These are models of the underlying H. An H-provable biconditional therefore yields equal current Boolean values at every assignment at every site, since a nonzero difference would occur in some generic. Applying this at every residual assignment and bound tuple gives equality of the abstractions. This verifies Logical Equivalence and hence C.

In particular a box tests identity with the coherent top proposition. In the tree construction this requires Boolean one on a broad tree. At the return root it requires Boolean one currently and at cofinitely many entrances; at the satellite it requires Boolean one currently and identity of the return with root top.

## Excluding real number structures

The following argument works separately at every site of both constructions. Suppose that a real number structure exists at the chosen generic, and choose a finite common support $F$ of its parameters. Let $T_i(z)$ be the Boolean table for being the $i$th iterate of successor from zero, constructed recursively by crisp equality with zero and relational composition using Boolean joins. The table $\bigvee_i T_i$ has support $F$ and is admitted. Its current extension is the standard successor orbit, so induction in the proposed structure makes that orbit the whole number domain.

Every ground permutation fixing $F$ and preserving the actual labelled partition therefore fixes each number by uniqueness of the iterates, and each real code by extensionality of membership. Such permutations preserve current truth because they preserve $H$.

In fact every one of these entities has ground support $F$. Given a finite support $K$ enlarged by $F$, exchange each element of $K\setminus F$ with a distinct fresh classmate outside $K$. This finite permutation preserves the generic data and fixes the entity. Thus the moved support and $K$ both support it, and intersect in $F$. For finite supports their pointwise stabilizers generate the pointwise stabilizer of the intersection: transpositions outside the intersection are generated using a fresh label outside both supports as intermediary. This proves the assertion.

Writing $J$ for the current membership table, the membership trace of any real code $x$ is consequently read from the ground sequence
$$
 i\longmapsto\bigvee_z(T_i(z)\wedge J(z,x))
$$
whose entries are supported by $F$. By locality its trace belongs to $M[H|F]$. But for a fresh class as above, with bit values $b_{a,i}$, the admitted table
$$
 z\longmapsto\bigvee_i(T_i(z)\wedge b_{a,i})
$$
has precisely its fresh real as trace, by distinctness of the iterates. This contradicts fullness.

The argument applies at every generic, so the closed nonexistence sentences have Boolean value one at every site. Their profiles are top. Both analytical necessitisms thus hold with impossible antecedents, at every type and for every requested arity.

## The arithmetic omission

At each site the standard Frege numerals form an invariant ground set of entities, whose crisp current predicate is admitted. This predicate is inductive, and every inductive predicate contains each standard numeral. Hence these are exactly the current canonical numbers. The usual finite induction on the numeral definition, removing one instance at the successor step, shows that their current extensions count the corresponding finite cardinalities. There are infinitely many propositions at each site: already the separate label-bit Boolean values give infinitely many distinct current tables. Crisp predicates of finite sets of propositions therefore distinguish all the numerals at $t$. Zero is not a successor and successor is injective on the numbers at every generic and site. The closed $I_t^*$ consequently has top profile.

Each closed numeral in the tree construction has a constant word profile. In the return construction it lifts to the corresponding satellite numeral and returns to the root numeral. These facts follow directly from the parameter-free term rules.

Construct a tester $L$ on the numeral type. Give it the full current table. In the tree construction at the one-letter word $i$ omit precisely numeral $i$, and give it the full table at all longer words. In the return construction give its entrance table $i$ the same single omission at the satellite. These are ground profiles with empty support.

For every current numeral $m$, $\Box L\bar m$ holds: the only exceptional first entrance is $m$, which can be discarded. But at every first entrance the universal inclusion of the canonical numbers in $L$ has Boolean value zero, witnessed by numeral $i$ there. Hence
$$
 \forall x(\mathbb N_t x\to\Box Lx),\qquad
 \neg\Box\forall x(\mathbb N_t x\to Lx).
$$
This defeats inextensibility already at the evaluation site, and thus rigidity, despite $\Box I_t^*$.

## The distinguishing principles

In the unrestricted tree every interpreted closed sentence has a constant word profile with invariant Boolean value. By locality that value is zero or one. This proves No Contingency for the whole signature. Possibility of either substituted sentence in Modal Freedom therefore implies its current truth, and their conjunction is possible. Likewise possibility of a substituted sentence in Converse Witnessed Possibility gives current truth, with the denotations of the constants providing the existential witnesses. These arguments respect the stated purity and distinct-name restrictions. Distinctness itself is not necessary here: a proposition true only at the empty word differs from bottom but agrees with it after every first entrance.

At the return root, distinct entities have distinct lifts at every entrance, since their returns differ. The current inequality and all entrance inequalities thus have Boolean value one, proving Distinctness Necessary at every type. At the satellite two propositions with different current tables but the same return are distinct without being necessarily distinct. Accordingly the closed distinctness sentence at propositional type is true at the root but false at every entrance, refuting No Contingency there. The compulsory return protects the distinctions needed at the root without making the arithmetic omission uniform.
