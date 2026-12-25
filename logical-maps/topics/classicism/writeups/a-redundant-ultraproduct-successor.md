# Two ultrapower constructions separating arithmetic necessitism

## Arithmetic growth with surjective transport

We give two constructions in ZFC. In the first, a redundant successor preserves completeness of the relational orders at the evaluation point. In the second, closure under grafting makes the evaluation point agree with all its successors on sentences, including modal sentences.

We use the action interpretation of C of *Classicism*, Appendices D and E. An observation of a relation is its current extension at an arrow, on the entire tuple domain there. Equality of relations is agreement of all observations, and the relational order is inclusion at all observations. This applies also to propositions, using the singleton domain of empty tuples. A relation need not be determined by its current extension.

Recall two useful checks. Surjectivity on every type along every arrow gives necessary BF. To refute rigidity of the canonical numbers it suffices to have, at some observation, a tester which necessarily holds of each current number but fails of a later number. This refutes the inextensibility clause there. In particular, the tester need not separate numbers by a sentence of arithmetic.

We use the same elementary arithmetic observation in both constructions. At a point with arbitrary current extensions at every relational type and an infinite counting domain, the canonical Frege numbers are precisely the ordinary numeral iterates. Finite extensions and bijection graphs give their usual distinct cardinalities and successor computations. The ordinary numeral orbit itself is an admitted current extension, contains zero and is successor closed, so the defining induction excludes any further numbers. Thus the Peano infinity guard holds. This argument uses a current extension for the induction test, not an identification of coextensive entities.

## A redundant ultraproduct successor

Fix a nonprincipal ultrafilter $U$ on $\omega$. Let $C_i$ be classical full hierarchies on $\omega$, and let $K=\prod_U C_i$ in the many-sorted presentation with applications. All these objects have only identity arrows out of them.

Take an entrance $s$ into $K$, as in *Entrance to one nonstandard classical arithmetic*. Its individuals are those of $K$ and a relation there consists of an arbitrary current extension and a whole $K$ relation. Write $j$ for the projection. Adjoin a root $r$ seeing $s$, all the $C_i$, and $K$ via $s$. There are no other nonidentity arrows.

Root individuals are $\prod_i D_e(C_i)$, with coordinate maps to the classical objects and quotient map to $s$ and $K$. Recursively, a root relation is a triple

$$ (A,B,(F_i)_{i\in\omega}), $$

where $A$ is an arbitrary extension on root tuples, $B$ an arbitrary extension on $s$-tuples, and $F_i$ a relation in $C_i$ of the indicated type. Its projections are $F_i$ at $C_i$, $(B,[F_i]_U)$ at $s$, and $[F_i]_U$ at $K$. These prescriptions include nullary relations.

The projections compose as required, are onto at every type, and separate relations together with their current extensions. In particular, lifting an $s$ relation requires choosing representatives of its whole exit coordinate, not just of its current extension. For abstraction take the actual truth tables at $r$ and $s$ on arbitrary local arguments, and the classical abstractions on the coordinate parameters at $C_i$. Their ultraproduct is the required abstraction at $K$ by Łoś's theorem: the parameters there are the corresponding quotient parameters and modality at every terminal is trivial. This verifies the only constraint on the tables. Together with current application and ordinary local quantification this gives the term clauses, including abstraction in arbitrary parameter contexts. Constants can be assigned at the root and transported. Equality at the individual type is literal equality in the indicated domains; the individual maps here are projections and quotients, not inclusions.

The root order is exactly componentwise inclusion on $A,B$ and the $F_i$. Indeed inclusion on every classical coordinate implies inclusion on the ultraproduct coordinate. Consequently arbitrary external meets and joins exist at the root, by taking them separately on the displayed independent coordinates. This proves both completeness assertions there, without asserting completeness at $s$. All arrows are onto, proving the BF assertions. Every cone is a partial order of finite height. Taking a maximal observation satisfying a given truth proves Grz, and the same witness proves irrecoverability since the truth cannot be regained after becoming false.

### Rigidity of rigidity

We detail the lifting argument because the dependence of the exit coordinate matters here. A relation whose later extensions are exactly the direct images of its current extension along every subsequent arrow, at every observation, is rigid: direct inclusion gives persistence and the reverse inclusion gives the tester condition for inextensibility. At $s$ this criterion is also necessary. In fact persistence gives one inclusion; for the other, a tester can be full currently and omit just a specified tuple in $K$. Such a deletion exists in the ultraproduct, by taking coordinate singleton deletions.

Let a rigid relation at $s$ have current extension $B$ and exit $[F_i]_U$. Thus $jB$ is exactly the extension of $[F_i]_U$. If $B$ is empty use the everywhere empty lift. Otherwise choose representatives with all $F_i$ nonempty, changing them on a small set if necessary. At $r$ use the extension of all tuples $a$ satisfying

$$ a_s\in B,\qquad a_i\in F_i\quad\text{for every }i. $$

Here subscripts denote projections. Its image at $s$ is all of $B$: for a prescribed tuple in $B$ choose coordinate representatives of its exit tuple, modifying them on a small set to belong everywhere to $F_i$. These representatives and the prescribed $s$-tuple lift simultaneously, by the defining product and triple descriptions at each argument type. Its image at any single $C_i$ is all of $F_i$, since one coordinate of representatives can be changed freely without altering the quotient. Its image at $K$ is therefore $jB$. This gives a rigid lift.

For a prescribed nonempty relation at a single $C_i$, use full extensions at all other classical coordinates and at $s$, and the same construction. The empty relation lifts by bottom. At $K$ any relation lifts rigidly to $s$ by taking the inverse image of its extension, and then to $r$. These arguments include the empty tuple case. Rigid relations remain rigid under transport by the leading necessity in rigidity. The property of being rigid thus has exact direct images everywhere, proving necessary rigid rigidity.

### Arithmetic

The counting domain $e$ is infinite at every point. At $r,s,C_i$ the current-extension argument above applies, and at $K$ the guard follows by Łoś's theorem. But $d=[\bar i]_U$ is a $K$ number distinct from every ordinary numeral. At $s$ take the tester with full current extension and exit $\lambda x.\,x\ne d$. Every current number necessarily passes, while $d$ fails at the exit. Thus the guarded rigidity assertion fails at $r$.

## Stopping-tree ultrapowers

We now arrange agreement even on modal sentences. Again fix a nonprincipal $U$ on $\omega$. A stopping tree is a well-founded subtree of $\omega^{<\omega}$ containing the root, with each node either a leaf or having all natural-number children. Write $L(T)$ for its leaves. Give them the ultrafilter $U_T$ obtained recursively by taking the principal ultrafilter at a leaf and the $U$-sum of the child ultrafilters at an internal node.

Worlds are stopping trees, the evaluation point being the single leaf. Extensions graft a stopping tree $H_s$ at each leaf $s$ of $T$. The result is well-founded and its leaf ultrafilter is the $U_T$-sum of the $U_{H_s}$. Grafting is associative, with the single leaf as unit. Use one arrow for each extension.

### Domains and transport

Define ground domains $D$ by type recursion, starting with a singleton individual domain. At a relational type with ground tuple domain $E$, a raw table is any function

$$ f:\omega^{<\omega}\longrightarrow\mathcal P(E). $$

Identify two tables if for every stopping tree $T$ they agree as extensions on $U_T$-almost all its leaves. Take $D$ at this type to be the quotient. The current extension is the root entry. Write $f_s(u)=f(su)$ for a section, with juxtaposition denoting concatenation.

At $T$ use the domains $D^{L(T)}/U_T$ type by type, with current applications given almost everywhere. For a grafting as above transport a family of ground relations represented by tables $f^s$ to the family of ground classes of $(f^s)_u$ at the new leaves $su$. Individuals transport uniquely.

The key quotient check is that equivalent ground tables have equivalent sections at almost every leaf of any fixed stopping tree. Otherwise, on a large set of leaves choose trees witnessing inequivalence of the sections and graft them there, using trivial grafts elsewhere. The sum formula contradicts ground equivalence. This proves well-definedness, also for families, and the section identity proves composition. Every arrow is onto: separately at each old leaf splice representatives of the desired new classes into the disjoint subtrees rooted at the new stopping leaves. Fill the other entries arbitrarily. Conversely, inequivalent ground tables are distinguished by a stopping-tree observation and a choice of differing argument tuples on its leaves. For inequivalent families do this separately on a large set of old leaves and graft the witnesses. Hence transported applications separate literal identities at every type.

### The modal truth lemma

For every formula with parameters represented at $T$ by ground families, truth at $T$ is ground truth on almost all leaves, with the corresponding parameters. The parallel term assertion is that values are represented by the ground values on the leaves.

Here are the details of the simultaneous induction. Current application and equality have the asserted clauses by construction. Boolean operations and quantifiers have the usual ultraproduct proof, choosing witnesses leafwise from the entire ground domain. For necessity, if almost every leaf satisfies the ground necessity assertion then every grafting satisfies its matrix by induction and the sum formula. Conversely, if necessity fails on a large set of leaves, choose a witnessing ground tree at each such leaf and graft them simultaneously. Induction gives failure of the matrix at that extension.

For abstraction at the ground point, choose raw representatives of the parameters. At each finite sequence $s$ put into the table precisely the ground tuples satisfying the body with the parameter sections at $s$. At any stopping tree the induction hypothesis for the body makes this the required current extension on all local tuples. The section check above makes the class independent of representatives. At a general world use the family of these ground abstractions. Taking sections of the defining tables is exactly the same construction on the section parameters, so these values transport correctly along every grafting. This proves the abstraction clause and the term assertion, including higher arguments. Equivalently logical operators presented as constants are given by these same tables for their defining truth clauses. The separation already proved gives extensional identity of the resulting terms.

Interpret relational names by bottom and individual names by the unique individual. These interpretations are unchanged by sections. The truth lemma therefore gives agreement on every closed sentence of the signature at every world. This proves no contingency and, immediately, modal freedom for the indicated disjoint substitutions. Surjectivity gives necessary BF.

### Growth despite agreement

The ground proposition domain is infinite: for example the tables true just at a specified length are distinguished by the corresponding constant-depth trees. Every ground current extension is available by assigning the root entry freely. Thus ground arithmetic at $t$ is standard and satisfies the guard. The truth lemma makes the guard necessary.

Use a ground tester on numbers whose root entry is full and whose entry at each nonempty sequence beginning with $i$ excludes exactly the ground numeral $\bar i$. Pure numeral terms transport to their constant families by the term lemma. For any fixed ordinary numeral $\bar m$, every nontrivial stopping tree gives measure zero to leaves beginning with $m$. Hence every ground number necessarily passes the tester. At the tree of depth one, however, the family $i\mapsto\bar i$ represents a number by the truth lemma and fails the tester by construction. This is failure of inextensibility already at the evaluation point. Agreement on all closed sentences therefore does not entail rigidity of the canonical number property.
