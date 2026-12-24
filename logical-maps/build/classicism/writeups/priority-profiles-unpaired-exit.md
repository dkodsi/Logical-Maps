# Priority profiles with an exit to paired and unpaired individuals

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

**Claim.** In ZFC there is a model of C satisfying Finite Weak Inextensibility and necessary Finite Weak Rigidity in which necessary Finite Inextensibility fails.

## A priority root with an arbitrary exit model

Here is the part of [[priority-profiles-graded-exit]] that works with either exit used here or in [[priority-profiles-symmetric-exit]]. Let $K$ be a direct interpretation of C in the same relational types with the designated nonlogical constants, with relational constants interpreted by top and all individual constants by one fixed $s$. Use one individual at the new root and project it to $s$.

At each relational type $\tau=\bar\sigma t$, let $D$ be the product of the already constructed root argument domains, a singleton for the empty tuple. Take all pairs $([P],u)$, with $u$ a whole $K$-entity of type $\tau$, and $P$ a priority profile on $D$. The current extension is $P(\epsilon)$. For clarity, the profile gives a subset of $D$ at every finite word in entrances $H_{i,n}$ and returns $R_i$, of priority $i$, with natural indices. Write $P_w(v)=P(wv)$. Every residual $Q=P_w$ has a finite cutoff above which letters fix it exactly, and satisfies
$$
Q_{H_{i,n}R_i}=Q,\qquad Q_{H_{i,n}l}=Q_{H_{i,n}}\quad
  (\text{priority of }l>i).
$$
Two profiles agree as classes if they agree on a prefix-closed tree containing the empty word and retaining, at every node, all returns and for each $i$ all but finitely many $H_{i,n}$. Call such trees broad. The coordinate $u$ stays fixed throughout priority shifts. Equality tests both coordinates.

In the root coordinate of a term, use the supplied representatives for variables, the ordinary current logical tests including identity of pairs and quantification over whole root domains, and the following application and abstraction rules. At word $w$, shift the raw parameters by $w$ and take their classes with the extra coordinates included. At that assignment, application takes the current extension of the operator sliced at the denotation of the operand. Abstraction takes the current extension of the body for each bound argument in the whole root domain. In the extra coordinate use the denotation of the same term in $K$ under the projected assignment. In particular the bound argument there ranges over the whole $K$-domain, even if projection is not onto. Nonlogical names at the root are the individual or top.

These rules work because any current function of the shifted parameter classes into subsets of $D$ gives a profile. At each residual take the maximum of the finitely many parameter cutoffs and use the two entrance identities componentwise. A finite intersection of broad trees is broad, and at each retained word the tree of continuations is broad. Thus changing representatives leaves all parameter classes unchanged at every retained word of a common tree, simultaneously for every bound argument. All current extensions occur by constant profiles with an arbitrary extra coordinate, so singleton tests distinguish all classes. Raw denotations commute with shifts by concatenation, giving substitution under binders. The application and abstraction clauses give β and η at each word. The extra coordinate satisfies the same substitution and conversion laws by its own interpretation. This gives H. An H-equivalence holds at every shifted assignment, including all bound arguments, so the abstracts have identical profiles. They also have equal exit coordinates by C in $K$. This proves Logical Equivalence.

**Transfer of boxes.** For a closed instance $A$, the priority profile is constant because there are no free parameters. Since $\Box A$ means $A=\top$, we have
$$
 \text{root}\models\Box A
 \quad\Longleftrightarrow\quad
 (\text{root}\models A)\ \land\ (K\models\Box A).
$$
The second test requires equality of the entire exit denotation with its own top. A false instance in $K$ thus defeats the box at the root.

**Local finiteness.** The standard numeral denotations form an available inductive extension by current fullness and are in every inductive extension. Zero and successor count the current tuples by deleting one tuple at a time. Hence Frege finiteness agrees with external finiteness here.

Let $U=P(\epsilon)$ be infinite. Choose $j$ above the initial cutoff, so every $P_{H_{j,n}}=P$. The return $R_j$ acts on tuple classes because it is mandatory. Choose $b_n\in U$ such that for each fixed raw tuple $a$ the shifted class $[a_{H_{j,n}}]$ equals $b_n$ only finitely often. If the return image of $U$ is infinite, use pairwise distinct returns, since a hit forces the return to be $[a]$. Otherwise choose an infinite fibre with common return represented by $b$, and choose $b_n$ there different from $[b_{H_{j,n}}]$. A hit requires $[a]=[b]$, so the entrance classes agree eventually by broad continuation. All comparisons include the extra coordinates.

Use the omission tester of [[priority-profiles]] with exit coordinate $\top_\tau$. Its stack starts at a base of cutoff $j$. Higher letters stutter, effective entrances push their own cutoff, matching effective returns pop, and effective mismatches go permanently to full output. Output is full except on the exposed frame pushed directly from the base by $H_{j,n}$, where it omits $b_n$. These transitions satisfy the profile laws. For each fixed tuple $a$, at every retained base node $w$ delete the finitely many entrances with $[a_{wH_{j,n}}]=b_n$. This is a broad tree. While a frame is exposed its higher letters fix the tuple exactly, and matched nested excursions restore it exactly, so each re-exposure of an omission frame still passes. At the base the test uses the new residual $a_w$ each time. The extra coordinate always passes by β for top. Thus every fixed tuple necessarily passes, yet no broad tree witnesses inclusion since every initial $H_{j,n}$ omits a member of $U$. This gives Finite Weak Inextensibility at the root for every finite tuple of types.

## The unpaired exit

Use [[paired-and-unpaired-priorities]] for $K$, projecting the root individual to its fixed unpaired point. In that model each weakly rigid relation has a common finite pin for all its members. The missing-mate test gives this first for the paired points, and redirecting a fresh unpaired point into a new pair gives the other points. The priority diagonal then makes the extension finite. The model proves **necessary** Finite Weak Rigidity since the closed instances have constant tables. But the constant property of all unpaired individuals is infinite and inextensible there. One unpaired member outside a tester's pin can be redirected to every unpaired individual without changing the tester row, and the property is fixed by every shift.

At the root, Finite Weak Inextensibility implies Finite Weak Rigidity. The transfer formula therefore gives necessary Finite Weak Rigidity, and the exit witness refutes necessary Finite Inextensibility at argument type $e$. It refutes necessary Finite Weak Inextensibility there as well. By the map's finite rigid bound results the same model satisfies necessary Finite Rigidity, necessary Tame Rigidity and both necessary rigid power principles.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
