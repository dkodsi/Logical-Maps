# Two entrances separating rigidity from necessary tame rigidity

Both constructions use restrictions on terminal rows without imposing the corresponding restrictions on intermediate current rows. The first uses permutation supports; the second uses finite partitions. The distinction between intermediate and terminal admission is essential.

## Table semantics

We use the table semantics of the public *A translation-invariant entrance to paired Cantor observations*, with admission conditions given below. An observation is an arrow out of a site, including its identity. At a relational type a table specifies at each observation a row of tuples of the target domains. At $t$ a row is a bit. Transport along an arrow restricts the table to its continuations, using composition. Individuals have the specified transport maps. Domains are constructed by type, so the argument domains are already available when rows are specified.

Term evaluation uses transported assignments, application takes sections, and abstraction forms rows over the whole target argument domain. Quantification likewise uses the whole local domain. We verify the nontrivial admission conditions separately for each construction. Restriction to continuations then commutes with evaluation by structural induction, giving substitution, beta and eta. All domains admit current singleton tests, including at the terminal sites. Thus identity is literal identity of entities, whereas current coextension is equality of identity rows. The local classical clauses give H, and agreement on all argument tuples at every observation gives identical tables, validating Logical Equivalence for H-equivalent matrices. These are models of C. Entailment is rowwise inclusion throughout the cone of observations.

Here is a useful common verification of rigidity. For any current field $E$ of tuples, prescribe the row $a[E]$ at every arrow $a$, where brackets denote direct image under tuple transport. Call this the exact-image table. Whenever admitted, it is rigid: its transported tables are again exact-image tables by composition. At each site it is persistent, and any admitted test necessarily accepting all its present members contains every prescribed image, proving weak inextensibility. Moreover a weakly rigid relation with the same current field equals this table: persistence gives one inclusion and weak inextensibility, testing with the exact-image table, gives the other.

## 1. Nested terminal supports

Take disjoint countably infinite sets $D,N$, put $U=D\cup N$, and fix $d\in D$. Use the category of the linear order

$$R<S<H<T,$$

with one arrow for each comparison. Individual domains are respectively $\{d\},D,U,U$, with inclusion maps.

At $T$ use the finitely supported extensional hierarchy on $U$. The full permutation group of $U$ acts recursively by direct image on rows. Admit a row if it is fixed by the pointwise stabilizer of some finite subset of $U$. At $H$ take an arbitrary current row and any admitted terminal value. At $S$ take an arbitrary current row and an $H$ value whose terminal projection has a finite support contained in $D$. At $R$ take an arbitrary current row and an $S$ value whose terminal projection is supported by $\{d\}$. These prescriptions include the empty tuple type. Interpret all relational constants by top and all individual constants by $d$.

For closure, terminal evaluation is equivariant under permutations, by induction: in particular the argument domains and quantified domains are carried bijectively onto themselves. A terminal term value therefore has as support the union of supports of its finitely many parameters, including its constants. This argument applies to the entire row of an abstraction, not just to each of its instances. It gives finite support at $T$, support within $D$ on projection from $S$, and support within $\{d\}$ on projection from $R$. There is no other row restriction. Singleton rows at $T$ have the combined finite supports of their tuple entries; elsewhere current-only singleton tables suffice.

### Entrance principles

For any field $E$ at $R$, the terminal images of its tuples are individually fixed by every permutation fixing $d$. Their set is therefore supported by $\{d\}$, irrespective of its cardinality. All intervening rows are unrestricted. The exact-image table is admitted, proving Rigid Comprehension and, by the common verification, Tame Rigidity at $R$.

For Weakly Rigid Power let $F$ be weakly rigid at $R$, hence the exact-image table of its field $E$. At any observation $a$, every subset $B\subseteq a[E]$ has an admitted exact-image table at the target: its terminal tuple images are still individually fixed by the stabilizer of $d$. Consequently the weakly rigid subrelations of $aF$ are exactly these copies of subsets $B$. Each is the transport of the exact-image copy at $R$ of

$$\{x\in E:a x\in B\}.$$

Conversely every such root subrelation transports to a weakly rigid subrelation. Thus the power property in Weakly Rigid Power itself has exact images and is rigid.

Propositions at every site are unrestricted bit tables on the remaining finite chain. Every nonzero table contains a singleton observation. Its transport to any later site is either zero or again a singleton observation, hence decides every proposition there. This proves necessary Strong Atomicity at $t$, including its local instance. Necessary .3 follows from linearity: two observations witnessing failure of the two boxed disjuncts would be comparable, and the settled truth at the earlier one would contradict the required falsity at the later one.

### The obstruction at S

Take the unary relation on individuals with rows $D,D,U$ at $S,H,T$ respectively. It is admitted and persistent. Any admitted $S$ test necessarily accepting all present individuals contains $D$ at $H$ and $D$ at $T$. Its terminal row has a finite support $K\subseteq D$. Since it contains a member of $D\setminus K$ and the stabilizer of $K$ is transitive on $U\setminus K$, that row must be all of $U$. This proves weak inextensibility at $S$.

At $H$, however, choose $b\in N$. The test with current row $U$ and terminal row $U\setminus\{b\}$ is admitted there, necessarily accepts the present field $D$, and does not contain the transported relation. Weak inextensibility fails at $H$. The original relation is therefore weakly rigid but not rigid at $S$, refuting necessary Tame Rigidity at $R$.

## 2. Finite-resolution exits

Use singleton individuals throughout. Put $L=\mathbb N\cup\{\infty\}$ and let $\pi_k$ partition $L$ into the singletons below $k$ and the remaining tail, including $\infty$.

The terminal site $T$ has the full extensional hierarchy. The site $H$ has one exit to $T$ and unrestricted rows. The site $S$ has arrows $h_z$ to $H$ for $z\in L$, each with its own continuation to $T$. Admit arbitrary current and $H$ rows at $S$, requiring the family of terminal rows to be constant on the cells of some $\pi_k$. Thus the terminal family is eventually constant with its limit value.

At $R$ use a free monoid of loops on an alphabet $A$ of infinite cardinality at least $|\Sigma|$. There is an exit $j_k:R\to S$ for each natural number $k$. The arrows out of $R$ are words $u$, exits $u j_k$, and their continuations in the fan, written in traversal order. There are no additional identifications. Admit arbitrary rows at words and independently an $S$ value at every $u j_k$ whose terminal family is constant on $\pi_k$. This describes entire tables, including all their continuations. Loop transport removes a word prefix.

At $S$ any finite parameter list has terminal projections constant on a common finite partition of the indicated kind. Evaluation at $T$ therefore gives identical results throughout each cell, including whole abstraction rows and quantified computations over all terminal entities. At a specified entrance exit the same argument uses its prescribed partition $\pi_k$. Prefix transport preserves every exit restriction, and all remaining rows are unrestricted. This verifies term closure and transport. Current-only singletons are admitted everywhere.

### Rigidity and self-atoms at the entrance

For any field at $R$, all the terminal images of each tuple at a given $u j_k$ are constant on $\pi_k$. The same is true of the direct-image field, so its exact-image table is admitted. This gives Rigid Comprehension and Tame Rigidity. The power argument of Section 1 applies verbatim with the following admission check: at a word one has the same entrance prescription; at an exit the terminal images of any subset of the transported field are constant on the specified partition; at $H,T$ rows are unrestricted. Thus Weakly Rigid Power holds too.

For Self-Atomicity take any nonzero relational table at $R$ and an occupied row. If this is a word, an $S$ observation or an $H$ observation, retain just one tuple there and make every other row empty. This is admitted. Wherever instantiated, its transport is a current-only singleton, an atom by rowwise inclusion. For a word this uses freeness: no nonempty continuation of the word is that word itself.

If the occupied row is terminal, say over $u j_k$ at index $z$, retain a single tuple throughout the cell of $\pi_k$ containing $z$, at those terminal observations only. The original row is constant on that cell, so the new table lies below it. It is admitted and whenever instantiated is a terminal singleton atom. These arguments also cover propositions. They prove the full relational schema.

### Failure on the fan

At $S$ let $x_n$ be the proposition true just at the terminal observation indexed by $n$, and put $E=\{x_n:n\in\mathbb N\}$. Form a property $F$ of propositions with current field $E$, exact $H$ rows $h_z[E]$, and both truth values in every terminal row. It is admitted and persistent.

Any test necessarily accepting $E$ contains its current and $H$ images. At the terminal observations it must contain false everywhere and true at every finite index. Eventual constancy with the limit value forces true at $\infty$ as well. Thus $F$ is weakly rigid. At $h_\infty$ its current field is just the bottom proposition of $H$, but its terminal row contains both bits. The $H$ test with full current row and just false at $T$ witnesses failure of weak inextensibility. Hence necessary Tame Rigidity fails at $R$.

### Simultaneous interpretation of the signature

First construct the pure model just described. For every pure formula $P$ and matching tuple of distinct constants for which $\Diamond\exists\bar x\,P$ holds at $R$, choose a witnessing site and tuple there. There are at most $|A|$ such demands. Any witness at a word is a witness in the same pure site $R$. A witness at any of the other three sites can likewise be used at any occurrence of that site, since the outgoing domains and pure interpretation there are identical.

Assign distinct letters to the demands. For a demand assigned letter $a$ with witness at $R$, prescribe the entire transport of each indicated constant along $a$ to be its chosen witness value. This amounts to filling the subtree with prefix $a$ by that value's table. For a witness at $S$, choose $k$ large enough for the terminal families of all the finitely many chosen values, and place those values at $a j_k$. For a witness at $H$, first extend each value to an $S$ table using that same $H$ value at every branch and an empty current row. For a terminal witness first extend it to $H$ with empty current row, then use the same constant-family extension to $S$. These extensions are admissible even at resolution zero. Individual assignments require no choices.

The subtrees are disjoint, and no constant is prescribed twice within a single demand. Fill unspecified entries by empty rows or bottom tables. This defines one admitted interpretation of every constant simultaneously. Purity preserves all the chosen witness facts. By substitution and transport, each demanded formula at its constants is true at the designated observation in its subtree. This proves Possibly Witnessed Possibility for the entire signature, and reflexivity gives Witnessed Possibility as well.

The two constructions thus give counterexamples to all nine implications, without changing the interpretation between principles within either construction.
