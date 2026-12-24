# A free predecessor of the two-stack model

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

In ZFC there is one model of C with **necessary Modalized Relational Choice** and **current Well-Ordering** at every type, where **necessary Transversal Choice fails at every type**. Thus even a full supply of current well-orders together with necessary modalized choices does not give a modal well-order.

## The construction

Take the BBK-model $B$ of *Realizability: two stack bottoms*. We use the following two conclusions from sections 9 and 11 of its proof. In $B$, every instance of Modalized Relational Choice is necessary, and every instance of Transversal Choice is false.

Take the same individuals and, at a relational type $\tau=\sigma_1\ldots\sigma_k t$, take
$$
 D_\tau=\mathcal P(D_{\sigma_1}\times\cdots\times D_{\sigma_k})\times B_\tau .
$$
The nullary product has one element. Write $\pi$ for second projection and take it to be the identity on individuals. Truth and current extension use the first coordinate.

The second coordinate of any term is its **whole** $B$-denotation on the projected assignment. At the first coordinate use the ordinary current clauses for Boolean operations, diagonal identity and quantification over $D_\sigma$. Application slices the current extension at the actual argument. Abstraction gives the table of current outputs at all actual bound arguments. Take the old individual constants and lift relational signature constants with any one fixed current extension per symbol. In the map record choose full current extensions. This is meaningful for the relational grammar, in which applications never produce individuals.

Here are the checks on C. Projection respects the term clauses, including application to a projected argument. At a binder the old interpretation already evaluates the abstraction in $B$. Substitution follows by induction, using old substitution after projection. Both conversion rules hold separately by current table evaluation and old conversion. Quantifiers, identity and Boolean truth have their usual clauses, and singleton extensions distinguish any two actual arguments. For Logical Equivalence, an H-theorem equating truth values gives identical current tables under every abstraction. The old abstractions are identical by Logical Equivalence in $B$. This proves identity of the pairs. Equivalently, one may induct on C derivations with the old and new interpretations together.

Since $\Box$ tests identity with top, for every formula with parameters we have
$$
 D\models\Box A(\bar x)
 \quad\Longleftrightarrow\quad
 D\models A(\bar x)\ \text{ and }\ B\models\Box A(\pi\bar x).
$$
In particular the old condition uses the **old box**. No action presentation of the old model is required.

## The choices

Each current domain has an external well-order. Taking it as first coordinate with arbitrary second coordinate gives a current well-order. Likewise any current partition has an admitted transversal, including partitions by coextension.

If $R$ is necessarily serial, its current table is serial and $\pi R$ is necessarily serial in $B$. Choose a current functional subrelation of the first table, and independently use old Modalized Relational Choice to get an old necessarily functional subrelation of $\pi R$. The pair is available. Functionality and inclusion both hold necessarily by the displayed equivalence. This works also for an empty input tuple. It proves Modalized Relational Choice here, and its necessity follows by applying the same equivalence to the closed instance with the old necessary verdict.

If Transversal Choice were necessary at any type, it would hold at that type in $B$, a contradiction. Likewise a modal well-order would project to a necessary well-order and hence a current well-order there, giving a transversal by taking the least member in each class. This also shows directly why selecting a subrelation does not require lifting an old well-order.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
