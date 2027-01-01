# Relational Atomicity from Self-Atomicity

The key step is to restrict a self-atom to an atom of the propositional algebra. It also gives the [necessary form](atomic-scalar-guards-turn-self-atoms-into-atoms.html).

Write $s(X)=\exists\bar x\, .\,X\bar x$ for the [[atom-instance-proposition|instance proposition]] of $X$. It is bottom exactly when $X$ is bottom, by Intensionality.

Suppose $X\ne\bot$. By Self-Atomicity choose a self-atom $Q\le X$. By propositional Atomicity take an atom $w\le s(Q)$. Put
$$
 H=\lambda\bar x\, .\,(w\land Q\bar x).
$$
Then $s(H)=w\land s(Q)=w$, so $H$ is nonzero. Any nonzero $Z\le H$ has $0\ne s(Z)\le w$, hence $s(Z)=w$ as well.

Wherever $w$ is true, both $Q$ and $Z$ are instantiated. There $Q$ is an atom by self-atomhood, and $Z\le Q$ persists by 4, so $Z=Q$ there. Wherever $w$ is false, $H$ and $Z$ are both empty. Thus $Z$ and $H$ are necessarily coextensive, giving $Z=H$. This proves that $H$ is an atom below $X$.

Unlike the [Barcan transfer](barcan-relational-and-self-atomicity-t-imply-self-atomicity-r.html), this argument needs no uniquely instantiated relation.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
