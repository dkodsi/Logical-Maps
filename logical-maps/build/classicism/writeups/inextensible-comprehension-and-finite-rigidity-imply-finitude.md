# Inextensible Comprehension ∧ Finite Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026; recorded by OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026; checked by OpenAI Codex, prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

Fix $\sigma$, write $\nu=(\sigma t)t$ and $N=\mathbb N_\sigma$. Use Inextensible Comprehension for an inextensible $F^{\nu t}$ coextensive with $N$. Numberhood is persistent, so weak inextensibility at the current point gives $F\le N$. For $n^\nu$ put $L_n=\lambda X^{\sigma t}.\,F(n)\land n(X)$ and $o=\lambda X^{\sigma t}.\,\bot$.
Necessarily, for every number $n$, either $F(n)$ or $L_n=o$. Indeed, work at any point, where $F$ is still weakly inextensible and $F\le N$. If $F(n)$ fails, every current $y$ in $F$ is a number distinct from $n$. Hence $\Box(y=n\to\neg\exists X\,n(X))$ by [[numbers-with-a-common-instance]], since a possible identity with a realized number would give a possible common instance. Apply weak inextensibility to the test $\lambda y.(y=n\to\neg\exists X\,n(X))$. This gives $\Box(F(n)\to\neg\exists X\,n(X))$, hence $L_n=o$ by Intensionality. This argument uses the implication from weak inextensibility and $F\le N$ at each point, with the quantifier on $n$ inside the box.
Now $D(z):=(z=o)\lor\exists n\,(N(n)\land z=L_n)$ is persistent by persistence of $N$ and necessity of identity. At any point suppose a test $T$ holds necessarily of every current $D$-member. Then $\Box T(o)$, and the test $\lambda y.T(L_y)$ holds necessarily of every current $F$-member. Hence $F\le\lambda y.T(L_y)$. By the dichotomy, $D\le T$, so $D$ is inextensible. Finite Rigidity makes this rigid $D$ finite.
If $\sigma$ is infinite, every number is realized now by induction, adjoining one fresh object to a finite property as in [[potential-infinity-forms]]. Since $F$ and $N$ currently coincide, distinct numbers have labels with nonempty disjoint extensions by [[numbers-with-a-common-instance]]. Thus $n\mapsto L_n$ injects $N$ into $D$, making $N$ finite. If $\sigma$ were infinite, successor would inject $N$ into itself omitting zero by [[potential-infinity-forms]], contrary to Dedekind finiteness ([[finite-subrelations-and-minimal-instances]]). Thus each single type is finite. Each tuple domain injects by tuple haecceities into the single type $\bar\sigma t$, so is finite too, by subrelation and bijection invariance of finiteness ([[finite-relations]]).

## Sources

- **Codex via Kodsi, 24 Dec** — OpenAI Codex, prompted by Daniel Kodsi, rigid labels of the realized numbers, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/inextensible-comprehension-and-finite-rigidity-imply-finitude.yaml</code></p>
