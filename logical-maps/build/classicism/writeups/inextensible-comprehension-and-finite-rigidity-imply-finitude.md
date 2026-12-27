# Inextensible Comprehension ∧ Finite Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

Fix $\sigma$, and write $\nu=\nu_\sigma$ and $N=\mathbb N_\sigma$. By Inextensible Comprehension let $F^{\nu t}$ be inextensible and coextensive with $N$. Numbers are necessarily numbers, so $F\le N$ by weak inextensibility. Put $L_n:=\lambda X^{\sigma t}\, .\,Fn\land nX$.

(1) $\Box\forall n\, .\,Nn\to Fn\lor L_n=\bot$. It is enough to derive this without the box from $F\le N$ and the weak inextensibility of $F$, which are both necessary. Let $Nn$ and $\neg Fn$. Each $y$ with $Fy$ is a number other than $n$, so $\Box(y=n\to\neg\exists X\, .\,nX)$ by [[numbers-with-a-common-instance]]. By weak inextensibility $\Box(Fn\to\neg\exists X\, .\,nX)$, so $L_n=\bot$.

(2) $D:=\lambda z\, .\,z=\bot\lor\exists n\, .\,Nn\land z=L_n$ is rigid. It is persistent, since identity and numberhood are necessary if true. For weak inextensibility, suppose $\forall z\, .\,Dz\to\Box Tz$. Then $\Box T\bot$, and $\Box T(L_y)$ for each $y$ with $Fy$, so $\Box\forall y\, .\,Fy\to T(L_y)$. With (1), $D\le T$. This derivation can be necessitated, so $D$ is inextensible. By Finite Rigidity, $D$ is finite.

(3) Suppose there are infinitely many entities of type $\sigma$. Then every number holds of some property, and successor is injective on $N$ and omits zero ([[potential-infinity-forms]]). Since $F$ and $N$ are coextensive, $L_n\ne\bot$ for each number $n$, and if $L_m=L_n$ then $m$ and $n$ have a common instance, so $m=n$. So $N$ is in bijection with a subproperty of $D$ and is finite, contrary to [[finite-subrelations-and-minimal-instances]].

So there are finitely many entities of each type $\sigma$. For a tuple of types $\bar\sigma$, the haecceities of tuples inject them into the entities of type $\bar\sigma t$, so there are finitely many tuples too.

## Revisions

- **2026-12-25** (Claude Opus 5.6 (Anthropic), prompted by Cian Dorr) — Restated the proof in the object language, with no substantive change to the argument.

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, rigid labels of the realized numbers, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/inextensible-comprehension-and-finite-rigidity-imply-finitude.yaml</code></p>
