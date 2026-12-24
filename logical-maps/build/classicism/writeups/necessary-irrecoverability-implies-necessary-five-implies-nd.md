# □Irrecoverability ⇒ □5-necessities are ND-necessary

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026; recorded by OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026; checked by OpenAI Codex, prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **□Irrecoverability.** Necessarily, every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything then true is still possible.

## Conclusion

- **□5-necessities are ND-necessary.** Necessarily, whatever is 5-necessary is ND-necessary. In C this is the identity $\Box_5=\Box_{\ne}$.

## Proof

Write $N=\Box_{\ne}$ and $D=\Diamond_{\ne}$. We show that $N$ is necessarily B. For arbitrary $p$ put $A:=p\land D N\neg p$ and $B:=N\neg p\land\Diamond A$. Necessarily $A\to\Diamond B$, since $D t$ gives $\Diamond(t\land\Diamond q)$ for every true $q$, here $q=A$. Also $A$ and $B$ are incompatible by T. Now Irrecoverability locally rules out $B$. Otherwise, applying it to $B$, we could have $B$ with every truth $q$ at that point satisfying $\Box(\neg B\to\Box(B\to\Diamond q))$. Take there the true witness $q$ to $N\neg p$, so $\Box(\Diamond q\to\neg p)$, equivalently $\Box(p\to\Box\neg q)$. But $A$ is possible there, and with it $p$, $\neg B$ and $\Diamond B$. On returning to $B$ we would have both $\Diamond q$ and $\Box\neg q$. This proves the local theorem that Irrecoverability excludes $B$ for every $p$. Necessitate that theorem. Under necessary Irrecoverability, at every point and for each $p$ there, even at any continuation $B$ is excluded by 4 and the local theorem. Hence $A$ is excluded at the point itself. This gives $\Box\forall p\,(p\to N Dp)$. Since $N$ is already necessarily N and K, it is an S5 operator in the definition of $\Box_5$, so $\Box_5 p\to Np$ necessarily for every $p$.

## Sources

- **Codex via Kodsi, 24 Dec** — OpenAI Codex, prompted by Daniel Kodsi, recurrence and Irrecoverability, 24 December 2026.
- **Dorr and Claude, 7 Dec** — Dorr and Claude Opus 5.5, formulation of Irrecoverability, 7 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/necessary-irrecoverability-implies-necessary-five-implies-nd.yaml</code></p>
