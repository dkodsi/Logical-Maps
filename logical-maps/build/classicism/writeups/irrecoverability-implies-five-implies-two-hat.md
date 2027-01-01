# Irrecoverability ⇒ 5-necessities are two-hat necessary

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.

## Conclusion

- **5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.

## Proof

Suppose $A:=\Box_5 p\land\neg\hat{\hat\Box}p$ is true. Wherever $A$ holds, $\Diamond(\neg p\land\Diamond A)$ holds. Indeed, use $A$ itself as the proposed true witness for two-hat necessity. Its failure gives $\Diamond(\neg p\land\Diamond_{\ne} A)$, and $\Diamond_{\ne} A$ implies $\Diamond A$. Since $A$ implies $p$, this gives $\Diamond(\neg A\land\Diamond A)$ wherever $A$ holds. By Irrecoverability applied to $A$, we can therefore reason at a possible point where $A$ and $b:=\Diamond(\neg A\land\Diamond A)$ hold and every truth $q$ there satisfies $\Box(\neg A\to\Box(A\to\Diamond q))$. For each such $q$ we have $\Box((\neg A\land\Diamond A)\to\Diamond q)$ by 4, and hence $\Box(b\to\Diamond q)$ by 4 again. Thus $b$ witnesses Vicinity there. This contradicts $A$ by [[vicinity-implies-five-implies-two-hat]].

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, recurrence and Irrecoverability, 24 December 2026.
- **Dorr and Claude, 7 Dec** — Dorr and Claude Opus 5.5, formulation of Irrecoverability, 7 December 2026.
- **Sun, 19 Oct** — Christopher Sun, Vicinity and two-hat necessity, 19 October 2026.

<p class='cert'>Record: <code>topics/classicism/results/irrecoverability-implies-five-implies-two-hat.yaml</code></p>
