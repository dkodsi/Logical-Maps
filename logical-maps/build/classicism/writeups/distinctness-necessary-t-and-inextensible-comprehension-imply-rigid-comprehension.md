# ND (type t) ∧ Inextensible Comprehension ⇒ Rigid Comprehension

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **ND (type t).** Distinct propositions are necessarily distinct.
- **Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.

## Conclusion

- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.

## Proof

By Lemma 1 of [[distinctness-necessary-t-and-inextensible-comprehension-imply-weakly-rigid-power]], [[distinctness-necessary-t-implies-modal-five]] and [[modal-five-implies-modal-b]], local ND at $t$ gives local ND at every type and Modal B. For an inextensible $X$ fix a current instance $\bar a$. Every current instance $\bar b$ satisfies $\Box(\bar a=\bar b)\lor\Box(\bar a\ne\bar b)$, by necessity of identity and ND. This disjunction persists by 4. Weak inextensibility in $\bar b$ therefore gives it necessarily for every instance of $X$, even where $X[\bar a]$ fails. At such a point every local instance of $X$ would necessarily differ from $\bar a$, so weak inextensibility there would give $\Box\neg X[\bar a]$. But Modal B gives $\Box\Diamond X[\bar a]$ here. Thus $X$ is weakly persistent and hence persistent by [[weakly-rigid-persistent]]. It is rigid. Apply this to each witness of Inextensible Comprehension.

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, rigidity of inextensible relations under ND at type t, 24 December 2026.
- **Astra via Kodsi, 22 Oct** — GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, separation under ND at type t, 22 October 2026. Rewritten by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 24 October 2026.

<p class='cert'>Record: <code>topics/classicism/results/distinctness-necessary-t-and-inextensible-comprehension-imply-rigid-comprehension.yaml</code></p>
