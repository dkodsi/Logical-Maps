# Finite Rigidity ∧ 5-necessities are ND-necessary ⇒ Finite Weak Rigidity

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.
- **5-necessities are ND-necessary.** Whatever is 5-necessary is ND-necessary.

## Conclusion

- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.

## Proof

Apply the test calculation in [[finite-inextensibility-and-five-implies-nd-necessity-imply-finite-weak-inextensibility]] to weakly rigid $X$ itself, which is persistent by [[weakly-rigid-persistent]]. It gives a truth $s$ such that wherever $s$ is possible, $X$ is weakly inextensible. The property of being empty or being $\lambda y.\,s\land y=x$ for some $X$-member $x$ is rigid. Its weak inextensibility follows by pulling tests back to $X$ where $s$ is possible, and by collapse of all labels to the empty relation elsewhere. Finite Rigidity and the current injection by these labels make $X$ finite.

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, finite labels for weakly rigid relations under the implication from 5-necessity to ND-necessity, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finite-rigidity-and-five-implies-nd-necessity-imply-finite-weak-rigidity.yaml</code></p>
