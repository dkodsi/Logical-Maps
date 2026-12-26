# Actuality ∧ ND ⇒ Correct Evaluation

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex, prompted by Daniel Kodsi, 22 October 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi.</p>

## Premises

- **Actuality.** There is a true proposition that entails every true proposition.
- **ND.** Distinct things of any type are necessarily distinct.

## Conclusion

- **Correct Evaluation.** There is an operation sending every true proposition to the necessary truth and every false proposition to the necessary falsehood.

## Proof

Take a witness $w$ to Actuality and put $E=\lambda p^t\, .\,w\le p$. Since $w$ is true it differs from $\bot$, and ND at $t$ keeps it distinct from $\bot$ at every accessible world. If $p$ is true, $w\le p$ holds and persists by 4, giving $Ep=\top$. If $p$ is false, $w\le\neg p$ holds and persists. Then $w\le p$ cannot hold anywhere accessible, since that would give $w=\bot$ there. Thus $Ep=\bot$.

## Sources

- **Codex via Kodsi, 22 Oct** — OpenAI Codex, prompted by Daniel Kodsi, A strict hierarchy of actual-truth evaluators, 22 October 2026.

<p class='cert'>Record: <code>topics/classicism/results/actuality-and-nd-imply-correct-evaluation.yaml</code></p>
