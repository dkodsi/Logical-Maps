# □Countable Boolean Completeness ∧ Finite Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **□Countable Boolean Completeness.** Necessarily, every countable property of entities of a relational type has a least upper bound in that type, with countability relative to a type $\sigma$ as in Countable Boolean Completeness; one instance for each $\sigma$.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

Fix a type $\sigma$. Necessitate the implication of [[weakly-inextensible-numbers]] for counting at $\sigma$ and taking joins at $((\sigma t)t)t$. By K, necessary Countable Boolean Completeness gives necessary weak inextensibility of $N=\mathbb N_\sigma$. This is inextensibility, and numberhood is persistent in C. Thus $N$ is rigid, so finite by local Finite Rigidity. If $\sigma$ were infinite, successor would inject $N$ into itself omitting zero by [[potential-infinity-forms]], contrary to Dedekind finiteness ([[finite-subrelations-and-minimal-instances]]). Thus each single type is finite. Each tuple domain injects by tuple haecceities into the single type $\bar\sigma t$, so is finite too, by subrelation and bijection invariance of finiteness ([[finite-relations]]).

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, the rigidity of the numbers, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/necessary-countable-boolean-completeness-and-finite-rigidity-imply-finitude.yaml</code></p>
