# Countable Boolean Completeness ∧ Finite Weak Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Countable Boolean Completeness.** Every countable property of entities of a relational type has a least upper bound in that type, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

Fix a type $\sigma$. Countable Boolean Completeness counting at $\sigma$ and taking joins at $((\sigma t)t)t$ makes $N=\mathbb N_\sigma$ weakly inextensible by [[weakly-inextensible-numbers]]. Numberhood is persistent in C, so $N$ is weakly rigid and hence finite by Finite Weak Rigidity. If $\sigma$ were infinite, successor would inject $N$ into itself omitting zero by [[potential-infinity-forms]], contrary to Dedekind finiteness ([[finite-subrelations-and-minimal-instances]]). Thus each single type is finite. Each tuple domain injects by tuple haecceities into the single type $\bar\sigma t$, so is finite too, by subrelation and bijection invariance of finiteness ([[finite-relations]]).

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, the weak rigidity of the numbers, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/countable-boolean-completeness-and-finite-weak-rigidity-imply-finitude.yaml</code></p>
