# .3 ⇒ Self-atoms are atoms

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.

## Conclusion

- **Self-atoms are atoms.** At each relational type, every self-atom is an atom.

## Proof

If a self-atom $X$ has a nonzero proper part, split it into two nonzero disjoint parts $Y,Z$. Let $p,q$ respectively assert that these parts have instances, using the propositions themselves at type $t$. Both are possible. Apply .3 to $\neg p,\neg q$. This gives $\Box(q\to\Diamond p)$ or $\Box(p\to\Diamond q)$. In the first case it is possible that $q\land\Diamond p$, in the second that $p\land\Diamond q$. Either way $X$ then has an instance, so is an atom, but both parts are nonzero there. Their disjointness and inclusion persist since they are necessary. This is impossible. Thus $X$ is an atom.

## Notes

Strengthens [[modal-five-implies-self-atoms-are-atoms-r]]. The only use of .3 compares two propositions about instances, at every arity.

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, comparability of the two parts of a self-atom, 24 December 2026.
- **Dorr and Fable, 25 Oct** — Cian Dorr's self-atoms and the argument from 5 by Claude Fable 5.1, prompted by Cian Dorr, 25 October 2026.

<p class='cert'>Record: <code>topics/classicism/results/modal-dot-three-implies-self-atoms-are-atoms-r.yaml</code></p>
