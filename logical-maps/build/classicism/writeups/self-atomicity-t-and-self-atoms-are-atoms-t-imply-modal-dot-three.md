# Self-Atomicity (type t) ∧ Self-atoms are atoms (type t) ⇒ .3

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Self-Atomicity (type t).** Every possible proposition is entailed by a self-atom: a possible proposition that necessarily, if true, is an atom, that is, one that entails that it is the actual world.
- **Self-atoms are atoms (type t).** Every self-atom is an atom.

## Conclusion

- **.3.** The axiom .3: of any two propositions, necessarily the first is false unless settled true, or necessarily the second is.

## Proof

If .3 fails for $p,q$, choose self-atoms $u\le\Box p\land\neg q$ and $v\le\Box q\land\neg p$ by Self-Atomicity at $t$. Then $u\le\Box\neg v$ and $v\le\Box\neg u$. Wherever $u$ holds, $v$ is bottom, so $u\lor v$ is identical to $u$ and is an atom there. Likewise wherever $v$ holds. Thus the possible proposition $u\lor v$ is a self-atom. The second premise makes it an atom now, although $u$ and $v$ are disjoint nonzero parts.

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, connectedness from the disjunction of two self-atoms, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/self-atomicity-t-and-self-atoms-are-atoms-t-imply-modal-dot-three.yaml</code></p>
