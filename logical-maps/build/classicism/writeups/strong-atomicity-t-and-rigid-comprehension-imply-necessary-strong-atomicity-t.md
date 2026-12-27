# Strong Atomicity (type t) ∧ Rigid Comprehension ⇒ □Strong Atomicity (type t)

<p class='cert'>Result — Source: Misc.; produced by GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, 22 October 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review of the stated verdicts, 25 December 2026.</p>

## Premises

- **Strong Atomicity (type t).** Every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.
- **Rigid Comprehension.** Every relation, including a proposition, is coextensive with a rigid one.

## Conclusion

- **□Strong Atomicity (type t).** Necessarily, every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.

## Proof

The proof of [[strong-atomicity-and-rigid-comprehension-imply-necessary-strong-atomicity]] works one type at a time. Here is a direct argument. Fix a relational type $\sigma=\bar\tau t$. Assume Strong Atomicity at $\sigma$ only. Take a rigid $D^{\sigma t}$ coextensive with the strong atoms. Write $A(W)$ for the condition that $W$ decides every relation of type $\sigma$ by entailment. Each current member of $D$ satisfies $\Box A(W)$, hence $\Box\Box A(W)$ by 4. Weak inextensibility gives $\Box\forall W\, .\,DW\to\Box A(W)$. Put $J=\lambda\bar x\, .\,\exists W\, .\,DW\land W[\bar x]$. Every current strong atom entails $J$ by persistence of $D$. Thus $J=\top_\sigma$, since otherwise its complement contains a strong atom. Now reason at any accessible point. Every member of $D$ there is bottom or a strong atom. If $Y$ has no strong atom below it, each such member $W$ entails $\neg Y$. Apply weak inextensibility there to the test $\lambda W\, .\,\forall\bar x\, .\, W[\bar x]\to\neg Y[\bar x]$. This gives $J\le\neg Y$, so $Y=\bot_\sigma$ since $J=\top_\sigma$ persists by necessary identity. This proves necessary Strong Atomicity at the same type. Take the empty tuple for $\sigma=t$.

## Notes

Only Rigid Comprehension for properties of propositions is used in this instance. The full schema of Strong Atomicity is not a premise.

## Sources

- **Astra via Kodsi, 22 Oct** — GPT-6 Astra (OpenAI), prompted by Daniel Kodsi, Strong Atomicity and Rigid Comprehension imply BF at relational types, 22 October 2026, §§1–3 and 5.
- **Astra via Kodsi, 25 Dec** — Type t instance with a shorter argument by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/strong-atomicity-t-and-rigid-comprehension-imply-necessary-strong-atomicity-t.yaml</code></p>
