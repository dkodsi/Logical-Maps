# Strong Actuality ∧ B ⇒ □.2

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **B.** Brouwer's axiom: Every true proposition is necessarily possible.

## Conclusion

- **□.2.** Necessarily, whatever is possibly necessary is necessarily possible.

## Proof

Take a true $a$ with $\Box\forall p\,((a\le p)\lor(a\le\neg p))$. B at $a$ gives $\Box\Diamond a$ and thus $\Box\Box\Diamond a$. Inside the box, consider any $p$ there. From $a\le p$ and $\Box\Diamond a$ we get $\Box\Diamond p$. From $a\le\neg p$ we similarly get $\Box\Diamond\neg p$, which excludes $\Diamond\Box p$. Thus necessarily every $p$ satisfies .2. The quantifier is introduced inside the box, so the proof needs no Barcan principle.

## Notes

Applies to Gallin Extensional Comprehension via [[gallin-comprehension-implies-strong-actuality]] and [[gallin-comprehension-implies-nd]], since ND at type $t$ gives 5 and hence B.

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, a recurrent deciding proposition, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/strong-actuality-and-b-imply-necessary-dot-two.yaml</code></p>
