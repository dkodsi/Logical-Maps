# Vicinity ∧ Finite Weak Inextensibility ⇒ Finitude

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Vicinity.** There is a true proposition that entails the possibility of each true proposition.
- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

Take $v$ witnessing Vicinity and put $A=\forall r\,(r\to v\le\Diamond r)$, $s=v\land A$. By Sun's collection argument (Lemma 2 in [[vicinity-and-relational-choice-imply-transversal-choice]]), if $s\le X[\bar x]$ for every current tuple, then $s\le\forall\bar x\,X[\bar x]$. Indeed let $T=\forall\bar x\,(s\le X[\bar x])$. Since $v\land T$ is true, $E=(v\le\Diamond(v\land T))$ holds and persists. Wherever $s$ holds and $X[\bar x]$ fails, $A$ there gives $v\le\Diamond(s\land\neg X[\bar x])$, which persists too. But there $E$ and $v$ give a possibility of $v\land T$, where this last inequality conflicts with $T$ instantiated at $\bar x$. This proves collection, including for tuples first encountered under $s$.
Now $\lambda\bar x.s$ is weakly inextensible. A test necessary of all its current members is necessary of every current tuple since $s$ is true. Collection puts the relation below the test. Finite Weak Inextensibility therefore makes it finite, and it is coextensive with the universal relation.

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Sun collection applied to the constant relation, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/vicinity-and-finite-weak-inextensibility-imply-finitude.yaml</code></p>
