# Analytic Necessitism ∧ Transversal ⇒ Necessity of Arithmetic

<p class='cert'>Result — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Analytic Necessitism.** If there could be a real number structure, there is a rigid one that is necessarily a real number structure: rigid numbers and reals, necessarily distinct, with rigid successor and membership. One sentence for each type $\sigma$.
- **Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.

## Conclusion

- **Necessity of Arithmetic.** Every arithmetical sentence is either necessarily true or necessarily false, given that possibly zero is not a successor and successor is injective on numbers, where the numbers are the finite cardinalities of properties of a type $\sigma$. One sentence for each type $\sigma$ and each arithmetical sentence at $\sigma$.

## Proof

Fix $\sigma$, write $\nu=(\sigma t)t$ and take an arithmetical sentence $A$. If $I_\sigma$ is impossible the conclusion is immediate. Otherwise $I_\sigma$ and $I^*_\sigma$ hold now by [[potential-infinity-forms]]. As in [[necessary-transversal-and-necessity-of-analysis-imply-necessity-of-arithmetic]], use Transversal for properties of $\nu$ here, so the representatives have type $\nu t$. Take the haecceities of the Frege numbers as numbers and the representatives holding only of numbers as reals, with $h_n$ a member of $X$ iff $Xn$. Pullback to the numbers, extended by false elsewhere, gives a unique real for each property of the $h_n$. Thus a real number structure at $\nu t$ is possible. Analytic Necessitism supplies one that is necessarily a real number structure at that type. By [[analytic-necessitism-implies-necessity-of-analysis]] the numerical translation of $A$ has a fixed verdict there. Wherever $I_\sigma$ holds, the least relation matching zeros and successors identifies its number sort with the Frege numbers. The recursion laws transfer sums and products along this bijection. This comparison is a theorem of C with the structure as parameter, so it applies under the box. Thus $\Box(I_\sigma\to A)\lor\Box(I_\sigma\to\neg A)$.

## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, the passage from a single real number structure to the necessity of arithmetic, 24 December 2026.
- **Codex via Kodsi, 26 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, the Frege number coding by haecceities and a transversal, 26 November 2026.
- **Astra via Bacon, 18 Dec** — GPT-6.3 Astra (OpenAI), prompted by Andrew Bacon, the local comparison under an infinity condition, 18 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/analytic-necessitism-and-transversal-imply-necessity-of-arithmetic.yaml</code></p>

## Paper references

- **Formulation: [Arithmetic is Necessary](https://doi.org/10.1007/s10992-024-09760-9).** Goodsell, Zachary (2024). Arithmetic is Necessary. Journal of Philosophical Logic 53(4), pp. 1145–1159. DOI 10.1007/s10992-024-09760-9. Imported from the draft dated 5 June 2024, 28 pages. Derives the necessity of arithmetic in the logic HKC (H plus K plus Countable Boolean Completeness) and shows that Boolean Completeness is inconsistent with the maximalization of any recursively enumerable extension of HK consistent with I, answering the question of Classicism, §2.6. Locators still refer to the draft's pages and numbering, pending a check against the published version. — Definitions 3–9, arithmetical sentences and their interpretation
