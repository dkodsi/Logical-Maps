# Diagonal-tail core with absorbing entrances, evaluated at a Cantor point

<p class='cert'>Model — Source: Misc.; produced by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi; checked by Additional GPT-6 researchers independently checked the choice obstructions, componentwise semantics and representation of small Boolean algebras..</p>

## Package

- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Transversal.** There is a property of properties that picks out exactly one property from each coextension class, that is, exactly one property coextensive with any given property.

## Definition

The [[core-and-stages|core]] consists of Cantor space with the diagonal tail action of [[supported-diagonal-tail-permutations]] and one isolated fixed point. For a fixed admitted signature add a common [[loops-and-returns|absorbing]] [[roots-and-entrances|entrance]] to its signature-definable Maximalist point, as in [[coalesced-definable-root-signature]]. The core and old point share the same individuals. Add a second projection to a smooth Boolean-valued type hierarchy over a single individual. The Boolean algebra is the smooth product of the coinduced factors described in the write-up. Each core relation has a smooth clopen-fibre table on the core worlds, an independent old value and an independent Boolean-valued terminal value. Core transports are identities. Names project to their specified old interpretations. Evaluate at the all-zero Cantor point.

*A member of the group Diagonal-tail cores with absorbing entrances, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibility+ (signature Σ).

The old projection is the identity on individuals and preserves the value of every name. Eligible individual assignments remain eligible at the old point. Any old possibility makes the new proposition nonbottom.

*Write-up: [diagonal-tails-with-maximalist-exits](diagonal-tails-with-maximalist-exits.html). From the group *Diagonal-tail cores with absorbing entrances*, shared argument `diagonal-tails-with-maximalist-exits#signature-witnesses`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

### Fails Relational Choice.

A selector supported at a finite level cannot choose a proper true clopen subpart of the cylinder of that level through the evaluation. Its stabilizer has dense orbits off the evaluation point in that cylinder.

*Write-up: [diagonal-tails-with-maximalist-exits](diagonal-tails-with-maximalist-exits.html). From the group *Diagonal-tail cores with absorbing entrances*, shared argument `diagonal-tails-with-maximalist-exits#cantor-point-selection`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-27.*

### Holds Possibility+ (signature Σ).

Let $P$ be a formula of the language of Σ, consistent with C(Σ), and let $\bar x$ be distinct individuals at the evaluation point, all distinct from the individuals denoted by constants in $P$. The individuals to which they are carried are again distinct from one another and from those the constants of $P$ denote there. So by Possibility+ (signature Σ) at that point $P$ is possible of them there, and hence of $\bar x$ at the evaluation point. The empty list is included.

*General argument `arguments/entrance-to-possibility-plus`. It requires that Some arrow, or some exit to another model, leads from the evaluation object to a point at which Possibility+ (signature Σ) holds when each constant of Σ is interpreted by the entity to which its denotation is carried. It carries distinct individuals to distinct individuals, and whatever is possible there of the entities carried there is possible of the original entities at the evaluation point. Here: The projection to the old point is the identity on individuals and preserves what every constant denotes. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Fails Transversal.

Apply the diagonal tail argument at type $t$. Beyond the support of a proposed selector flip a bit of $w$ to obtain $v$. The selected representative of evaluation at $v$ is fixed by uniqueness under the joint stabilizer of $w,v$ in that support group. Conjugating one such permutation by a deeper flip fixing the representative fixes $w$ and the representative but moves $v$, contrary to separation by the traces.

*Write-up: [supported-diagonal-tail-permutations](supported-diagonal-tail-permutations.html). General argument `arguments/transversal-diagonal-tails`. It requires that At the evaluation point let the finite binary prefix permutations act on the domains at $t,tt,(tt)t$. For each $n$ let $K_n$ apply the same finite prefix permutation of the tail after every prefix of length $n$. Each object at the last two types is fixed by some $K_n$. Propositions have equivariant traces in Cantor space separating its points. For some $w$ in that space, permutations fixing $w$ preserve the truth of $Y(p)$ and $\Phi(Y)$ on translating both arguments. For every single bit flip $g$, the propositions whose traces contain $g(w)$ form the current extension of an admitted property. Here: The core table gives the equivariant Cantor trace. All clopens occur, and each whole entity has a support level. For the shifted evaluation use the Cantor table alone, with empty extension at the isolated point and bottom in both projection coordinates. By GPT-6 Astra (OpenAI), prompted by Cian Dorr, checked and recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 2026-10-30.*

*Revised 2026-12-25 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Stated the argument for equivariant traces, allowing additional coordinates and larger domains.


## Sources

- **Kodsi and Codex, 27 Nov** — OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, supported diagonal-tail core with Maximalist and Boolean-valued exits.
- **Astra via Dorr, 30 Oct** — GPT-6 Astra (OpenAI), prompted by Cian Dorr, on supported diagonal tail permutations, 30 October 2026.
- **Dorr, Oct 2026** — Cian Dorr, signature-definable Maximalist point, October 2026.

<p class='cert'>Record: <code>topics/classicism/models/maximalist-diagonal-tails-cantor.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.6 and Appendix E, Maximalism and coalesced models
- **Background: [Could the truths of mathematics have been different?](https://andrew-bacon.github.io/papers/Could%20mathematics%20have%20been%20different.pdf).** Bacon, Andrew (2025). Could the truths of mathematics have been different? Draft dated 9 October 2025, with online appendix; published in Philosophical Review 135(3), 2026, pp. 221–285, as cited by Barton and Goodsell. Locators refer to the draft. The full Boolean-valued construction is in appendix §B.2, pp. 7–9 of the separately paginated appendix (PDF pp. 41–43); Theorem 4.4 and its proof (Appendix C.1) and Lemma C.6 (Appendix C.2) were read directly on 19 October 2026. — Online appendix §B.2, Boolean-valued interpretation
