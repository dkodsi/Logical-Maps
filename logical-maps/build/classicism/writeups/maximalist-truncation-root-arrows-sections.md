# A maximalist entrance with stabilization [converging sections]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 25 December 2026.</p>

## Package

- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.
- **Axiom of Infinity (type e).** There are not finitely many individuals. No finite cardinality holds of the universal property, so the domain of the type cannot be exhausted by finitely many steps from the empty property.
- **¬ Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a inextensible one.

## Definition

The one old component is the model of [[coalesced-definable-root-signature]], with evaluation point $V_0$, for a signature that extends Σ by infinitely many new constants of each type. Let $D$ be its set of individuals, and let $d_0,d_1,\dots$ be distinct elements of $D$ not named in Σ. The new root also has the individuals $D$. Evaluate at the new root.

The components are those of the construction above.

The arrows out of the root are described at the end; none returns to it from $V_0$.

The condition on the entities of the root is given there too.

The constants of Σ keep their values at $V_0$.

The new root $W$ has only its identity as a loop, one entrance to $V_0$ fixing the individuals $D$, and entrances $h_n:W\to V$ ($n\in\mathbb N$) to a further object $V$, which has a return $k:V\to W$ with $kh_n=1$. The individuals of $V$ are $D\times\{0,1\}$; $k$ forgets the bit, and $h_n$ adds the bit $1$ to $d_n$ and $0$ to the others. A relation at $W$ has an arbitrary actual extension, extensions at the $h_n$ that are the same for all but finitely many $n$, and any whole value at $V_0$; a relation at $V$ is an arbitrary actual extension together with a relation at $W$.

*A member of the group Coalesced sums, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibility+ (signature Σ), Transversal Choice. Fails Inextensible Comprehension.

The identity entrance preserves the old possibility witnesses. Full current extensions give Transversal Choice. For Inextensible Comprehension, tests at the new sites would force a sequence of images incompatible with stabilization.

*Write-up: [maximalist-truncation-root](maximalist-truncation-root.html). Address: `maximalist-truncation-root-arrows-sections#common`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Strong Actuality.

The proposition true just at the root's identity goes along each $h_n$ to the proposition true just at the common return $k$, since $k$ is the only arrow out of $V$ that gives the identity after $h_n$; there it is an atom. At the old entrance it becomes $\bot$.

*Write-up: [maximalist-truncation-root](maximalist-truncation-root.html). Address: `maximalist-truncation-root-arrows-sections#sections`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds Axiom of Infinity (type e).

At the new root there are infinitely many individuals, $d_0,d_1,\ldots$ among them, and every set of tuples is an actual extension. So some property holds there of exactly the numerals $\mathbf 0_e,\operatorname{Suc}_e\mathbf 0_e,\ldots$. It holds of $\mathbf 0_e$ and is closed under successor, so every finite cardinality is a numeral, and holds only of properties with finite extension. So none holds of the universal property of individuals.

*Address: `maximalist-truncation-root-arrows-sections#infinitely-many-names`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds Possibility+ (signature Σ).

Let $P$ be a formula of the language of Σ, consistent with C(Σ), and let $\bar x$ be distinct individuals at the evaluation point, all distinct from the individuals denoted by constants in $P$. The individuals to which they are carried are again distinct from one another and from those the constants of $P$ denote there. So by Possibility+ (signature Σ) at that point $P$ is possible of them there, and hence of $\bar x$ at the evaluation point. The empty list is included.

*General argument `arguments/entrance-to-possibility-plus`. It requires that Some arrow, or some exit to another model, leads from the evaluation object to a point at which Possibility+ (signature Σ) holds when each constant of Σ is interpreted by the entity to which its denotation is carried. It carries distinct individuals to distinct individuals, and whatever is possible there of the entities carried there is possible of the original entities at the evaluation point. Here: The identity entrance to the old point, where Possibility+ (signature Σ) holds, preserves individuals and what every constant denotes. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Inextensibility, maximality and weak rigidity, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/maximalist-truncation-root.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
