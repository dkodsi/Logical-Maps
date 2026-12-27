# Symmetric paired sites with entrances to interpretations of Σ

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi.</p>

## Package

- **Truths are 5-necessary.** Every truth is 5-necessary: necessary under every S5 operator.
- **Two-hat necessities are ND-necessary.** Whatever is two-hat necessary is ND-necessary: the distinctness-preserving modality agrees with its hat.
- **BF.** The Barcan Formula at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Atomlessness.** Atomlessness in the displayed closed propositional formulation.
- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **¬ 5-necessities are two-hat necessary.** Whatever is 5-necessary is two-hat necessary.
- **¬ Truths are two-hat necessary.** Every truth is two-hat necessary.
- **¬ Relational Choice.** Every serial binary relation has a functional subrelation.
- **¬ Boolean Completeness (type t).** Every property of propositions has a greatest lower bound.

## Definition

The core is built from paired [[words-and-coefficients|index points]], in the manner of Dorr's [[paired-individuals-two-object]]: at W the index points form countably many disjoint pairs and V adds one singleton block. Use all block maps in one coordinate, with equivariance under every target block permutation as in [[symmetric-paired-sites-at-w]]. Evaluate at W. The index points only support relational tables; the individuals are those of the old components, and core arrows act identically on them. From every core object add [[loops-and-returns|absorbing]] [[roots-and-entrances|entrances]], with all their old continuations, as follows. Use a locally constant section over Cantor space of copies of [[coalesced-pinned-interpretations-root]] for the given signature, acting identically on individuals. Use top for the core rows of relational names. There are no Stone terminals. There are no further entrances. A core relational value has a table of [[core-and-stages|extensions at core arrows]] with a finite [[pins-and-supports|pin]] of source index points, together with its whole values at the entrances. Every such table is admitted, except that with the symmetric core it must also be equivariant under the symmetries of the target. Core transport precomposes the table and fixes the entrance values. At each copy of an old model a constant keeps its interpretation there, and its extension is the same at every core arrow. With the cores that are not symmetric there is one constant, of type $t$, and its value at any further entrances is constant.

*A member of the group Paired index points with absorbing entrances, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Truths are 5-necessary. Fails 5-necessities are two-hat necessary, Truths are two-hat necessary, Relational Choice.

A surviving pin extends to a permutation. Unused doublets give the two-hat counterexample and prevent an invariant choice from all pairs.

*Write-up: [paired-sites-with-barcan](paired-sites-with-barcan.html). Address: `symmetric-paired-sites-with-cantor-entrances#symmetric`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Two-hat necessities are ND-necessary.

The write-up proves this for the core without entrances. Let $p$ be two-hat necessary at $W$: some true $q$ is such that necessarily, if $q$ is ND-possible then $p$. Let $N$ be a finite union of blocks that is a pin of $q$, and let $r$ be true at the core arrows from $W$ to itself that are injective on $N$, and false at every other core arrow and at every entrance. It is true at $W$. It is enough that wherever $r$ is possible $q$ is ND-possible, since then $r$ is a truth that makes $p$ ND-necessary. As $r$ is false at the entrances and ever after them, it is possible only after a core arrow $h$ from $W$ to $B$ that is injective on $N$, and so sends the pairs in $N$ onto different pairs of $B$. Let $s$ be any truth at $B$, with a finite union of blocks $T$ as a pin at the core arrows. Let $k$ from $B$ to $W$ undo $h$ on $h[N]$, send the other pairs in $T$ to different pairs outside $N$, and send the singleton block, if it is in $T$, into yet another pair. Then $kh$ agrees with the identity on $N$, so $q$ is true at $kh$. And some arrow $v$ from $W$ to $B$ undoes $k$ on $T$, collapsing the pair that received the singleton; $vk$ agrees with the identity on $T$, so $s$ is true again after $v$. So for every truth $s$ at $B$ there is a later arrow where $q$ is true and $s$ is possible: $q$ is ND-possible at $h$. All the arrows used are core arrows, so the entrances make no difference.

*Write-up: [symmetric-paired-sites-and-truth-necessity](symmetric-paired-sites-and-truth-necessity.html). Address: `symmetric-paired-sites-with-cantor-entrances#two-hat-guards-at-the-pairs`. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*

### Holds BF.

Lift each core witness by inverting an embedding on its pin. A constant section lifts an old witness after using Barcan at the old root.

*Write-up: [paired-sites-with-barcan](paired-sites-with-barcan.html). From the group *Paired index points with absorbing entrances*, shared argument `paired-sites-with-absorbing-exits#cantor-lifts`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Fails Boolean Completeness (type t).

Alternate disjoint clopen cylinders converging to one point. Local constancy at that point prevents a least upper section.

*Write-up: [paired-sites-with-barcan](paired-sites-with-barcan.html). From the group *Paired index points with absorbing entrances*, shared argument `paired-sites-with-absorbing-exits#cantor-gap`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Atomlessness.

Split a core occurrence by collapsing a fresh doublet and a nonzero section on two clopen patches.

*Write-up: [paired-sites-with-barcan](paired-sites-with-barcan.html). From the group *Paired index points with absorbing entrances*, shared argument `paired-sites-with-absorbing-exits#cantor-splitting`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*

### Holds Possibility+ (signature Σ).

At the entrance to the signature-definable point the individual carrier and named individual values are preserved. Every eligible tuple retains its old possibility witness by composition, including the empty-tuple instances. With the descriptor family, the complete old components witness each eligible individual tuple; with the Cantor copies, each old entrance preserves the individual tuple and public signature interpretation.

*Write-up: [stone-terminals-paired-sites](stone-terminals-paired-sites.html). From the group *Paired index points with absorbing entrances*, shared argument `paired-sites-with-absorbing-exits#inherited-possibilities`. By OpenAI Codex (GPT-6.2 Astra), prompted by Daniel Kodsi, 2026-11-26.*

### Holds Possibility+ (signature Σ).

Let $P$ be a formula of the language of Σ, consistent with C(Σ), and let $\bar x$ be distinct individuals at the evaluation point, all distinct from the individuals denoted by constants in $P$. The individuals to which they are carried are again distinct from one another and from those the constants of $P$ denote there. So by Possibility+ (signature Σ) at that point $P$ is possible of them there, and hence of $\bar x$ at the evaluation point. The empty list is included.

*General argument `arguments/entrance-to-possibility-plus`. It requires that Some arrow, or some exit to another model, leads from the evaluation object to a point at which Possibility+ (signature Σ) holds when each constant of Σ is interpreted by the entity to which its denotation is carried. It carries distinct individuals to distinct individuals, and whatever is possible there of the entities carried there is possible of the original entities at the evaluation point. Here: Each entrance to the old point, where Possibility+ (signature Σ) holds, is the identity on individuals and preserves what every constant denotes. By Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Symmetric paired sites with Cantor entrances, 25 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/symmetric-paired-sites-with-cantor-entrances.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — Appendix D, action models
- **Background: The Bounds of Possibility.** Dorr, Cian, John Hawthorne, and Juhani Yli-Vakkuri (2021). The Bounds of Possibility. Oxford University Press. Appendix D, Narrower Modalities in Higher-Order S4, pp. 400–409; locators follow the OUP corrected proof dated 9 May 2024. Its background logic HS4 (a primitive S4 operator over higher-order logic) is read into C by interpreting the primitive box as $\lambda p\, .\,p=\top$, under which every theorem of HS4 is a theorem of C. — Appendix D, Barcan for 5-necessity
