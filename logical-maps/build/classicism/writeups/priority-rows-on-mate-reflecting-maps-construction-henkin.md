# Priority words with mate-reflecting maps [Henkin exits for Σ]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent checks of the Henkin and homogeneous variants, 25 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Possibility+ (signature Σ).** The Possibility+ schema for the fixed nonlogical signature Sigma: for a formula P of L(Sigma) consistent with C(Sigma) whose free variables are the displayed individual variables, if those individuals are pairwise distinct and distinct from every individual denoted by a constant occurring in P, then P is possible. Include the empty tuple.
- **Finite Weak Rigidity.** Every weakly rigid relation, including a proposition, is finite.
- **¬ Finite Inextensibility.** Every inextensible relation, including a proposition, is finite.

## Definition

There is a *main object*. An arrow from it to itself is a function $h$ on a fixed set of points together with a word, a finite sequence of letters that each carry a *priority* $i$ and a *column* $n\in\mathbb N$; functions and words are composed independently. Certain pairs of points are singled out (in one version, ordered pairs), and $h$ may send two points to the two members of such a pair only if they were themselves the two members of one.

An entity of relational type at the main object is given by a table, which assigns to each arrow from this object to itself a set of tuples of entities, the set at the identity being the actual extension. It must be [[pinning|finitely pinned]]: for some finite set of points, the set assigned to a function and a word depends only on the word and on the values of the function on those points. Tables are compared only in almost all columns, as said below, so this is not literally an [[action-model|action model]].

Except in the version with directed edges, the points form a set $D$ that consists of infinitely many *unpaired* points and infinitely many disjoint pairs; these are the pairs singled out. In every version one of the unpaired points is called $s$, and every function $h$ must satisfy $h(s)=s$.

The words and the comparison of tables are those of [[priority-profiles]]: the letters are $H_{i,n}$ and $R_i$, for natural numbers $i$ and $n$; for any one table letters of high enough priority change nothing, $R_i$ undoes an immediately preceding $H_{i,n}$, and immediately after $H_{i,n}$ no letter of priority above $i$ changes anything. Two tables give the same entity when they agree, for all functions $h$ at once, on a *broad tree* of words, which contains the empty word and all initial segments of its members, and with each word its continuations by every $R_i$ and, for each $i$, by all but finitely many $H_{i,n}$. The individuals are the points of $D$, and an arrow moves them by its function. Individual constants denote distinct unpaired points. There is an exit for each formula $P$ and each tuple of individuals for which Possibility+ (signature Σ) demands that $P$ be possible, leading to a Henkin model in which $P$ is true of those individuals. Along with a set of tuples, a table assigns to each arrow an entity of each of these models; the exits are taken before any other arrow.

The evaluation point is the identity at the main object.

*A member of the group Priorities with maps that create no pairs, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibility+ (signature Σ), Finite Weak Rigidity. Fails Finite Inextensibility.

Use bottom at every added coordinate of the infinite property of unpaired points, and top for the two omission tests. This preserves the proof of inextensibility and the local finite bound on weakly rigid relations.

*Write-up: [unpaired-priorities-with-henkin-coordinates](unpaired-priorities-with-henkin-coordinates.html). Address: `priority-rows-on-mate-reflecting-maps-construction-henkin#universal-coordinates`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-25.*


## Sources

- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Henkin and homogeneous variants of paired and unpaired priorities, 25 December 2026.
- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Priority profiles with paired and unpaired individuals, 24 December 2026.
- **Astra via Kodsi, 13 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, priority profiles, 13 December 2026.
- **Codex (New R-to-T) via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Terminal exits on paired priorities, 25 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Finite inextensibility with directed graphs and priority rows, 26 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/priority-rows-on-mate-reflecting-maps.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
