# Clopen exits to Fitelson bases [cofinite priorities]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Package

- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **□Modalized Relational Choice.** Necessarily, every necessarily serial relation is entailed by a necessarily functional relation.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **Well-Ordering.** Every type, including e, is well-ordered by some relation.
- **Truths are ND-necessary.** Every truth is ND-necessary, that is, necessary under the distinctness-preserving modality.
- **Finite Weak Inextensibility.** Every weakly inextensible relation, including a proposition, is finite.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **¬ Modal Well-Ordering.** Every type, including e, has a relation that is necessarily a well-order of it.
- **¬ Countable Boolean Completeness (type t).** Every countable property of propositions has a least upper bound, where a property is countable relative to a type $\sigma$ when it injects into the finite cardinalities of properties of type $\sigma$; one instance for each $\sigma$.

## Definition

Some models are given, the *bases*. Above them there is a level for each positive integer. A level has an arrow to a copy of each base and of each earlier level for every point of Cantor space. The transports of an entity along such a family of arrows must be locally constant: the same throughout each of finitely many clopen sets. An individual consists of nothing but these transports; a relational entity has in addition an extension at the arrows within its own level, chosen independently of the transports.

Any finite list of instances of Possibly Witnessed Possibility holds at a high enough level under a suitable interpretation of Σ: the constants act as the required witnesses on disjoint clopen sets of arrows. The model is obtained by compactness. It satisfies all these instances, and every closed pure sentence true at all the levels. It is not itself an [[action-model|action model]], because the bases are not.

The bases are models of the kind of [[realizability-two-stack-bottoms]]: for each closed pure sentence true in some such model, there is one in which it is true. At each later level, actual extensions and those at the arrows within a level are as in [[ordinal-priority-cofinite-full]]: an entity has a set of tuples for each pair of a countable ordinal and a natural number, constant from some ordinal on, and changing the sets for finitely many numbers at each ordinal makes no difference.

*A member of the group Clopen exits, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds Possibly Witnessed Possibility, □Modalized Relational Choice, □Axiom of Infinity (type e). Fails Modal Well-Ordering.

The clopen prescriptions realize finite witness demands. Combine the choices on the ordinary rows and on the whole exit components. The bases retain individual infinity and prevent a modal well-order.

*Write-up: [return-series-witnesses](return-series-witnesses.html). Address: `clopen-exits-fitelson-free-construction-priorities#common`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Holds Well-Ordering, Truths are ND-necessary, Finite Weak Inextensibility, □Atomlessness.

Clopen patches realize finite witness demands. Rowwise and componentwise selection gives necessary modalized choice. Splitting removes atoms, and high-priority omissions bound weakly inextensible relations locally. Transversal obstructions persist at the bases.

*Write-up: [return-series-witnesses](return-series-witnesses.html). Address: `clopen-exits-fitelson-free-construction-priorities#priorities`. By GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, 2026-12-24.*

### Fails Countable Boolean Completeness (type t).

Let $F$ be the property whose actual extension is $\{p_0,p_1,\dots\}$. The relation given with it maps its instances one to one into the numerals, so $F$ is countable. Let $z$ be any upper bound of $F$, that is, a proposition entailed by every $p_n$, and let $r$ be a proposition compatible with $z$ and incompatible with every $p_n$. Then every $p_n$ entails $z\wedge\neg r$, which is therefore an upper bound; and $z$ does not entail it, since $z$ is compatible with $r$. So no upper bound is least.

*General argument `arguments/countable-family-without-join`. It requires that At the evaluation object there are pairwise distinct propositions $p_0,p_1,\dots$ such that every proposition there entailed by all of them is compatible with some proposition $r$ that is incompatible with each of them. Some property in the domain has $\{p_0,p_1,\dots\}$ as its actual extension, and some relation in the domain has as its actual extension a pairing of these propositions with numerals of some type, different propositions being paired with different numerals. (Where a model is obtained by compactness, this is asked of the models it is obtained from: no constant of Σ occurs in the principle.) Here: At each level above the bases take the family of arrows to the copies of one base, and let $p_n$ become the top proposition along those whose point begins with exactly $2n$ zeros, and be false elsewhere. Transports along the family are locally constant, so a proposition $z$ entailed by every $p_n$ becomes top along all those whose point begins with $m$ zeros, for some $m$. Let $r$ become top along those whose point begins with exactly $2m+1$ zeros, and be false elsewhere. Extensions within a level are independent of the transports, so the property and the pairing with numerals are admitted. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; this formulation, Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 2026-12-26.*


## Sources

- **OpenAI via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI) via Codex and the API, prompted by Daniel Kodsi, A single extension for witnesses to possibilities, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/models/clopen-exits-fitelson-free.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
- **Background: [Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Relational_Choice_without_Transversal_Choice_in_C.pdf).** Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI). Relational Choice without Transversal Choice in C. Note of 23 December 2026. — Theorem 1
