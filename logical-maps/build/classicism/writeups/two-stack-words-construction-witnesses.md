# Two stack bottoms with word parameters [witnessing names]

<p class='cert'>Model — Source: Misc.; produced by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; recorded by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi; checked by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical checks of the interpretation of C, Barcan, modal choice, the transversal failures, the splitting argument and the transfer of Infinity, the two signature interpretations and the modal tests, 24 December 2026, GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, independent mathematical check of the guarded interpretation, ND necessity, the code injection, Barcan and both signature arguments, 25 December 2026.</p>

## Package

- **□Weakly Rigid Weak Rigidity.** Necessarily, being weakly rigid is a weakly rigid property of relations, including propositions.
- **□Truths are ND-necessary.** Necessarily, every truth is ND-necessary. In C this is the identity $\Box_{\ne}=\lambda p\, .\,p$.
- **□Modalized Relational Choice.** Necessarily, every necessarily serial relation is entailed by a necessarily functional relation.
- **□Atomlessness.** Necessarily, every possible proposition has a possible proposition strictly below it.
- **□Axiom of Infinity (type e).** Necessarily, there are not finitely many individuals.
- **□Axiom of Infinity (type t).** Necessarily, there are not finitely many propositions.
- **B for pure sentences.** The B instance for every closed sentence in the pure language.
- **Possibly Witnessed Possibility.** For pure formulas P with free variables among a finite tuple x and distinct matching constants c, a possible witness to P entails that P at those constants is possible. Equivalently, P necessary at the constants is necessary universally.
- **¬ Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.
- **¬ McKinsey.** The McKinsey axiom: whatever is necessarily possible is possibly necessary.

## Definition

Interpretation of Σ: the constants vary with the word, so that whenever a pure condition on them is possible for some entities, some first letter makes the constants satisfy it. For uncountable Σ this needs compactness. The realizability model is chosen, by compactness, so that B holds for pure sentences.

Start from the models $M$ of the valid sentences in [[realizability-two-stack-bottoms]], with a few more program constants. A world is such an $M$. Just one of the two atoms of its four-element Boolean algebra has a certain definable property, given in the write-up; call it $o$. Let $\Box_0A$ say that it is necessary, in the sense used there, that if $o$ has this property then $A$. A *word* is a finite sequence of letters. A letter consists of a countable ordinal, its *level*; a number; a code for one of the bounded sets used there; and a condition, which is a truth test of $M$. A letter may be added at the end of a word only if its condition is true when it is added.

An entity of relational type is a table giving a truth test for each word and each tuple of arguments; an individual is a table for each word and each code. In either case there must be a countable ordinal such that adding a letter of higher level makes no difference to the table, then or later; and the table must always treat arguments that are the same entity alike. (Words, tables and ordinals here are elements of $M$.) Say that $P$ holds *throughout* if there is a condition $Q$ on words, given by an element of $M$, that is $\Box_0$-necessarily true of the empty word and is such that, $\Box_0$-necessarily, whenever $Q$ is true of a word, so is $P$, $Q$ is $\Box_0$-necessarily true of it, and $Q$ is true of every word got from it by adding a letter whose condition is true. Two tables give the same entity if, throughout, they agree on related arguments.

A formula is evaluated at the empty word, and at another word by first shifting its parameters by that word. An arrow from $M$ to $N$ is a function $f$ from the elements of $M$ to those of $N$ together with a word $k$ of $N$, such that whatever holds throughout of some elements of $M$ holds at $k$ of their images in $N$. It takes an entity to the image under $f$ of its table, read from the word $k$ on. So a proposition is necessary if it is true throughout, and this is an [[action-model|action model]]; see [[realizability-models-as-action-models|the proof]]. The evaluation point is a world chosen by compactness.

*A member of the group Realizability models without Transversal Choice, which supplies this definition with the record's settings, and the arguments marked as shared.*

## Arguments

### Holds □Weakly Rigid Weak Rigidity.

A single property can turn into any of countably many others, at letters whose condition is that the new property necessarily has each present instance of a given relation. This shows that a persistent relation that is weakly inextensible remains so throughout, so weakly rigid relations are rigid. In the same way one rigid relation can turn into any of a list of nonempty rigid relations. A second letter that loads an arbitrary tuple before or at the change shows that a property which necessarily has each rigid relation as an instance goes on doing so. So rigidity is a rigid property. All this holds throughout, and gives the stated principle, and [[rigid-rigidity-implies-necessary-barcan|necessary Barcan]].

*Write-up: [two-stack-paths](two-stack-paths.html). Address: `two-stack-words-construction-witnesses#conditional-instructions`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-26.*

### Holds □Truths are ND-necessary.

A code for a realizer supplies a true witness whose continued possibility suffices for the decoder. Keep the witness only while all letters exceed the bound of the original truth, so the shifted truth agrees with the original.

*Write-up: [two-stack-paths](two-stack-paths.html). Address: `two-stack-words-construction-witnesses#truth-codes`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

*Revised 2026-12-26 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Use the failure of the level test as a persistent flag along paths.

### Holds □Modalized Relational Choice.

Use the canonical representative of each property and the auxiliary listing lemma to select a member whenever one exists. A single name for this graph is fixed by every word shift. Its membership law holds in every auxiliary model, hence necessarily. Apply this selector to the property that a necessarily serial relation assigns to each argument and intersect with that relation. This proves Modalized Relational Choice in every model and hence necessarily.

*Write-up: [two-stack-paths](two-stack-paths.html). Address: `two-stack-words-construction-witnesses#choice`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails Transversal Choice.

At each type embed the auxiliary codes, using singleton predicates at $e$. At relational types read the code on the first letter of ordinal zero. A transversal for equality of the coded bounded sets on this image would contradict section 10. By [[transversal-and-relational-choice-imply-transversal-choice]], Transversal fails at each type as well. Both failures hold in every auxiliary model, so the negation of each instance is necessary.

*Write-up: [two-stack-paths](two-stack-paths.html). Address: `two-stack-words-construction-witnesses#transversal`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds □Atomlessness.

Choose a freely enabled letter above the bound of the proposition. Appending it flips the parity of its occurrences and preserves the proposition. Hence each nonzero proposition splits, in every guarded model.

*Write-up: [two-stack-paths](two-stack-paths.html). Address: `two-stack-words-construction-witnesses#splitting`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

*Revised 2026-12-26 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* Use parity on the conditional paths. The unrestricted construction uses occurrence after deleting all letters at or above the bound.

### Holds □Axiom of Infinity (type e), □Axiom of Infinity (type t).

Transfer a nonsurjective injection on the auxiliary codes to their image in each domain, fixing its complement. The graph has a name. By section 12 of the two-stack construction no finite cardinality holds of the full domain. This works in every model and hence necessarily.

*Write-up: [two-stack-paths](two-stack-paths.html). Address: `two-stack-words-construction-witnesses#infinity`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Fails McKinsey.

The last marked bit can always be reset. In the same pure interpretation, the first marked bit can be settled either way, refuting .2 in both settings.

*Write-up: [two-stack-paths](two-stack-paths.html). Address: `two-stack-words-construction-witnesses#first-and-last`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

### Holds B for pure sentences, Possibly Witnessed Possibility.

For each pure existential request use one potential counterexample to its denial per standard program. Give each symbol a level above the bounds of the candidate lists for all requests. An impossibility at the designated constants would rule out the full list inside one auxiliary box. This would rule out the possibility of any witnesses. All pure conclusions of the word construction carry over, including necessary failure of both transversal principles at every type.

*Write-up: [two-stack-paths](two-stack-paths.html). Address: `two-stack-words-construction-witnesses#simultaneous`. By GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 2026-12-24.*

*Revised 2026-12-26 by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi:* With conditional instructions give each symbol its own level so that candidate validity can be tested separately for each type.


## Sources

- **Astra via Kodsi, 24 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Relational Choice and Barcan without Transversal Choice, 24 December 2026. The accompanying write-up includes the modal and all-type strengthenings and the argument for Atomlessness.
- **Fitelson on RC, 23 Dec** — Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI), Relational Choice without Transversal Choice in C, 23 December 2026. See sections 1–11 of the map's write-up of Realizability with two stack bottoms.
- **Fitelson on modalized RC, 23 Dec** — Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI), Modalized Relational Choice without Transversal Choice in C, 23 December 2026.
- **Sun 26 Sep** — Christopher Sun, Transversal and Relational Choice imply Transversal Choice, 26 September 2026.
- **Claude via Fitelson, 23 Dec** — Claude Opus 5.6 (Anthropic), prompted by Branden Fitelson, the argument for Infinity in section 12 of Realizability with two stack bottoms, 23 December 2026.
- **Astra via Kodsi, 25 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Two stacks with a code for a truth, 25 December 2026.
- **Astra via Kodsi, 26 Dec** — GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, Conditional instructions and the two rigidity principles, 26 December 2026. The earlier checks concern the unrestricted word construction.

<p class='cert'>Record: <code>topics/classicism/models/two-stack-words.yaml</code></p>

## Paper references

- **Background: [Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Relational_Choice_without_Transversal_Choice_in_C.pdf).** Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI). Relational Choice without Transversal Choice in C. Note of 23 December 2026. — Theorem 1. Supplies the auxiliary realizability construction and the obstruction to a definable transversal. The word parameters and the Barcan argument are added here.
- **Background: [Modalized Relational Choice without Transversal Choice in C](https://github.com/fitelson/hom-isabelle/blob/ae95a56/Applications/relational-choice/reports/Modalized_Relational_Choice_without_Transversal_Choice_in_C.pdf).** Branden Fitelson, with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI). Modalized Relational Choice without Transversal Choice in C. Note of 23 December 2026. — Theorem 2. The modal choice and transversal results for the original two-stack construction.
- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §3.1, Definition 3.1
