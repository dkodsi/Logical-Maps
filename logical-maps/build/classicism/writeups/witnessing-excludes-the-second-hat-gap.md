# Two applications of witnessing to Irrecoverability

These are proofs in C. Use $N=\Box_{\ne}$, $D=\Diamond_{\ne}$, and $G,J,L,\Theta$ from the
[[irrecoverability-and-barcan-t-imply-necessary-irrecoverability|common proof of (1) and (2)]]. Let $R$ be a relational constant, and
let $c$ be its existential closure, or $R$ itself if it is of type $t$. Every proposition $p$ is the existential closure of
a relation of the type of $R$, the one that is constantly $p$ ([[existence-r|Existence]]). So for a pure formula $P(x^t)$, Witnessed
Possibility gives $\exists x\, .\,P(x)\to\Diamond P(c)$.

**Irrecoverability and Witnessed Possibility imply $\Theta$.** Suppose $\Diamond L(p)$ for some $p$. By Witnessed Possibility, for the
formula $\Diamond L(x)$, $\Diamond\Diamond L(c)$, and so $\Diamond L(c)$. By Witnessed Possibility again, for the formula $\Box x$ and
the witness $\top$, $\Diamond\Box c$. Since $\Box(\Box c\to J(c))$, $\Diamond J(c)$ is true. So by (1),
$\Box(L(c)\to\Diamond\Diamond J(c))$. But $\Box(L(c)\to\Box\neg J(c))$: a contradiction. $\square$

By (2) and T, then, $\forall a\, .\,a\to NDa$, which is equivalent to the claim that two-hat necessities are ND-necessary.

**Logical Necessity and Irrecoverability imply McKinsey.** Suppose $\Box\Diamond p$ and $\Box\Diamond\neg p$. We may suppose that $p$ is
true, since otherwise we can take $\neg p$ instead. By Irrecoverability, $\Diamond(p\land G(p))$. Given $p\land G(p)$, every truth $q$
has $\Box\Diamond q$: necessarily, $\Diamond(\neg p\land\Diamond p)$, and so $\Diamond\Diamond q$ by $G(p)$. So [[modal-b|B]] is
possible. But Logical Necessity rules this out. It implies No Pure Contingency
([[logical-necessity-r-implies-no-pure-contingency-r]]), so that B, a closed pure sentence, is true if it is possible; and it implies
Witnessed Possibility ([[logical-necessity-r-implies-witnessed-possibility-r]]), which is incompatible with B
([[modal-b-implies-signature-b-r]], [[signature-b-and-witnessed-possibility-incompatible]]). $\square$

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026, including the use of (1) and (2).
Restated in the object language by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 26 December 2026.

For models of the principles discussed here see [Sections, involutions and the 5-necessity test](sections-and-involutions.html).

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
