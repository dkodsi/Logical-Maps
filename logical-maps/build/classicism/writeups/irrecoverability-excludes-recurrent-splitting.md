# Irrecoverability and the two-hat comparison

Assume [[irrecoverability|Irrecoverability]] and [[self-atomicity-t|Self-Atomicity]] at $t$. Use $N=\Box_{\ne}$, $D=\Diamond_{\ne}$, and $G,L,\Theta$ and the claims (1) and (2) of the
[[irrecoverability-and-barcan-t-imply-necessary-irrecoverability|common proof]]. Let $H$ be $\forall a\, .\,a\to NDa$, which is equivalent
to the claim that two-hat necessities are ND-necessary. By Self-Atomicity, there is
[[self-atomicity-t-implies-necessary-actuality|a true atom]] $w$, and
[[self-atomicity-t-implies-two-hat-implies-nd|$H$ is true]]. So $w$ is
[[actuality-and-two-hat-implies-nd-imply-strong-actuality|strong]]. And $NDw$, by $H$: some truth $t$ has $\Box(\Diamond t\to Dw)$, and
$w\le t$, so $\Box(\Diamond w\to Dw)$.

**$\Theta$ is true.** Let $p$ be any proposition. Necessarily, suppose $L(p)$. By (1), $\Diamond w$, and so $Dw$. Since $\neg G(p)$, some
truth $q$ has $\Diamond(p\land\Box\neg q)$. As $\Box(p\to L(p))$, (1) gives $\Diamond(\Diamond w\land\Box\neg q)$, and so
$\Diamond(w\land\neg\Diamond q)$. But $Dw$ gives $\Diamond(w\land\Diamond q)$. So $w$ entails neither $\Diamond q$ nor its negation.
Since $w$ is a strong atom, that is impossible. So $\Box\neg L(p)$.

**$H$ is necessary.** Suppose not. By Self-Atomicity some self-atom $a$ entails $\neg H$. Necessarily, suppose $a$. Then $a$ is a true
atom, and $NDa$ by $\Theta$ and (2). For every truth $b$, $a\le b$, and so $NDb$. So $H$. Hence $a$ entails $H$ as well as $\neg H$, though it is
possible: a contradiction. $\square$

In particular [[necessary-strong-actuality|Strong Actuality is necessary]], by
[[self-atomicity-t-implies-necessary-actuality|□Actuality]] and
[[necessary-actuality-and-necessary-two-hat-implies-nd-imply-necessary-strong-actuality]]. The [[central-entrance|central entrance]] shows
that □Irrecoverability does not follow.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 25 December 2026. Restated in the object language by Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 26 December 2026.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
