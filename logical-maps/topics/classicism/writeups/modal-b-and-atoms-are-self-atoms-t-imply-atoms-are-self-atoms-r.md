# B carries the principles about propositional atoms to all relational types

B is used in the form $\Diamond\Box p\to p$, and only without a box.

**Lemma.** Assume B. If $w^t$ is a self-atom and $w\le\exists X$, then there is a tuple $\bar b$ with
$\Box(w\to X\bar b)$, and $C:=\lambda\bar x\, .\,w\land\bar x=\bar b$ is a self-atom that entails $X$. If $w$ is a
strong atom, so is $C$.

*Proof.* Put $Y:=\exists\bar x\, .\,\Box(w\to X\bar x)$. Necessarily, if $w$ is true, then some $\bar a$ has $X\bar a$,
and the true atom $w$ entails this truth ([[true-atoms]]). So $\Box(w\to Y)$. Also $\Box(Y\to\Box Y)$ by 4. As
$\Diamond w$, we have $\Diamond\Box Y$, and $Y$ follows by B. Let $\bar b$ be a witness. Then $C\le X$, and
$C\ne\bot$. Necessarily, if $w$ entails $Z\bar b$ or $\neg Z\bar b$, then $C$ entails $Z$ or $\neg Z$. So $C$ is
necessarily an atom whenever $w$ is. Hence it is a self-atom, and a strong atom if $w$ is. $\square$

**Atoms are self-atoms.** Suppose this holds at $t$, and let $X^{\bar\sigma t}$ be an atom. Then $\exists X$ is
an atom ([[atom-instance-proposition]]), so a self-atom. The lemma, with $w=\exists X$, gives a self-atom
$C\le X$. Since $X$ is an atom, $C=X$. $\square$

In the same way, B carries each of the following from type $t$ to all relational types: Atoms are strong atoms;
Self-Atomicity; and Strong Atomicity. For the last two, given $X\ne\bot$, apply the lemma to a self-atom or a
strong atom that entails $\exists X$.

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 25 December 2026.
