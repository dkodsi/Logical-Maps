# Self-atoms are atoms (type t) and Witnessed Possibility imply the Axiom of Infinity (type t)

Suppose the Axiom of Infinity fails at $t$. Then Actuality holds ([[finitely-many-truths]]). We show that this is
incompatible with the premises.

Let $K$ be the closed pure sentence saying that every self-atom at $t$ is an atom and that there are at least five
propositions. It is true: Witnessed Possibility implies the
[Infinity Schema at $t$](witnessed-possibility-implies-infinity-schema-t.html). Let $c$ be a relational constant, and let $p$ be the proposition
that $c$ is instantiated, or $c$ itself if it is of type $t$. Put
$$
A:=K\land p\land\operatorname{Atom}(p),\qquad B:=K\land\neg p\land\operatorname{Atom}(\neg p).
$$

**Both are possible.** Let $a$ be a true atom. The relation of the type of $c$ that is constantly $a$ is instantiated just in
case $a$, necessarily so. So it witnesses the pure formula corresponding to $A$, and the relation constantly $\neg a$ witnesses the
one corresponding to $B$. Apply Witnessed Possibility to each.

**Necessarily, if $A$ then $A=p$, and if $B$ then $B=\neg p$.** If $A$ is true, it is a non-bottom proposition that entails the atom
$p$. The same goes for $B$. So each of $A$ and $B$ is necessarily an atom if true.

**Necessarily, if $A$ then $\neg\Diamond B$, and if $B$ then $\neg\Diamond A$.** Suppose $A$ and $\Diamond B$. Then $p=A$, and necessarily
so. So it is possible that $B$ and $p=A$. Given that, $\neg p$ is an atom. And $p$ is $\bot$ or a self-atom, since $A$ is
necessarily an atom if true; so by $K$ it is $\bot$ or an atom. But every proposition $r$ is
$(r\land p)\lor(r\land\neg p)$, and there are at most two propositions of either form, so there are at most four
propositions, contrary to $K$. The other half is the same with $p$ and $\neg p$ exchanged.

**Contradiction.** So necessarily, if $A\lor B$ is true, it is identical to whichever of $A$ and $B$ is true, and is an atom. So
$A\lor B$ is a self-atom, and hence an atom. But $A$ and $B$ are possible and incompatible, so $A$ is neither $\bot$ nor
$A\lor B$. $\square$

One relational constant is enough for this argument. With two names for propositions there is a shorter one, in the last section of the write-up for
[[possible-witnessing-and-strong-self-atoms]].

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026. Restated in the object language by Claude Opus 5.6
(Anthropic), prompted by Cian Dorr, 25 December 2026.
