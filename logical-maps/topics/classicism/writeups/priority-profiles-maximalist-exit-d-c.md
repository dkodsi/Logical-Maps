# A closed-term atom split at a maximalist exit

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Use [[priority-profiles-maximalist-exit]] at $\Sigma=\{d^e,c^{et}\}$, with $c$ full
at the intermediate root. The priority omission argument and the maximalist component
give Finite Weak Inextensibility and signature Possibility+ at this very signature.
Write $D$ for the fixed whole coordinate [[coalesced-definable-root-signature]].
A proposition there has an arbitrary current truth value and a closed sentence
describing its component rows.

Let $B(q)$ say that $q$ differs from $\bot,\top$, that every proposition equals one of
$\bot,\top,q,\neg q$, that every individual is $d$ and that $c$ holds of every individual.
Put $p=\exists q^t\,\Box B(q)$. The sentence
$$
p \land \exists y^t\bigl(\neg(p\le y)\land\neg(p\le\neg y)\bigr)
$$
is consistent. Take the full two-point S5 model with one arrow between any two points,
one individual and $c$ everywhere full. A singleton truth set witnesses both the
four-element condition and the split. The component family thus includes a point
satisfying the displayed sentence.

For every closed signature sentence $s$, C proves either $p\le s$ or $p\le\neg s$.
To see this, work below a witness of $\Box B(q)$. Both values of $q$ are always
attainable further on. At each target represent individuals by one index and a relational
type by all tables from tuples of argument indices to pairs of bits, indexed by the
current value of $q$. The tables are finite. Give each a term with parameter $q$
using equality cases on its inputs and the appropriate Boolean combination of $q$.
Inductively the representatives are distinct, since a differing bit is observable at
some continuation. They exhaust the domain, since application to each tuple of
representatives gives one of the four propositions, with that equality preserved at
all continuations. The lower-type induction covers even arguments supplied there.
Thus quantification reads the full finite table domain, and necessity tests both
points. The interpretation of $d,c$ is fixed. Interchanging the two points and
permuting the tables accordingly preserves all closed signature sentences.
Their truth is consequently uniform across these cones. Apply completeness for C.

Now take $W$ with empty priority profile and $D$-coordinate $(\mathrm{false},p)$.
It is nonzero by the chosen component. Any root proposition has some closed sentence
$s$ in that coordinate. The proved decision for $s$ gives $W\le Z$ or $W\le\neg Z$
for that proposition $Z$, because all other rows of $W$ are empty. Thus $W$ is an
atom. At the chosen exit its image is $p$, split by a local $y$. The universal
decision condition fails there, so $W$ is not a strong atom.

## A countable family with no join before the exit

OpenAI API researchers and OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

The root itself fails Countable Boolean Completeness at $t$. The following direct argument adapts the [marked profiles](marked-priority-profiles.html) construction and uses only the priority part. Use the sets $B_k=\{2^k(2m+1)-1:m\in\mathbb N\}$. For any $C$ the priority profile $P_C$ starts with an empty live stack, ignores higher priorities, pushes $n$ at $H_{0,n}$ and pops at $R_0$, dying on an empty pop. Test for a live singleton stack with label in $C$. Matched pushes and pops restore the stack. Put bottom in the whole exit coordinate.

The family $\{P_{B_k}:k\in\mathbb N\}$ and the graph sending $P_{B_k}$ to the local Frege numeral $\bar k$ at $(tt)t$ have constant priority tables and bottom exit coordinates. The lifts are distinct by the first-entrance bits. Induction puts the numerals in every inductive field and identifies each with the test for the corresponding finite size. Finite sets of lifts distinguish them, giving countability relative to $t$.
Given an upper bound $p$, its first-entrance bits are true at cofinitely many labels in each $B_k$. Take the least such label $n_k$ in each and put $D=\{n_k:k\in\mathbb N\}$. Then $p\land\neg P_D$ is strictly smaller, since every broad tree retains some $H_{0,n_k}$. It still bounds each $P_{B_k}$, since for that comparison one can prune the push $H_{0,n_k}$ at every node. The exit coordinates impose no further condition.
