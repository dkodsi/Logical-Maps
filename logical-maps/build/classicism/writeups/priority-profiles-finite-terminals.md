# Priority profiles with finite terminals

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

Work in ZFC. We give two models, using the same priority root with different additional coordinates.

* Countably many full one-world terminals over one individual give Mathematical Possibilism, Arithmetic Necessitism, necessary Finite Weak Inextensibility and failure of Finitude.
* One exit to a signature-definable component gives Possibility+ in the entire signature together with local Finite Weak Inextensibility.

## The common root

Use the [priority profiles](priority-profiles.html) with the following modification, as in the [graded exit construction](priority-profiles-graded-exit.html). All components use the same nonempty individual domain as the root at their distinguished points. Priority moves and projection to these points leave individuals unchanged. The choices of components below allow these identifications.

Priority words use letters $H_{i,n},R_i$ of index $i$, with $i,n\in\mathbb N$. At relational type $\sigma_1\cdots\sigma_k t$, let $D$ be the product of the already enlarged root argument domains, a singleton if $k=0$. Take as each root entity a pair
$$
 ([p],(x_d)_d)
$$
of a priority profile class on $D$ and an arbitrary whole entity of that type from each component $d$. The profile $p$ gives a subset of $D$ at each word. Write $p_w(v)=p(wv)$. At every residual $q=p_w$ require a finite cutoff above which each letter fixes $q$, also $q_{H_{i,n}R_i}=q$ and $q_{H_{i,n}L}=q_{H_{i,n}}$ for every letter $L$ of index greater than $i$. These are raw identities. Identify profiles agreeing on a broad tree, containing the empty word, closed under prefixes and retaining at each node every return and, separately for each $i$, all but finitely many entrances $H_{i,n}$. Whole entities agree just when the classes and all extra coordinates agree. A priority shift of raw representatives shifts only their first coordinates. Read current extensions at the empty word. All current subsets are available by constant profiles.

Here are the term checks for the enlarged domains. For a finite raw environment $a$, any rule on its shifted classes $[a_w]$, including the unchanged extra coordinates, gives an admissible profile. Cutoffs combine by finite maximum and the raw identities hold on the tuple. Finite intersections and continuations of broad trees are broad, so equivalent parameters have identical shifted classes on a common broad tree. At each word, application takes the current operator slice at the operand's value there and abstraction gives the body extension on **every** argument at the shifted environment. The entire extension is covered by the same parameter tree. Current Boolean tests and quantifiers are classical and singleton current predicates distinguish unequal entities. In coordinate $d$ evaluate the term in the component on the projected parameters, using all its own arguments and quantifiers. Interpret names as specified below. Concatenation gives shift compatibility and hence substitution, with $\beta$ and $\eta$ verified at each word and by the component interpretations. Thus H holds. H-equivalent formulas agree at all shifted assignments and on all argument tuples, and their abstracts are identical in every component by C there. This proves Logical Equivalence and C.

In particular, a box requires truth on a broad tree and **equality to top of the entire denotation in each component**. At the root a closed pure sentence has constant priority profile. The extra coordinates can still defeat its necessity.

## Local Finite Weak Inextensibility

The Frege numerals count current finite extensions by induction on zero and successor. The standard numeral values themselves form an admitted inductive extension by current fullness, so the native finite extensions are exactly the externally finite ones. This also covers the empty argument tuple.

Take $F$ with infinite current extension $U$ and $j$ above its cutoff. Every $H_{j,n}$ fixes its profile. On tuple classes the mandatory return $R_j$ induces a map $r$, including all extra coordinates. Choose $b_n\in U$ so that for any fixed raw tuple $a$,
$$
 [a_{H_{j,n}}]\ne b_n\quad\text{eventually}.
$$
Indeed, if $r[U]$ is infinite choose distinct returns, since a hit requires $r(b_n)=[a]$. Otherwise fix an infinite fibre, represent its return by $u$ and choose $b_n$ in that fibre different from $[u_{H_{j,n}}]$. A hit forces $[a]=[u]$, and equivalent raw tuples have eventually identical entrance classes by broad continuation.

Give the tester top in every extra coordinate. Its priority profile uses a stack with base cutoff $j$. Higher letters stutter at a live cutoff, other entrances push their own cutoff, matching effective returns pop, and mismatched effective returns lead to a permanently full state. Output is full except on an exposed frame pushed by $H_{j,n}$ immediately over the base, when it omits $b_n$. These transitions give the three raw laws. For each tuple $a$ prune at each retained base word $w$ exactly the finitely many $H_{j,n}$ with $[a_{wH_{j,n}}]=b_n$. Above an omission frame all higher letters preserve the tuple by the entrance law and nested matched pushes restore it by the return law. Thus every re-exposure uses the tuple that passed originally. Every fixed tuple passes necessarily, including in each component because the tester there is top. Yet all initial $H_{j,n}$ witness failure of inclusion of $F$ in the tester. This proves Finite Weak Inextensibility at the root.

## Countably many finite terminals

Use countably infinitely many full extensional one-world components, each with just one individual. All relational names denote top, and individual names denote the unique individual. At every fixed type the terminal domains are finite by type induction. Every relation at a terminal is finite, so all closed Finite Weak Inextensibility instances hold at every terminal. They hold at the root by the preceding argument, hence are necessary there.

At each type $\sigma$ the terminal number property is nonempty, finite and closed under successor. If $I^*_\sigma$ held, successor on this finite set would be injective while omitting zero, impossible. Thus $\Box I^*_\sigma$ fails at the root for every $\sigma$, establishing [Arithmetic Necessitism](../index.html#principle/arithmetic-necessitism). At the root one may put bottom on the entire priority coordinate and prescribe an arbitrary bit at each terminal. The singleton supports already give infinitely many distinct propositions. Since finiteness counts ordinary current members, the Axiom of Infinity at $t$ holds, refuting Finitude.

For [Mathematical Possibilism](../index.html#principle/forcing-possibilism) use the [singleton ordinal bound](two-colour-multisets-with-a-word-guard.html). At type $\rho=(eet)(et)t$ take the finite set $Z$ of entities using a single Boolean truth table on two bits, the current order and field extensions on the unique individual. A member of $Z$ uses that same rule at every priority word and terminal, and exists by constant profile and independent terminal coordinates. Current fullness supplies a predicate with extension $Z$.

The zero and successor constructors preserve this form, since well-orderhood and the order and field of a strict initial segment use just those two bits and both subsets of the singleton are available throughout. For limits take any rigid family with current members in $Z$. It is the finite disjunction of their haecceities. Persistence gives one inclusion and weak inextensibility applied to that disjunction gives the other, including for the empty family. Each member is fixed at every priority shift and uses its same table at every terminal. Consequently the limit constructor, using well-orderhood and the applications of these members, again has one uniform extensional table. Thus $Z$ is closed under the three constructors, bounding the actual inexact ordinal benchmark by a finite set.

Any infinite current carrier contains a countably infinite subset strictly above this benchmark. Each strictly smaller subset is finite, and its power can be coded on a finite subfield with the full membership graph. Current fullness supplies all such graphs, with one code per extension including all nonrigid presentations. Hence this countably infinite subset is power-closed and the original carrier fails revised smallness. Every qualifying complete Boolean algebra is therefore finite. An algebra with $k$ atoms is isomorphic to the interval below the scalar supported on exactly $k$ terminals with bottom priority component. Indeed entailment is coordinatewise, so that interval is precisely the powerset of those $k$ terminals. The trivial case uses bottom. Every graph of the required isomorphism is available at the root.

### Two-hat necessity at the root

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026,
adapting the [priority-profile parity example](priority-profiles.html)
to the finite terminals.

Write $b(w)$ for the number of letters $H_{0,n}$ of all columns in
$w$ minus the number of letters $R_0$. Call $w$ live if $b$ is
nonnegative on every prefix. Define three propositions at the root.

| Proposition | Priority bit at $w$ | Every terminal bit |
| --- | --- | --- |
| $a$ | $b(w)$ is even | true |
| $q$ | $w$ is live and $b(w)=0$ | false |
| $v$ | $w$ is live | false |

All three are true at the empty word. Positive-index letters have no
effect, and inserting $H_{0,n}R_0$ preserves the balance and liveness
even with any subsequent suffix. Thus the profiles obey the raw laws
with cutoff zero at every residual.

We show $q$ witnesses $\hat{\hat\Box}a$, so we need
$\Box(\Diamond_{\ne}q\to a)$. At any word $w$ where $a$ is false,
take $v$ **fresh** in the inner existential for $\Box_{\ne}\neg q_w$.
If $q(wu)$ is true then $w$ was live with positive odd balance, so
$b(u)=-b(w)<0$. From its own starting point $u$ is dead, and remains
dead under every continuation. Thus $v_u=\bot$, including all its
terminal coordinates. Hence $\Diamond v\to\neg q_w$ holds at every
priority continuation and at each terminal, where $v$ is false.
This proves $\Box_{\ne}\neg q_w$ and excludes $\Diamond_{\ne}q_w$.
The outer implication now holds on the entire priority tree and also
at each terminal, where $a$ is true.

In contrast, for any currently true $x$ and any raw representative,
the residual after $H_{0,n}$ is nonbottom. Its mandatory $R_0$
continuation restores the initial true bit. Thus $\Diamond x\to a$
fails at every such entrance. No broad tree can omit all of them.
This refutes $\Box_{\ne}a$ for every allowed signature at this root.

## Variant with a maximalist exit

Replace all terminals by a single coordinate from the [signature-definable coalesced root](coalesced-definable-root-signature.html) for the desired signature. Use its individuals and individual names at the new root. Give the relational names their old whole denotations in that coordinate and constantly full priority extensions. The local tester proof is unchanged.

Take a formula eligible for Possibility+ in $\Sigma$ and an eligible tuple of individuals. Its inequalities are unchanged at the component. That component satisfies Possibility+ by the cited construction, so the formula there has nonbottom denotation. The new root denotation has this same coordinate, hence is nonbottom as well. This proves signature Possibility+, including the empty tuple, and therefore pure Possibility+ and both Maximalism schemata. Only local Finite Weak Inextensibility is claimed in this variant.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
