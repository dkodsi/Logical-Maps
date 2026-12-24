# Priority profiles with disagreeing mathematics

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

**Claim.** In ZFC there is one model of C satisfying necessary Finite Weak Inextensibility at all types but failing Necessity of Arithmetic, Necessity of Analysis, Necessity of Second-Order Analysis and Non-contingency of CH. The arithmetic disagreement is at $e$. The analytical and CH disagreements are at $et$. This construction uses the map's priority profiles and the three set-theoretic grounds of *Stone terminals with infinite individuals*, section “Components that disagree”.

The crucial choice is to put a priority model **inside** each ground. Using the ground's ordinary extensional type hierarchy instead would lose necessary Finite Weak Inextensibility.

## The grounds

Write ZC for Zermelo set theory, with Choice in well-ordering form, without Replacement. Use three countable set-sized first-order structures
$$
 M_0\models\mathrm{ZC}+\neg\operatorname{Con}(\mathrm{ZC}),\quad
 M_+\models\mathrm{ZC}+\mathrm{CH}^*,\quad
 M_-\models\mathrm{ZC}+\neg\mathrm{CH}^* .
$$
Here $\mathrm{CH}^*$ says that every subset of $\mathcal P(\omega)$ injects into $\omega$ or is in bijection with $\mathcal P(\omega)$.

For clarity, the metatheory ZFC supplies all three. The rank segment $V_{\omega+\omega}$ satisfies ZC, since the power sets, subsets, finite products and well-orders needed for each of its sets still have rank below $\omega+\omega$. Gödel's second incompleteness theorem applied to this consistent recursive theory gives consistency of the first extension. For the second use the same segment computed in $L$. For the third, forcing with finite partial functions adding $\aleph_2$ Cohen reals is ccc and forces the indicated segment to satisfy ZC and the failure of $\mathrm{CH}^*$. An intermediate family of reals and all relevant function graphs have rank below $\omega+\omega$. A finite proof of contradiction in the ground universe would persist in the forcing extension, so the third theory too is consistent in the ground universe. Completeness and downward Löwenheim–Skolem now give the three structures. No transitivity or external standardness of their natural numbers is required.

## The components

Here are details of the priority construction to specify what is internalized. Its individuals are $\omega$ and all moves fix them. Words are in entrance letters $H_{i,n}$ and returns $R_i$, of priority $i$, with $i,n$ natural numbers. At a relational type with argument product $D$ (a singleton at $t$), a raw profile $P$ takes words to subsets of $D$. Write $P_w(v)=P(wv)$. At every residual $Q=P_w$ require the following equalities of raw functions.

* Some finite cutoff $c$ makes $Q_l=Q$ for every letter $l$ above $c$.
* $Q_{H_{i,n}R_i}=Q$.
* $Q_{H_{i,n}l}=Q_{H_{i,n}}$ whenever $l$ has priority above $i$.

Identify profiles agreeing on a broad tree, meaning a prefix-closed tree containing the empty word and retaining at every retained node all returns and, for each $i$, all but finitely many entrances $H_{i,n}$. Use all such classes. Read current extensions at the empty word. Every current extension occurs by a constant profile.

For each of $M_0,M_+,M_-$ use this construction internally over its own $\omega$, and take the external members of each resulting internal sort, at each standard type. These are the components $K^j$. At each fixed type the construction requires only Separation, power sets and finite products. Words have a numerical coding, trees are sets of words, and classes and quotient domains are obtained by Separation in power sets. Sets of outputs and computation tables for any fixed term are likewise bounded by fixed finite iterates of products and power sets. There is no requirement of a set of all types or of collecting a sequence of unbounded ranks. The argument below for arbitrary fixed tuples and terms thus applies in ZC, including the diagonal choice by a well-order on the indicated domain. Externally, induction on each standard term gives its internal interpretation under every assignment. In particular, equivalence in a component always uses its **internal** broad trees, and equality of two externalized elements is the structure's equality of the corresponding internal objects. The proof does not identify an external collection of word profiles with an internal one.

## The root with whole component coordinates

Use a fresh priority model in the metatheory with the following change of domains. Take $\omega$ individuals and a fixed map from them to each component's individuals, for instance the constant zero map. At each relational type $\tau$ form the priority profile classes on the product of the already enlarged root argument domains. Take as root domain the product of this class domain with $\prod_j K^j_\tau$. These coordinates are **whole entities**, not merely current extensions. They stay fixed at every root priority shift. Thus a raw root representative consists of a profile together with one fixed tuple of component values. Root equality requires equality of the component values and priority agreement on a broad tree. Root truth and current extension still use only the priority row at the empty word.

Here is the interpretation in detail, also covering an ordinary priority model by taking no extra coordinates. With raw free parameters $a$, let $[a_w]$ be the shifted root classes including the fixed extra coordinates. Broad trees are closed under finite intersections and have broad continuations at each retained node. Thus at every retained word of a common tree the shifted classes for equal parameters are identical. For any current rule $f$ on these classes the output $w\mapsto f([a_w])$ is a profile. Use the maximum of the finitely many residual cutoffs and apply the entrance identities componentwise.

For a term $M$, take as its component $j$ the actual term denotation in $K^j$ under the projected free parameters. In particular a target abstraction uses **all target arguments**, including ones outside the image from the root. For the root profile use variables as supplied, ordinary current Boolean, diagonal and full-domain quantifier tests for the logical constants, and the following application and abstraction clauses. Put $v=[a_w]$ and write $\operatorname{ext}$ for current extension.
$$
\begin{aligned}
P_{MN}(a)(w)&=\{\bar z:(\llbracket N\rrbracket_v,\bar z)\in
 \operatorname{ext}(\llbracket M\rrbracket_v)\},\\
P_{\lambda x.M}(a)(w)&=\{(b,\bar z):\bar z\in
 \operatorname{ext}(\llbracket M\rrbracket_{v[x:=b]})\}.
\end{aligned}
$$
The current-rule observation gives admissibility and independence of representatives for all bound arguments at once. Nonlogical constants can be zero and relational top throughout. Leibniz identity is literal identity by availability of singleton extensions. Coherent raw denotations commute with priority shifts by concatenation, with unchanged component coordinates. Substitution follows by induction, using this shift law under a binder and substitution in each component. The two displayed clauses give β and η at each word, and the same laws hold in the extra coordinates by the component term interpretations. This validates H. For Logical Equivalence an H-theorem of equivalence holds at every shifted environment, giving identical abstract profiles, and in each component it gives equality of the abstract denotations by C there. This is the theoremhood rule, without applying it to a local hypothesis.

Box is identity to top. Consequently at the root $\Box A$ holds exactly when the priority profile of $A$ is true throughout some broad tree and **each component denotation equals its own top**. In particular for a closed formula the priority row is constant in the absence of free parameters, and in the ordinary priority components every true closed formula has denotation top for the same reason. Thus a closed sentence true at the root and in each of these components is necessary at the root. A single component where it is false suffices to defeat necessity. This applies separately to each standard schema instance, including all quantifiers in that instance.

## Finite Weak Inextensibility

At each point Frege finiteness agrees with finiteness in its own set-theoretic ground. Zero tests emptiness, and successor deletes one current member. Induction gives the usual counts. The numerals reached from zero form an available current inductive property by current fullness. In ZC their graph on $\omega$ is given by finite iterations in a fixed cardinality domain, using Separation in a product. Thus no Replacement is needed. The same account at the root uses its enlarged domains.

Here is the priority tester argument including the new coordinates. For an infinite current extension $U$ of $P$ take $j$ above its cutoff, so $P_{H_{j,n}}=P$. On tuple classes the return $R_j$ induces a map $r$ since every broad tree retains it. Entrance classes for two representatives of the same tuple agree for all but finitely many $n$ by broad continuation. Choose $b_n\in U$ with
$$
 [a_{H_{j,n}}]\ne b_n\quad\text{eventually for every fixed raw tuple }a .
$$
If $r[U]$ is infinite take pairwise distinct returns, since a hit requires $[a]=r(b_n)$. Otherwise take an infinite fibre, represent its return by a tuple $u$, and choose $b_n$ there different from $[u_{H_{j,n}}]$. A hit forces $[a]=[u]$, so eventual agreement gives the assertion. All tuple comparisons include the fixed component values.

The tester $X$ is top in each extra coordinate. Its profile is given by a stack with base cutoff $j$. Higher priorities stutter. Effective $H_{i,n}$ pushes a frame of cutoff $i$ remembering the preceding state, matching effective $R_i$ pops, and an unmatched effective return goes permanently to full output. Output is full except for a frame pushed directly on the base by $H_{j,n}$, where it omits $b_n$. This satisfies all three raw laws. For a fixed tuple $a$ prune just the entrances at retained base nodes $w$ for which $[a_{wH_{j,n}}]=b_n$. Only finitely many are removed at each such node. When an omission frame is exposed again, higher letters have fixed the tuple after its push, and each nested push and matching return restores the exact preceding tuple. An effective mismatch kills the tester permanently. Hence every retained node passes. In each component the tester is the universal relation, whose application is literally top by β. This proves $\Box X[a]$ for each tuple. Yet no broad tree gives $P\le X$, since every initial $H_{j,n}$ witnesses an omission from $U$.

This proves the closed Finite Weak Inextensibility instance for every fixed type tuple at the root and internally in each priority component. Its necessity follows by the closed-formula observation.

## Disagreement

At individual type in the root and in each component the domain is the ground's natural numbers. Frege numerals are distinct, by counting properties of each finite size, and form exactly the number field by the preceding argument. The Peano guard $I^*_e$ holds, hence so does $I_e=\Diamond I^*_e$. The map's inductive definitions of sum and product give ordinary addition and multiplication of the respective ground. The true iteration graphs are available by current fullness, and induction forces their pairs into every relation used in the respective definitions. The fixed arithmetical sentence $\operatorname{Con}(\mathrm{ZC})$ is true in the root and false in $K^0$. Thus neither of the two boxes in the arithmetic instance holds.

At $et$ take as labels of reals the constant priority profiles for each subset of the individuals, with all extra coordinates fixed to bottom at the root. Take as number labels those for the singletons, allowing overlap as in the map. Use the induced zero, successor and membership graphs. Full current extensions over these labels give induction, extensionality and exactly one real label for each subset of the number labels. All of this is internal to the relevant ground. Reading the same arithmetic sentence on these numbers gives the two opposed first-order analytical instances, and therefore the second-order disagreement too.

Finally the map's structural CH says that every subproperty of the real field injects into the number field or is in bijection with the real field. Subproperties and function graphs range over exactly the ground's subsets and relations by current fullness. Consequently $\mathrm{CH}^*$ in $M_+$ and its negation in $M_-$ give real structures at the very same type $et$ with opposite verdicts. Each defeats one of the proposed necessity disjuncts. This proves the fourth failure.

For the infinity claims at $t$, use one scalar per priority $j$. Start at cutoff $j$ with the same stack transitions as the omission tester. Output true just when an entrance at priority $j$ is exposed directly above the base. Two of these profiles differ on every one-step entrance at the larger priority. No broad tree can identify them. Arbitrary fixed additional coordinates may be used. This is an internal construction in each set-theoretic ground as well.

## Further verdicts

The parity counterexample is by GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi. The generalization and the other transfers are by OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026. These adapt the arguments under “Further verdicts” in [Priority profiles](priority-profiles.html).

### Two hats and ND

Write $N(p)=\exists v.\,v\land\Box(\Diamond v\to p)$ and $D(q)=\neg N(\neg q)$. For any true root proposition $p$, take a stack with base cutoff a cutoff of its raw profile. Use the transitions of the omission tester, making death absorbing. Let $q$ be true exactly at the live empty stack and give it bottom in all three components. These outputs respect the raw laws since a push and matching return restore the state and letters above the current cutoff stutter.

Each time the live base is exposed, the residual of $p$ is its original profile. At the base the higher letters fix it. Above a pushed frame the letters of higher priority fix the residual by the third raw law, and nested pushes with their matching returns restore the preceding residual by the second law. An effective mismatch kills the stack.

Thus wherever $p$ is false, $q$ is dead or has an exposed frame of priority $i$. In the latter case start a fresh stack there with cutoff $i$, true at every live state, and give this witness $v$ bottom components. Until it dies it tracks precisely the new frames above the old one. Popping the old frame requires an unmatched return for $v$. Hence wherever $q$ subsequently holds, $v$ has died permanently and its whole residual is bottom, including the components. In the dead case any such fresh tester works since $q$ never holds again. In both cases $\Diamond v\to\neg q$ holds throughout the suffix tree and is top in each component because $q$ has bottom components. This gives $N(\neg q)$ at the word in question.

Consequently $D(q)\to p$ holds on the full priority tree. In each component $D(\bot)=\bot$, since $N(\top)$ holds with witness top and is a closed truth there. Thus even for arbitrary components of $p$ we obtain $\Box(D(q)\to p)$. The true $q$ witnesses $\hat{\hat\Box}p$. The argument with no extra coordinates applies internally in each ground, using finite stacks coded by numbers and profiles on its own words. The closed universal sentence is therefore necessary at the root.

Now let $p$ have top components and hold exactly at words containing an even number of priority-zero letters. A matching entrance and return preserve parity, and all higher letters stutter. This truth is two-hat necessary by the preceding argument with cutoff zero. Yet for every true $v$ and every first entrance $H_{0,n}$, the mandatory continuation $R_0$ restores the original true profile of $v$. The entrance residual cannot be bottom, so $\Diamond v$ holds there while $p$ fails. Every broad tree retains cofinitely many such entrances. Hence no $v$ witnesses $N(p)$.

### Atomlessness

At any relational type, take a nonzero priority coordinate and choose $j<k$ above its cutoff. Make a scalar stack of cutoff $k$ with live output false. An unmatched effective return goes to permanent truth if it is $R_j$ at the base and to permanent falsity otherwise. This change to the absorbing outputs preserves the raw laws. Restrict the relation to this scalar and to its complement, taking arbitrary fixed components for the scalar. After $R_j$ the first restriction recovers the original priority coordinate, and after $R_k$ the second does. Both returns are mandatory, so neither restriction is bottom. These disjoint parts split the relation.

This works internally in each component. If the priority coordinate is bottom but a component is nonzero, lift a nonzero proper part of that component with bottom elsewhere. It is strictly below the original entity by coordinatewise Boolean order. Thus the closed atomlessness statement at $t$ holds at the root and in all components, giving its necessity. At every relational type there are also no self-atoms. The boxed test for a self-atom would force the extension to be empty on a broad tree and in each component on an internal broad tree, since no instantiated residual could be an atom. That gives bottom.

### Modal Well-Ordering

For each fixed type, including $e$, take a well-order of the entire enlarged root sort and use its reflexive graph as a constant profile. Independently in each ground use a constant profile of an internal well-order of its own sort as the corresponding coordinate of this relation. At every root word each nonempty current property has a least member. The same holds internally for the full range of properties in each component. Thus the relation is necessarily a well-order. No compatibility with the maps on individuals is required.

### A countable family without a join

For $C\subseteq\mathbb N$ let $P_C$ have bottom components and cutoff zero. It is true exactly when the live stack has a single frame pushed by $H_{0,n}$ with $n\in C$. Partition $\mathbb N$ into infinite sets $B_k$. The $P_{B_k}$ are distinct by the first entrance row. Their current family is countable relative to $t$ by the current graph pairing them with the distinct Frege numerals at $t$. Constant root profiles with bottom components supply both the family and the graph.

Given an upper bound $z$, fix a representative. For each $k$ it is true at $H_{0,n}$ for cofinitely many $n\in B_k$. Take the least such $n_k$ and set $E=\{n_k:k\in\mathbb N\}$. Then $z\land\neg P_E$ is strictly below $z$ since no broad tree can omit all the selected first entrances. It preserves every component of $z$. For each fixed $k$, prune $H_{0,n_k}$ at every node of a broad tree witnessing $P_{B_k}\le z$. On the remaining broad tree $P_{B_k}$ and $P_E$ never hold together. Thus the smaller proposition still bounds each member, ruling out a least upper bound.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
