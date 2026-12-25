# Settling words with reversible moves and partial isomorphisms

Both constructions give Logical Necessity and necessary McKinsey. Reversible moves separate Irrecoverability from Grz, while finite tests of partial isomorphisms separate 5-necessity from two hats.

## Common construction

Use one object, one individual, and the monoid M which is the free product of a monoid O and the free monoid on sentence letters of the given signature. Products are chronological. Every word has unique form f₀A₁f₁⋯Aₙfₙ with fᵢ in O. Call a word containing a sentence letter positive.

At every relational type take tables of extensions on the already constructed argument domains, as in [settling words with glued constants](settling-words-glued-constants.html), with residual $F_w$(u)=F(wu). Require that for every sequence of positive words v₁,v₂,… some $F_{v_1\cdots v_n}$ be a constant table. In Model II impose also the support condition specified below.

Residuals preserve settling (prepend the given prefix to the first positive word). Finite lists settle together by taking the latest settling stage. Constant tables with arbitrary extensions are admitted. Application takes the current slice at the transported argument. Abstraction evaluates the body at transported parameters and every local argument. Once the parameters settle, the entire resulting extension is constant, uniformly over bound arguments. The same reasoning with equality of residual parameters verifies the additional support condition below. Thus the action interpretation is closed at every type. Composition gives transport and substitution, including β and η. Classical current tests and quantification give H. Singleton current predicates distinguish whole tables, not merely current extensions. Provable equivalences agree at all rows and arguments, giving the abstract identities of C, with □ testing all continuations.

McKinsey holds: follow any sequence of sentence letters until the proposition settles. If necessarily possible, its constant residual must be true. This pure sentence is necessary since there is one object.

## All signature instances

Construct the domains first. For each realizable closed sentence A choose a realizing assignment $J_A$ to the names, extended by defaults. Otherwise use defaults. Give each relational name c an arbitrary fixed extension throughout O and prescribe

$F_c(fAu)=J_A(c)(u)$ for $f\in O$.

Unique normal form makes this well-defined. Settling follows after the first letter, and the initial O-segment requires no support. After a letter the conditions follow from those on the chosen table. Individual names denote the singleton. For pure P with distinct matching names, a witness to ∃x̄ P makes P[c̄] realizable. After its letter the named values are literally the chosen whole values. Conversely any occurrence supplies transported witnesses in the same domains. This includes the empty tuple. Negation gives Logical Necessity.

## Reversible pairs

Take O={1,h}, h²=1, with no additional condition.

Write J(p) for p and the local recovery condition in Irrecoverability. If a true p had no accessible J(p), then at every accessible p-point there would be a then-true q and a passage through ¬p to p∧□¬q. That passage must be positive: a product entirely in O is invertible, so the starting q remains possible. Repeating gives a sequence of positive passages, each containing a loss and recovery. Settling at a passage endpoint contradicts the next loss. This proves Irrecoverability, necessarily. Crucially, q is chosen afresh at each starting point. No lifting of these witnesses is used.

Let d be true exactly at 1. It settles after every positive word. Its sole true point loses and regains it via h,h, refuting Grz. For every currently true q, at h we have ¬d∧◇q. Thus d itself refutes actual ND necessity, and reflexivity refutes the de re entailment and necessary versions as well. In fact at h every local truth r can be recovered from the return to 1, so ◇(q∧◇r) holds there. This is precisely $\Diamond_{\mathrm{ND}}$ q there, refuting two-hat necessity of d.

The constant operator table X accepting exactly propositions true at both 1 and h is admitted. At every word it tests the two-point right-unit orbit, an equivalence relation included in accessibility. It therefore necessarily satisfies the S5 laws, yet Xd fails. Thus some truth is not 5-necessary.

Under Logical Necessity the empty-tuple instance already necessitates the closed pure universal ND sentence if it holds actually.

## Two finite moves without S5 symmetry

Use an auxiliary countable structure, not the individual domain. It has infinitely many components of each of two kinds. Each component has a center and leaves partitioned into classes. In kind A there are infinitely many classes, all infinite. In kind B there are infinitely many classes of each positive finite size and no infinite ones. The relations record center/leaf, common component, and common leaf class, but not kind.

Let O be all partial isomorphisms between induced substructures, including identity and empty map. Require at every w a finite set S of labels such that $F_{wf}=F_{wg}$ whenever f,g∈O agree on S, counting undefined as a value. This condition is hereditary and preserved by the term operations above by taking unions of finitely many parameter supports. In particular the bit testing membership in O and pointwise fixation of a finite set E is admitted. Denote it by $u_E$. At an O-prefix its support uses the surviving images of E, and after a letter it is false.

Fix an A-center a. Let p test that the word belongs to O and sends a to an A-center. This too is admitted and true.

For any true q take a finite support S at 1 including a. There is a finite partial isomorphism f on S sending a to a fresh B-center, with the following extension property: every finite enlargement of its image admits a partial isomorphism g back extending f⁻¹. Indeed send the selected A-leaf classes to distinct sufficiently large finite classes, leaving the other selected components unchanged. In extending backwards, the original infinite classes have room for every finite enlargement. Use unused classes and fresh isomorphic components for the rest.

At f, p is false. For any local truth r enlarge the image by a finite support of r and choose g as above. Then q holds at fg since fg fixes S, and r is possible there since gg⁻¹ fixes its support. Thus $\Diamond_{\mathrm{ND}}$ q holds at f. No q witnesses two-hat necessity of p.

Nevertheless □₅p holds. For any S5 operator X write D=¬X¬. Its necessary N,K and symmetry laws give, at every stage,

Dt ∧ u → ◇(t ∧ Du).

Indeed symmetry gives XDu, and impossibility of the conjunction would imply X¬t by N,K. Also Dt implies ◇t.

Suppose D¬p. Choose a leaf x of a and put s=$u_{a,x}$. The displayed law gives a move f with ¬p and Ds. Since s must remain possible, f belongs to O and preserves both labels, sending a to a B-center and x to a leaf y in a finite class of size m. At f take the fresh local truth t=$u_y$. Apply the law to Ds and t, obtaining a move g with s and Dt. Thus g sends y back to x.

Here take the fresh truth $u_E$ fixing m+1 leaves of x's original class, including x. Applying the law to Dt and $u_E$ gives a move sending x to y while leaving $u_E$ possible. Such a move must be a partial isomorphism defined on all m+1 leaves, mapping them into y's class of size m. Impossible. Hence every S5 operator accepts p, completing the comparison counterexample.
