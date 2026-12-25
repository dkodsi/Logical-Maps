# Power principles, modal reflection and arithmetic invariance

## Power principles and the invariance of arithmetic

The common device is to construct an auxiliary arithmetic whose carrier and comparison relations are settled. It is not necessary to assume that the original cardinality predicates have settled extensions. Nor is it necessary to select a representative of each equivalence class of finite properties.

Write $D(p)$ for $\Box p\lor\Box\neg p$. We use the ordinary derived modal rules of C, in particular S4, necessity of identity, $\Box p\leftrightarrow p=\top$, and the distribution from $\Box\forall x$ to $\forall x\Box$. All the arguments below are internal higher-order arguments. In particular, intersections defined by universal quantification over predicates are intersections over the admitted predicates.

## Two consequences of Plenitude

Use the following two functional graphs, both with input and output type $t$:

$$
\begin{aligned}
U(p,r)&\equiv(p\land r=\top)\lor(\neg p\land r=\bot),\\
V(p,r)&\equiv(p=\top\land r=\top)\lor(p\ne\top\land r=\bot).
\end{aligned}
$$

Classical case distinction proves totality and single-valuedness of each graph. Let $J$ and $K$ respectively realize them. In particular

$$
\forall p\,[D(Jp)\land(Jp\leftrightarrow p)]. \tag{1}
$$

The equivalence here is current; the dichotomy is between literal propositional values. Also $K\top=\top$. If $p\ne\top$, then $Kp=\bot$, so necessarily $Kp\ne K\top$, whence necessarily $p\ne\top$. Consequently

$$
\forall p\,(\Diamond\Box p\to\Box p). \tag{2}
$$

So far neither assertion has been necessitated. Functional Choice suffices in place of Plenitude since both graphs are serial.

## Getting the necessary modal law

First assume weakly rigid power. At an arbitrary type $\alpha$ put $T=\lambda x^\alpha.\top$. The weak rigidity of its power gives, in particular,

$$
\operatorname{WeaklyRigid}(Y)\to
\Box\operatorname{WeaklyRigid}(Y), \tag{3}
$$

since $Y\le T$ holds identically. Here the pointwise weak-rigidity test is that each application is settled. In particular $\forall x\Box\neg Yx$ suffices for the antecedent of (3), and wherever the consequent supplies weak rigidity, $Yx$ implies $\Box Yx$.

Suppose $\forall x\Box\neg Yx$. If possibly $\exists x\,Yx$, then by (3) possibly some $x$ satisfies $\Box Yx$. Thus $\Diamond\Box\exists x\,Yx$. By (2) this contradicts the supposition. Complementing $Y$ yields the full local scheme

$$
\forall x\Box B(x)\to\Box\forall x B(x). \tag{4}
$$

There is no restriction on the type of $x$ or on parameters in $B$; use the corresponding lambda abstract. For each $p$, (2) gives either $\Box p$ or $\Box\neg\Box p$. By S4 either alternative implies $\Box(\Diamond\Box p\to\Box p)$. Apply (4) at type $t$ to obtain

$$
H:=\Box\forall p\,(\Diamond\Box p\to\Box p). \tag{5}
$$

Necessary weakly rigid power plainly supplies the local instance just used.

There is a second route to (5), using rigid power. Take the same universal $T$, now rigid. Its rigid power is rigid, so necessarily, for each $X$, the assertion $\operatorname{Rigid}(X)\land X\le T$ is settled. Specialize to $X=\lambda x^t.p$. Rigidity of this constant relation is equivalent to $D(p)$: the necessary pointwise settlement condition reduces to $\Box D(p)$, equivalent to $D(p)$ by S4 and reflexivity. The entailment to $T$ is automatic. Thus necessarily $\forall p\,D(D(p))$. If $\Diamond\Box p$, then $\Diamond D(p)$, so $D(p)$; its negative alternative $\Box\neg p$ is impossible. This proves (5).

## Quantifiers under the necessary modal law

Under $H$, (4) holds necessarily, even without any further use of a power principle. Indeed at every available point, for arbitrary $x$,

$$
B(x)\to\Box\Diamond B(x)\to\Box\exists y\Diamond B(y).
$$

Existential generalization on the left gives $\exists x B(x)\to\Box\exists y\Diamond B(y)$. This implication holds necessarily, by (5) and the necessary logical rules. Hence $\Diamond\exists x B(x)$ implies $\Diamond\Box\exists y\Diamond B(y)$, and (5) discharges the initial possibility. Dualizing gives the claim.

Two useful consequences follow. First, formulas built by Boolean operations and quantification from pointwise settled predicates and identity are settled. For universal quantification use (4) in the positive case and a counterinstance in the negative case. Second, if $\forall x D(Rx)$ holds currently, it holds necessarily: apply S4 pointwise and then (4). Both observations apply to any finite tuple, including tuples of higher types. Thus (1) allows us to replace any current predicate $R$ by $\lambda\bar x.J(R\bar x)$ with the same current extension and necessarily settled applications. This is not a claim that $J$ necessarily preserves truth.

## A carrier for the comparison

Fix the counting type $\sigma$. If $\neg\Diamond I_\sigma$ there is nothing to prove. Otherwise let $\nu$ be the type of the numbers of this arithmetic. The universal property of $\nu$ is not currently finite.

Here are details of that last inference, useful because finiteness is a higher-order condition. The property of $X^{\nu t}$ that there is a currently coextensive $Y$ with settled applications and $\Box\operatorname{Finite}(Y)$ holds of the empty property and is closed under adjoining an element. For the step use $\lambda z.Yz\lor z=a$; identity is settled under (5), and finite adjunction is a necessary logical theorem. Finite-property induction therefore gives this assertion for every currently finite $X$. If $X$ is universal, (4) makes its representative necessarily universal. Thus current finiteness of the whole type implies necessary finiteness. But at a point satisfying $I_\sigma$ the numbers are a subproperty with an injective self-map omitting zero. This is impossible in a finite type: subproperties of finite properties are finite, and an injection of a finite property into itself is onto, both by finite adjunction induction (in the injection step interchange the image of the adjoined element with that element and restrict). This proves the inference.

On the type $\nu t$ take the current predicates $L,E,Z,S$ given respectively by finiteness, equinumerosity, emptiness, and being equinumerous to the result of adjoining one fresh element to the first property. Restrict comparisons to $L$. These present a Peano system modulo $E$. Indeed bijections compose and invert; a bijection extends by a fresh pair; and a bijection between two one-element extensions can be made to match the added elements by interchanging two images, then restricted. These facts give congruence and cancellation. Nonfiniteness of the whole type supplies a fresh element for every finite property. No extension is empty. Finally any admitted predicate containing all empty properties and closed under $S$ on $L$ contains every finite property, by finite adjunction induction (an already present element changes nothing).

Replace each of these four predicates by its representative from (1), retaining the letters for the replacements. Their current extensions are unchanged. All the first-order assertions just established, including totality and uniqueness modulo $E$, now hold necessarily by settlement. The induction assertion also holds necessarily, as follows.

Let $P$ be any predicate on the carrier type and let $C(P)$ say that it contains the zero representatives and is closed under the successor relation on the domain. For any domain element $a$ consider

$$
Q(a):=\Box(C(P)\to P(a)).
$$

Every current zero representative satisfies $Q$, and $Q$ is closed under current successor on the domain: use settlement of the domain and successor facts in the boxed implication. Current induction gives $Q$ throughout the current domain. Settlement of domain membership and (4) now give $\Box\forall a(La\to(C(P)\to P(a)))$. Generalize on $P$ and apply (4) once more. This proves necessary induction over all admitted tests, not just over rigid tests.

## Arithmetic comparison

For clarity, arithmetic on this presentation can be interpreted by the usual least recursion graphs. Addition starts with $(a,0,a)$ modulo $E$ and advances the second and third coordinates by successor; multiplication starts with $(a,0,0)$ and advances the second coordinate by successor and the third by addition of $a$. Use domain restrictions and close under $E$ in every coordinate. Each least graph is defined by quantifying over relations containing the initial tuples and closed under the indicated rules.

These graphs are necessarily pointwise settled. In general, for such a least graph $G$ with settled rule parameters, $\lambda\bar x.\Box G\bar x$ contains the initial tuples and is closed under the rules: necessitate the defining closure of $G$ and use settlement of the rule parameters and the boxed antecedent instances. Minimality gives $G\bar x\to\Box G\bar x$. The argument holds necessarily; (5) then gives settlement also for negative instances. Apply this first to addition and then to multiplication. Order can equivalently be defined by addition and a nonzero difference. Hence the translation $A^*$ of any arithmetical sentence, with equality interpreted by $E$ and quantifiers restricted to $L$, is settled.

At every point satisfying $I_\sigma$, the finite-cardinality arithmetic has zero, successor, induction and the two Peano separation conditions. Induction is the generating induction for the finite cardinalities; the separation conditions are precisely those imposed by $I_\sigma$. The comparison with the auxiliary presentation is internal: form the least relation pairing the zeros, closed under simultaneous successor and under replacement by equivalent representatives. Its projections are total by the two inductions. Every pair is either a zero pair or obtained from a previous pair by simultaneous successor, since the relation of pairs so obtained is itself closed and contains the zero pairs. Induction, using this decomposition, zero separation and successor cancellation, gives uniqueness in each direction modulo the respective equalities. The comparison consequently preserves and reflects equality and successor, and preserves and reflects the recursion graphs by their initial and step clauses and induction. Formula induction gives $A\leftrightarrow A^*$ there. All relations in this comparison are provided by lambda abstraction and higher-order quantification; no external quotient or choice of representatives is required.

We have thus proved $\Box(I_\sigma\to(A\leftrightarrow A^*))$ and $D(A^*)$. These yield $\Box(I_\sigma\to A)\lor\Box(I_\sigma\to\neg A)$, as required. The construction is uniform in the counting type and the arithmetical sentence and uses no signature constants.
