# A supported predecessor of finite-defect stages

Symmetry constrains the current extensions at a predecessor whose only loop is the identity. We prove Rigid Comprehension there and weak rigidity of weak rigidity at every site.

Use the ordinary three-stage model of [paired sites with finitely many defective blocks](paired-terminal.html) before the terminal is added. Use its fixed-domain variant with natural numbers for individuals and identity individual transport. Keep the countable pins, finite-defect arrows and full pinned equivariant tables. Write $f_*$ for transport, also acting componentwise on tuples.

## The predecessor

Add R with its own copy of the auxiliary blocks of stage 0. Its only incoming arrow is its identity. The arrows R→i are indexed by *all* ordinary arrows 0→i, with their ordinary postcomposition. In particular the entrance indexed by the identity of 0 is not the identity of R. Let G be the block symmetry group of the copy of 0.

Individuals at R are again the natural numbers with identity transport. Recursively, a relation at R has an independent current field E on the R tuple domain and rows on the entrances. For some countable block pin N containing the source singletons require:

* E is invariant under G fixing N pointwise;
* the entrance rows depend only on destination and restriction to N, and are equivariant under target symmetries.

Take all such tables. The action of π∈G on a table sends E to π[E] and gives it entrance row F(fπ) at f. Individuals are fixed. This defines the action inductively at every type, and fixing a pin fixes the whole entity. Transport along an entrance uses F(gf) at every continuation g. Thus $f_*(\pi a)=(f\pi)_*a$. Propositions use the empty tuple convention.

These are admitted ordinary transports, pinned by the image of a source pin. Agreement of entrances on a parameter pin gives equality of its entire transports. At R term evaluation is equivariant for G: the action permutes the current domains bijectively and reindexes the entrances, with the displayed transport equation. Consequently an abstract's current field is supported by the union of the parameter pins. Its entrance rows satisfy both conditions by ordinary target equivariance and equality of transported parameters, including for quantification over whole target domains. Application and substitution commute with transport by composition. Current singletons are admitted using empty entrance rows. Thus the term, equality and conversion argument of the ordinary construction applies, with unrestricted identity evaluation replaced by supported current fields. Use zero and top for names. This gives C. None of the ordinary domains or their future evaluations changes.

## Rigid comprehension

For a supported current field E at R define $B_N$(E) to have current field E and entrance row

$B_N(E)(f)=\{t_*a:a\in E,\ t\text{ agrees with } f\text{ on }N\text{ and has the same destination}\}$.

This is admitted and persistent by composition. We verify the weak inextensibility test: any admitted tester Z necessarily accepting each current member must contain the table at every row.

Enlarge the tester pin T to contain N. Given a contributor $t_*a$ at f, take a common countable block pin U for the entire tuple a, containing N. Apply the amalgamation lemma of the ordinary construction, section ‘Amalgamation and Boolean Completeness’, to the underlying ordinary arrows f,t and pins N,T,U. It gives a symmetry π fixing N and an entrance b agreeing with f on T, with bπ agreeing with t on U. Indeed the common good image doublets of the two restrictions are matched by identifying their preimage doublets, keeping N fixed. Unmatched blocks of U go outside T. Only finitely many exceptional image blocks can cause defects. This is a single amalgamation for all tuple components. Since πa∈E,

$t_*a=b_*(\pi a)\in Z(b)=Z(f)$.

The identity test is immediate.

After any entrance h use the factorization lemma in the same source, section ‘Factorization and inextensibility’. For a contributor $t_*a$ at gh, take C containing N and a common pin of a, and P a pin of the intermediate tester. Since t agrees with gh on N, there are u agreeing with h on N and v agreeing with g on P with vu agreeing with t on C. Here u is read as an entrance. All underlying maps are precisely those of the lemma. Now $u_*a$ belongs to $B_N$(E)(h), and v carries it to $t_*a$. This proves the residual test. Hence $B_N$(E) is rigid.

Every weakly rigid F at R with pin N and field E equals $B_N$(E): weak persistence and pinning give $B_N$(E)≤F, and weak inextensibility gives the reverse. Thus R has Rigid Comprehension and every weakly rigid relation there is rigid. The latter coincidence already holds at ordinary stages by the source's rigidity calculation.

## Lifting whole target relations

We prove weak rigidity of the property W of being weakly rigid, at R and at every ordinary stage. Persistence follows from the coincidence just proved and persistence of rigidity. Let Z necessarily accept each current W-member. Given an arrow h to an ordinary stage and any weakly rigid X there, choose a split epimorphism j agreeing with h on a block pin of Z, by ‘Choice, splitting and surjective extensions’ of the ordinary construction. For R this means an entrance whose underlying ordinary map has section s.

Crucially $j_*$ is onto at every type even from R. For any target table y take the R table with empty current field and entrance rows y(ks) at k. It is pinned by the s-image of a pin of y, equivariant, and transports along j to y since js is the identity. Individuals cause no exception. From an ordinary source surjectivity follows directly by the section.

Let E′ be X's current field. Choose a target block pin D for X containing every defective image block of j and all target singletons, and put C=j⁻¹[D]. This is a countable block pin including the source singletons, and j is a block isomorphism on the complements. Put $A=(j_*)^{-1}[E']$ on source tuples.

At R, A is supported by C: for π fixing C, jπ=vj with v the symmetry conjugated on the complements and identity on D. Since v fixes X, it preserves E′. At an ordinary source A is even closed under endomaps fixing C, using the same equation with v defined off D by v(jx)=j(πx), and persistence of X. This is an allowed finite-defect map, as in the complement calculation of the source's ‘Rigidity and powers’ section. Thus $B_C$(A) is rigid by our R construction or the ordinary hull lemma respectively.

Its row at j is exactly E′. Surjectivity gives inclusion of E′. Conversely any k agreeing with j on C factors as vj, with v identity on D and defined by k on the uniquely invertible complement. This is an allowed arrow: collisions into D are already collisions of k with k[C]=D, hence exceptional only finitely often. Pinning gives $v_*X=X$, so persistence gives $v_*[E']\subseteq E'$. This proves the reverse inclusion. The j-transport of $B_C$(A) and X are therefore literally identical by mutual weak-inextensibility testing, not just currently coextensive. Consequently X∈Z(j)=Z(h). The identity at R is immediate. This proves the W test everywhere, at every relational type, including propositions.

## Actuality and the modal comparisons

The proposition true only at the identity of R witnesses Vanishing Actuality and Actuality.

At ordinary stage 0 take P true exactly at destinations below 1. The unchanged modal comparison of the ordinary construction gives 5-necessity of P and failure of two-hat necessity at the inclusion 0→1. It also fails ND-necessity: every true guard at 0 is possible at that inclusion by a return fixing all old blocks and sending the new singleton into an ordinary doublet. Finally any proposed true vicinity witness at 0 has a countable pin. Collapse a fresh doublet outside it while fixing the pin. The witness remains true, but the initially true proposition testing injectivity on that doublet is now impossible. Thus Vicinity fails at 0. Since R sees 0, all three necessitated conclusions fail at R.
