# The lexicographic cone with finite coordinate pins

A total order on the arrows gives .3. Each profile can also be pulled back
along any arrow, giving Barcan. The identity still has no true neighbourhood
from which every present truth remains possible.

## The action

Let $G=\bigoplus_{i\in\mathbb N}\mathbb Z$, ordered by the sign of the
first nonzero coordinate of a difference. Put $M=\{m\in G:m\ge 0\}$.
Take one object with arrows $M$ under addition and evaluate at $0$.
There is one fixed individual and one propositional constant denoting top.

Let $m$ act on the auxiliary points $\mathbb N\times\mathbb Z$ by
$(i,z)\mapsto(i,z+m_i)$. These permutations respect composition and
preserve finite pins. Agreement on a finite pin amounts to agreement on
the corresponding finite set of coordinates, and any finite set $S$ of
coordinates is observed by $\{(i,0):i\in S\}$.

Use the ideally full action model of *Classicism*, Appendix D, Proposition
D.4. Explicitly, at type $\rho=\sigma_1\ldots\sigma_r t$ an entity is a table

$$
 F:M\longrightarrow\mathcal P(D_{\sigma_1}\times\cdots\times D_{\sigma_r})
$$

depending only on some finite coordinate set. The empty product gives the
propositional case. Write $\pi_S$ for restriction to $S$. Transport is
$(T_h F)(k)=F(k+h)$. If $\pi_S(h)=\pi_S(h')$ for a pin of $F$, then
$T_h F=T_{h'}F$ as entire tables. Thus the union of the pins for finitely
many parameters determines their whole transported values. In particular it
determines the full extension of an abstract, with its arguments ranging
over the complete local domains. Top is the constant full table and the
name for it is preserved by every transport.

## Necessary .3 and Barcan

Failure of both disjuncts of .3 would give arrows $a,b$ such that $p$ holds
throughout $a+M$ while $q$ fails at $a$, and $q$ holds throughout $b+M$
while $p$ fails at $b$. Either $b-a$ or $a-b$ belongs to $M$, contradicting
one of the failures. This applies to every local pair after any arrow.

Fix $h\in M$ and a target table $B$ pinned by $S$. Write
$B(k)=b(\pi_S(k))$. Extend $b$ from $\pi_S(M)$ to $\mathbb Z^S$ by the
empty extension wherever it was undefined. Set

$$
 A(m)=b\bigl(\pi_S(m)-\pi_S(h)\bigr).
$$

This is pinned by $S$, and $A(k+h)=B(k)$ for every $k$. Subtracting only
the observed coordinates avoids testing whether $m-h$ is an arrow, a test
that need not be determined by $S$. Thus $T_h$ is onto at every relational
type, and is the identity on individuals.

If $\forall x\,\Box Xx$ holds, then $T_hx\in X(h)$ for every $h$ and
every $x$. Surjectivity makes $X(h)$ full for each $h$, exactly
$\Box\forall x\,Xx$. The argument applies at every initial arrow and to
every local $X$, so the full Barcan schema is necessary.

## Failure of Vicinity

Take any proposition $p$ true at $0$. Choose $j$ beyond its finite pin,
and let $u_j$ have value one there and zero elsewhere. Then $p(u_j)$ holds.
The proposition $q_j$ saying that all coordinates through $j$ are zero is
admitted and true at $0$. Every $k\in M$ has lexicographically nonnegative
prefix through $j$, so $k+u_j$ has strictly positive prefix. Hence $q_j$
is impossible at $u_j$, refuting $\Box(p\to\Diamond q_j)$.
The prefix matters because a positive arrow with earlier positive coordinate
can have negative $j$th coordinate.

## Lifting weakly rigid relations

OpenAI API researchers, prompted by Daniel Kodsi, 24 December 2026.

At any relational type write $A=F(0)$ and $T_h$ for transport, also on tuples. Weak rigidity is equivalent to $F(h)=T_h[A]$ everywhere. Exact images suffice by the definitions. Conversely weak persistence gives one inclusion. Let $\pi_n$ restrict to the prefix through $n$, long enough to pin $F$. For $j>n$ the admitted tester $B(m)=\bigcup_{\pi_j(k)=\pi_j(m)}T_k[A]$ necessarily accepts each member of $A$, so $F\le B$. At $m=h+u_j$, with $u_j$ the positive unit vector, $F(m)=F(h)$. Each $k$ in this union is $h+d$ with $d\ge0$ and $\pi_n(d)=0$, since the first nonzero coordinate of $k-h$ is $+1$ at $j$. Hence $T_d[A]\subseteq F(d)=A$, giving the reverse inclusion.
Exact images persist under shifts. To lift such an $F$ through $h>0$, take $j>n$ beyond the first nonzero coordinate of $h$, put $D=u_j$ and let $L$ be the arrows with zero prefix through $j$. Then $d<D<h$ for $d\in L$. Put $C=\{x:\forall d\in L,\ T_{h-d}x\in A\}$. We have $T_h[C]=A$. Indeed $d=0$ gives inclusion. For $a\in A$ write $a=T_D b$ for $b\in A$ since $T_D[A]=A$. Lift $b$ through $h-D$ to $x$ by surjectivity on tuples. Then $T_{h-d}x=T_{D-d}b\in A$ since $\pi_n(D-d)=0$.
For $e\in L$ we have $T_e[C]=C$. For inclusion test $T_e x$ for $x\in C$ at $d\ge e$ using $d-e$ and at $d<e$ using $T_{e-d}[A]=A$. Conversely any lift $y$ of $x\in C$ through $e$ passes the test at $d$ by the test on $x$ at $d+e$. Consequently $G(m)=T_m[C]$ is pinned through $j$, since two arrows agreeing there differ in one direction by an element of $L$. It is weakly rigid and $T_hG=F$. Thus the constant table of all weakly rigid relations has exact images as well, proving the claim one type higher.
