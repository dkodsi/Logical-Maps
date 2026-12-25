# A return with moving terminal symbols

This variant of [the returning family](growth-with-cyclic-and-priority-returns.html) gives Functional Choice, Finite Inextensibility and Finite Weak Rigidity at a root with failures of necessary Relational Choice, Transversal Choice and Transversal. It uses the minimum clock with coordinate-dependent relabeling. The extra root coordinate on every site relation will always have trivial group action.

## Domains and terms

Use the singleton individual at $W$, with a free ultrafilter $U$ on the positive integers. All $V_n$ now have the same domains and operations, denoted by $V$. Put $K=\omega+1$, with last element $\infty$. The alphabet has symbols $d_m^0,d_m^1$ in a pair for each $m\in\omega$ and a fixed symbol $r_m$ for each $m$. Site individuals are all eventually constant streams $u:K\to D$, where $D$ is this alphabet and the eventual value includes the last position. Entrance sends the root individual to the constant $r_0$ stream, and return $j$ is unique on individuals. At $V$ use ordinary shifts $l_k u(i)=u(\min(k,i))$.

Let $G$ consist of the eventually constant streams of permutations of the alphabet which preserve each pair and fix all $r_m$. Act on individuals coordinatewise. Write $\rho_k g$ for the truncation of a permutation stream by minimum. The subgroup $G_S$ fixes both symbols of each pair in $S$ at all positions. A supported element or set is fixed by $G_S$ for some finite $S$. Each individual is supported since its range is finite.

Recursively take all current extensions $A$ at $W$, and the **invariant** current extensions $B$ on site arguments (fixed by all of $G$). Use domains
$$
 D^W=A\times (B^{\mathbb N_{>0}}/U),\qquad
 D^V=\{P:K\to \text{supported site extensions}\mid P\text{ eventually constant}\}\times D^W .
$$
For relation values $(P,a)$ at $V$, current extension is $P(\infty)$, return $j$ reads $a$, and $l_k$ acts on $P$ by truncation, preserving $a$. Define
$$
 (gP)(i)=(\rho_i g)[P(i)]
$$
by acting on the site argument tuples, leaving $a$ fixed. This is an action, and the table stays eventually constant because both $P(i)$ and $\rho_i g$ eventually stabilize. Its entries are supported by conjugation. Each object has finite support by taking the union for the finitely many distinct entries, since $\rho_i$ preserves $G_S$. The relation
$l_k g=(\rho_k g)l_k$ follows from the minimum law at every type, starting with individuals. As before $h_n(E,[f])$ is the constant ordinary table with value $f(n)$ and return $(E,[f])$. It is fixed by every $g$ and every $l_k$. Set constants to zero or the constant $r_0$ stream and top relations, as appropriate.

Use the term computation of the returning family, with the following additional checks. Current term rules on site parameters are equivariant. At position $k$ the rule on shifted arguments thus transforms by $\rho_k g$, and the return value is unchanged. This proves equivariance inductively for application and abstraction including arbitrary bound arguments. Each computed row has support in the union of the parameter supports, by $l_k g=(\rho_k g)l_k$. The rows stabilize since each of the finitely many site parameters is unchanged by all sufficiently late shifts. In the root germ one computes on $h_n$-specialized parameters, which are fixed by the entire group. Hence its rows are invariant, as required. Every supported current extension at the site occurs via a constant table, and current singletons are supported. The specialization and return equations from the returning family still hold, so the same term proof gives C.

## Choice and finiteness at the root

For a selector $a\mapsto Y_a$ at $W$, use the current sections and germ sections $f_{j b}(n)$ at site inputs $b$, exactly as in the returning family. These sections jointly give an invariant extension for each $n$, since $j(g b)=j b$ and each $f_a(n)$ is invariant. No simultaneous choice of invariant representatives at the site is needed. This proves Functional Choice. The Gallin lift uses inverse image under $j$, likewise invariant.

The root arguments for modal 5, Strong Actuality and necessary distinctness of each distinct pair apply verbatim. Finite Inextensibility and Finite Weak Rigidity use the two testers of the returning family. The first has full ordinary site table with an arbitrary root coordinate. The second uses the complements of $j$-fibers, invariant regardless of the omitted root tuples. All current predicates at the root are still available, so the native finiteness computation there is unchanged.

## Three failures

At the site, partition the streams by the sequence of their pair labels, leaving each fixed symbol its own label. This equivalence has invariant current graph. An admitted transversal would have finite support $S$. For $m\notin S$ the class of streams wholly in pair $m$ is preserved by the constant swap of that pair, with no member fixed. This contradicts unique selection. For Relational Choice use the invariant serial relation requiring on the constant $r_m$ stream such a stream wholly in pair $m$, and allowing any output otherwise. The same swap fixes the input but moves any chosen output.

Finally consider the coextension class of unary predicates on individuals with extension $E=\{u:u(\infty)=d_m^0\}$. This extension is supported by $\{m\}$ and has spellings. If one admitted field selects a unique predicate $(P,a)$ for every extension, choose $m$ outside its finite support. Every group element acting only on pair $m$ and only at finitely many positions fixes $E$, and hence fixes $(P,a)$. Let $g$ be the constant swap of pair $m$. At each finite $k$, a swap through $k$ alone has exactly the same $\rho_k$ as $g$, so $(gP)(k)=P(k)$. Both tables are eventually constant through $\infty$, thus $(gP)(\infty)=P(\infty)$. This contradicts $g[E]\ne E$. This is failure of Transversal at individual arguments. The three current failures at the site defeat their necessitations at the root, since each is seen on every entrance.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
