# Paired priority profiles

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

**Claim.** There is a model of Classicism satisfying every instance of necessary Finite Weak Inextensibility at which some 5-necessary proposition fails to be two-hat necessary. This is a ZFC construction combining the map's priority profiles with its two-object paired sites.

The point of the combination is that paired maps require finite pins, whereas a weak inextensibility tester must eventually protect the pin of **any** fixed tuple. At the $n$th entrance it may add the first $n$ points to its pin. These temporary points need no protection before the entrance.

## Sites and profiles

Use sites $W=\mathbb N$ partitioned into consecutive pairs, and $V=W\cup\{*\}$ with the additional singleton block. Ordinary arrows are all maps between the sites sending each block into a block. Write paths in travel order, so $fh$ means first $f$, then $h$. At each site we also have priority letters $H_{i,n}$ and $R_i$ for $i,n\in\mathbb N$, loops at the site of index $i$ in the sense of priority. At each site choose nested finite sets $M_n$ exhausting the site. These points index arrows only. The type $e$ has a single member at both sites, fixed by all moves.

Construct the relational domains at both sites simultaneously by induction on type. For a tuple of argument types, write $D_C$ for the product of the corresponding domains at site $C$ (a singleton for no arguments). A raw profile from $C$ assigns to each finite path $w$ out of $C$ a subset of $D_{\operatorname{end}(w)}$. Use the profiles given by the following deterministic systems with a chosen starting state. Each state has a site, an output subset there, a finite pin $S$ of points of that site, and a natural cutoff $c$.

* Ordinary arrows act on states, obeying identity and composition. Arrows to the same target agreeing on $S$ give the same next state. Its pin is contained in the image of $S$ and its cutoff is at most $c$.
* Letters of priority greater than $c$ fix the state. An entrance $H_{i,n}$ followed by $R_i$ restores it exactly. Immediately after $H_{i,n}$ the cutoff is at most $i$ and the new pin is contained in $S\cup M_n$ at this site.
* No other requirements are imposed on a return.

States are auxiliary. Only the resulting table of outputs enters the domain. In particular one may always take residuals $P_w(v)=P(wv)$ by starting at the state reached. All profiles form a set by separation on the set of tables.

A broad tree of paths contains the empty path, is prefix closed, and at every retained path keeps every ordinary arrow and every return, and for each $i$ all but finitely many entrances $H_{i,n}$. Identify profiles agreeing in output at each path on some broad tree. These classes form the domain, with current extension the output at the empty path. Finite intersections and trees of continuations at retained paths are broad. Thus agreement on a tree implies equality of residual classes at every retained path. In particular ordinary arrows and returns act on classes. Entrance sequences at a fixed priority agree eventually for equivalent representatives. Single entrances need not descend to classes.

## C and finiteness

For finitely many raw parameters, take the product of their state systems over the common site. The union pin and maximum cutoff obey all the stated bounds, including the pin bound on entrances. At each state we may output **any** site-dependent function of the parameter classes at that state. Changed representatives preserve all these classes at every retained path on a common broad tree. In particular, any extension prescribed separately at each site occurs by using just the site as state, with empty pin and cutoff zero, and ignoring priority letters.

For clarity, variables have their supplied raw representatives. Logical constants have the ordinary current truth tables, diagonals and quantifier tests on the entire domains at each site. Nonlogical constants are the individual or relational top. A class is determined by Leibniz tests since all singleton extensions are available. For raw environment $a$ put $v=[a_w]$ at path $w$. Write $\operatorname{ext}$ for current extension. The rows of application and abstraction are
$$
\begin{aligned}
P_{MN}(a)(w)&=\{\bar z:(\llbracket N\rrbracket_v,\bar z)\in
 \operatorname{ext}(\llbracket M\rrbracket_v)\},\\
P_{\lambda x.M}(a)(w)&=\{(b,\bar z):\bar z\in
 \operatorname{ext}(\llbracket M\rrbracket_{v[x:=b]})\}.
\end{aligned}
$$
The product observation applies, with equality of the outer parameter classes handling all bound arguments simultaneously. Concatenation gives $P_M(a)_w=P_M(a_w)$ on the coherent raw representatives. Induction gives substitution, using this identity for the substituted term under a binder. The displayed rows give β and η at every path. This validates H. A biconditional proved in H holds at all shifted environments with every value of any bound arguments. Its abstracts therefore have identical tables, validating Logical Equivalence and C.

Necessity is identity to top, hence truth along some broad tree. In particular $\Box X[a]$ requires $[a_w]\in X(w)$ throughout some broad tree, while $P\le X$ requires $P(w)\subseteq X(w)$ throughout some broad tree. Every closed sentence holding at both sites holds necessarily. Ordinary finiteness agrees at both sites with Frege finiteness. Zero and successor count the current extension by induction, and the set of standard numeral denotations is available as an inductive property at each site.

## Every infinite relation fails weak inextensibility

Work at either initial site $C$. Take a raw $P$ with infinite current extension $U$ and priority $j$ above its starting cutoff. Thus $P_{H_{j,n}}=P$. There are $b_n\in U$ with
$$
 \forall a\quad [a_{H_{j,n}}]\ne b_n\quad\text{for all but finitely many }n       \tag{1}
$$
for fixed raw tuples $a$ at $C$. Let $r$ be the return $R_j$ on tuple classes. If $r[U]$ is infinite choose pairwise distinct returns, so a hit requires $r(b_n)=[a]$ and occurs at most once. Otherwise choose an infinite fibre in $U$ with return represented by $u$, and at each $n$ avoid $[u_{H_{j,n}}]$ in that fibre. A hit forces $[a]=[u]$, so eventual agreement of the entrance sequences proves (1).

Use a tester with a live base at either site, initially at $C$, cutoff $j$ and empty base pin. Ordinary moves at the base simply update the site. There is a permanently full dead state at each site. At a live state higher letters stutter. An effective $H_{i,n}$ pushes a frame remembering the preceding state, the push site $D$, cutoff $i$, and the finite set $T=S\cup M_n$ for the preceding pin $S$ at $D$. It stores the identity on $T$ as a map into the present site. Ordinary moves postcompose the stored map $f$ into the new site. The exposed pin is $f[T]$. Lower frames remain stored unchanged. An effective $R_i$ pops only when the top frame has cutoff $i$, the current site is its push site and $f$ is identity on $T$. It then restores the saved preceding state. Every other effective return goes dead.

The state rules hold exactly. In particular ordinary moves read only the exposed pin, an immediate matching return after a push restores the state, and if a push stutters so does its matching return. The output is full except on a frame pushed directly from the base at $C$ by $H_{j,n}$ when the current site is again $C$ and $f$ is identity on $T$. On that frame omit $b_n$.

Fix a raw tuple $a$ with a product state system. At a retained base node $w$, omit the children $H_{j,n}$ for which $M_n$ does not yet contain the current tuple pin. Also, when the current site is $C$, omit children with $[a_{wH_{j,n}}]=b_n$. These deletions are finite by exhaustion and (1) applied to $a_w$. At the base also delete the finitely many children **at each other effective priority** with $M_n$ not containing the current tuple pin. Elsewhere keep all children.

To verify the test, immediately after a retained push from the base the tuple pin is contained in $T$, and its cutoff is at most the exposed frame cutoff. These bounds persist inside the stack. Higher letters stutter for the tuple, ordinary arrows carry its pin into $f[T]$, and a nested effective push includes the exposed pin and its own $M_n$ in the next $T$. During exposure of any frame the tuple state is the state just after that push transformed by the ordinary composite recorded on $T$. Indeed composition handles ordinary moves. When a nested frame pops, the composite at that nested frame fixes its own $T$ pointwise and returns to the push site, hence restores the tuple's post-push state exactly before the matching return. That return restores its pre-push state. This proves the invariant by induction. At the base the tuple may change even on stuttering letters of the tester, so the pruning rule uses the actual state at every new base node.

Thus whenever an omission is displayed, the tuple is exactly as at its permitted push, and passes. Dead states always pass. Hence $\Box X[a]$ for each fixed tuple. But every direct entrance $H_{j,n}$ from the initial state omits a member of $P(H_{j,n})=U$. No broad tree witnesses $P\le X$. This proves Finite Weak Inextensibility at both sites and hence its necessary form.

## The gap between 5 and two hats

Work at $W$. Recall $\Box_{\ne}p=\exists v\,(v\land\Box(\Diamond v\to p))$ and $\hat{\hat\Box}p=\exists q\,(q\land\Box(\neg\Box_{\ne}\neg q\to p))$. Use the two theorems of C that two-hat necessity implies 5-necessity and the Barcan formula holds for 5-necessity (the map's background on varieties of necessity).

Give $Y^{tt}$ the full extension at $W$ and at $V$ precisely those propositions having **some** raw realization with starting pin omitting $*$. Use these site-only rows. The $V$ extension is proper. A proposition can remember the image of $*$ under ordinary moves, test that this is again $*$ at $V$, and ignore all priority letters. Its state pin is the remembered point. Any equivalent realization must agree at every single ordinary move and so cannot omit $*$ from its initial pin. Thus $P=\forall z\,Yz$ holds exactly at paths ending at $W$.

For every fixed proposition $z$ at $W$ we have $\hat{\hat\Box}Yz$. Choose a raw state for $z$, a finite union $S$ of pairs covering its pin, and a cutoff at least its initial cutoff. For the witnessing $q$ modify the tester stack above. The base now remembers the accumulated ordinary map on $S$, initially identity, and its pin is the image of $S$. Base ordinary moves postcompose. Higher priority letters stutter and effective pushes and returns work exactly as in the tester, including the test on $T$ before a pop. Output true just at a live base at $W$ with the stored map identity on $S$. This is admissible and true initially.

At a live base the entire raw state of $z$ is its initial state transported by a composite of ordinary arrows with the recorded restriction to $S$. This follows from the same stack invariant, now with the base pin and cutoff already covering $z$ and no deletions needed. If the recorded map is injective on $S$, its image misses $*$ since it sends each pair to a pair. Hence $Yz$ holds there. If it is noninjective, no further move can restore injectivity at a live base. Thus at a base where $Yz$ fails, or at a dead state, $q$ stays false permanently and $\Box_{\ne}\neg q$ holds with witness top.

At a nonempty frame use as witness $v$ a fresh live stack starting with the current cutoff. Ignore ordinary moves except for site changes, track effective priority pushes and matching pops, and go permanently dead on any unmatched effective return. Take $v$ true while live. This has empty pins and satisfies the state laws. Until the old frame is removed, its new nested priorities and the new stack's frames agree whenever $q$ can still return to truth. Removing that old frame requires an unmatched effective return for $v$. Consequently whenever $q$ next holds, $v$ has become permanently false. This gives $\Box(\Diamond v\to\neg q)$ and proves $\Box_{\ne}\neg q$ there too. Every path with $Yz$ false is covered, proving the two-hat claim.

Now every $z$ satisfies $\Box_5 Yz$, so 5-Barcan gives $\Box_5 P$. Yet take the ordinary inclusion $i:W\to V$. For any true $q$ at $W$ and true $r$ at $V$ choose a pair of $W$ disjoint from a starting pin for $r$. Let $f:V\to W$ fix $W$ and send $*$ into that pair. Let $g:W\to V$ be inclusion except for collapsing that pair to $*$. The trip $if$ is identity on $W$, and $fg$ fixes the pin for $r$ at $V$. Hence $q_{if}$ and $r_{fg}$ are true. Ordinary arrows are mandatory in every broad tree. It follows that $r$ cannot witness $\Box_{\ne}\neg q_i$, since at $f$ we have $q_i$ true and $r$ possible. Thus $\neg\Box_{\ne}\neg q_i$ holds at the inclusion, where $P$ fails. No true $q$ witnesses two-hat necessity of $P$.

This separates the two operators under necessary Finite Weak Inextensibility without assuming individual entrances act on quotient classes.

At either site, for each point take a proposition storing its ordinary image, ignoring priority letters and testing whether the image is the singleton point at $V$. Distinct starting points can be distinguished by maps into $V$ if they occupy different blocks. In particular there are infinitely many such propositions by choosing one per pair. Thus the Axiom of Infinity at $t$ holds at both sites and necessarily. At $e$ the second numeral is empty at both sites, refuting Potential Infinity and the Infinity Schema.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
