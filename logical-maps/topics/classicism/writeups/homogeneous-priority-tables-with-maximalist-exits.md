# Relational Choice, maximalist exits and tagged returns

Two constructions in ZFC separate Relational Choice from the indicated principles. In both, extensions used for quantification are actual sets of domain objects, whereas identity is equality of the intensional objects, not equality of their current extensions.

We use the following tests from the definitions. To disprove weak inextensibility of $F$, it suffices to find $X$ with $\Box X[\bar a]$ for every current tuple but $F\not\le X$. Weak rigidity additionally requires $\Box F[\bar a]$ for every current instance. Finite Weak Inextensibility implies the other three indicated finiteness principles by the defining implications between their antecedents.

## 1. Homogeneous tables with exits

Start with the priorities and word reduction of **Least-priority tables with homogeneous tails**. Thus $I=\omega_1\times\mathbb Q$ lexicographically, $G=\operatorname{Aut}(I,<)$, and a support is a bound $c$ whose initial-segment pointwise stabilizer $G_c$ fixes the object. Countably many supports have a common bound. Each $G_c$ acts transitively above $c$, by the interval-isomorphism argument for countable dense orders. Fix a free ultrafilter $U$ on $\omega$. Nonempty words reduce to their first letter of least index, with letters $H_{i,n}$.

### Exit data

Take as individuals distinct tokens for all individual names and one additional token, with trivial action. For every consistent signature formula in Possibility+ and every tuple of these individuals satisfying its guard, take a Henkin interpretation $M_d$ of C making the formula true at a tuple of witnesses. Include the empty tuples. Furnish a map $h_d$ from the current individuals to its individuals taking the displayed tuple to the witnesses and the tokens of individual constants occurring in the formula to their interpretations. The guard makes these prescriptions compatible. Interpret the remaining individual constants at this exit by the images of their tokens, choosing unspecified images arbitrarily. This changes no truth required at the exit.

For clarity, the Henkin interpretations here need only the ordinary syntactic construction. Add fresh parameters for the free witnesses, extend the consistent theory by existential witnesses using fresh typed parameters, and complete it to a maximal consistent witnessed theory, iterating the witnessing construction so every formula is covered. Fresh-parameter generalization gives conservativity at each witnessing step. Use closed terms modulo provable identity in the completed theory, application by term application, and abstraction by substituting representatives of the free parameters into the abstract. Identity substitution makes these operations independent of representatives. The truth lemma follows by induction, with the witness property for quantifiers. Conversion and the C identities hold by construction. In particular no full-set interpretation or extra consistency assumption is needed. The exits form a set. Reinterpreting unused names preserves the logical laws, since these names have no nonlogical axioms.

### Domains and interpretation

At each relational type $\tau=\bar\sigma t$, put $A=\prod D_{\sigma_i}$, including the singleton empty product. A representative consists of

$$
 (p(\epsilon),p(i,n), (v_d)_d),\qquad v_d\in M_{d,\tau}.
$$

The sets in the table are supported subsets of $A$, with $p(i,n)=p(\epsilon)$ above some cutoff. Equality requires equal current sets, equality of entire sets almost everywhere in each row separately, and literal equality of all exit coordinates. The group reindexes priorities and acts on argument sets, leaving exit coordinates fixed. Every representative is supported: bound its cutoff and the supports of the countably many exceptional entries and the current entry. All supported current extensions are available.

Residuals shift the table by concatenation and **retain every exit coordinate**. At $H_{i,n}$ the new table has current set $p(i,n)$, unchanged rows below $i$, and constant rows $p(i,n)$ from $i$ onwards. Equivalent representatives give equivalent residuals for almost every column of each row. Individuals do not shift; their exit coordinates are $h_d$.

Use the usual invariant current logical extensions, constant through the table, with the logical interpretations at the exits. In particular identity tests equality of whole objects and quantification tests fullness of the current extension. Give relational signature names full constant tables with their prescribed exit interpretations.

For term formation use the application and abstraction rules of homogeneous priority tables. Explicitly, at word $w$ evaluate the outer parameters at their residual classes. For application take the section of the operator's current extension at the resulting argument; for abstraction collect the sections given by evaluating the body with the bound variable ranging over the entire current domain. At each exit take the interpretation of the term in $M_d$ on the exit assignments, including for abstraction the full local quantifier domain of that interpretation.

Here are the closure checks for this enlargement. Both table rules are equivariant functions of the shifted parameter classes: for abstraction one changes the bound argument by the group bijection. Their outputs are therefore supported. Above a common parameter cutoff all residuals are unchanged, giving the required tail. Changing representatives preserves the whole output set almost everywhere in each row, since only finitely many outer parameters need simultaneous agreement. No intersection over bound arguments is involved. The exit rules are independent of representatives and equivariant for their trivial action.

The chosen term representatives commute with residuals, by concatenation for the table and invariance for the exits. Substitution follows inductively, including under abstraction. Thus beta conversion holds by taking sections at each word, and eta by recovering all sections; both hold at the exits as well. Current truth is classical with literal identity and unrestricted quantification over the constructed domains. These facts validate H. An H-provable biconditional agrees on every shifted assignment and every fresh bound tuple, hence gives equal abstract tables; the exit abstracts agree by C there. This verifies Logical Equivalence and therefore C. Supported singletons also give literal identity if identity is expressed by indiscernibility.

### Maximalism and finiteness

A required possibility holds because its chosen exit makes the formula true: the negation cannot equal top in that coordinate. This proves the signature Possibility+ schema and its pure restriction. For a closed identity not provable in C of the signature, its negation is consistent and has an empty-tuple exit. The two terms consequently differ at that exit. The pure version follows as well, by conservativity of adjoining uninterpreted names.

For completeness, let $F$ have infinitely many current instances and choose distinct tuples $b_n$ among them, with representatives. Choose $k$ above all their cutoffs and that of $F$, and $j>k$. For any representative tuple $a$ there is at most one $n$ with $[a_{H_{j,n}}]=b_n$. Indeed, shifting such an equality at $H_{k,m}$ gives $[a_{H_{k,m}}]=b_n$ for almost every $m$, since the earlier priority wins and the chosen representatives of $b_n$ are fixed there. Two hits contradict distinctness.

Take $X$ full except that its row $(j,n)$ omits $b_n$, and give it top at every exit. This is admitted. The preceding calculation gives $\Box X[a]$ for every tuple, including the exit tests, whereas the whole-set inclusion test at row $j$ fails in every column. Thus $F$ is not weakly inextensible.

In this construction and the next, ordinary finite extensions are internally finite: the ordinary Frege numerals count them by induction. Conversely the set of denotations of the ordinary numerals is invariant, since they are closed logical terms, and is an admitted inductive property. Thus the internal finite cardinalities introduce no additional sizes. The empty argument tuple causes no exception.

### Failure of selection

Use scalar objects $a_i$ positive just at row $i$, with bottom exit coordinates and false current bit. They are distinct and $ga_i=a_{gi}$. Put $A_0=\{a_i:i\in I\}$. The current extension

$$
 \{(a_i,a_j):i<j\}\;\cup\;\{(x,\bot):x\notin A_0\}
$$

is invariant and serial, hence available. A functional subrelation would have a current extension supported at some $c$. For $i>c$ its output at $a_i$ must be $a_j$ for some $j>i$. An element of $G_i\subseteq G_c$ moves $j$ while fixing $i$, forcing a second output. This proves failure of Relational Choice independently of the exit coordinates.

## 2. Tagged returns

Use individuals consisting of fixed anchors $u_i$ and pairs $v_i^0,v_i^1$ for $i\in\omega$. The group $G=\prod_{i\in\omega}\mathbb Z/2$ independently flips the pairs. Support now means invariance under the subgroup fixing a finite set of coordinates. Each supported object has finite orbit. Use a free ultrafilter $U$ on $\omega$.

### Two sorts of domains

Denote the current and auxiliary domains by $D$ and $B$. At the individual type both are the given individuals, and the tag map $r:B_e\to D_e$ is the identity. Recursively at $\tau=\bar\sigma t$ put $A_D=\prod D_{\sigma_i}$ and $A_B=\prod B_{\sigma_i}$. A current representative is

$$
 p=(E,(E_n)_{n\in\omega}),\qquad E\subseteq A_D,\quad E_n\subseteq A_B,
$$

with one finite support for the entire vector, the column indices being fixed. Identify representatives with equal $E$ and almost everywhere equal entire $E_n$. An auxiliary object is a pair $(p^*,L)$ with $p^*\in D_\tau$ and $L$ a supported subset of $A_B$. Its tag is $p^*$ and its local extension is $L$. The entrance of a representative is $s_n p=([p],E_n)$; on individuals it is the identity. Thus $rs_np=[p]$, and equivalent representatives have equal entrances almost everywhere. All definitions recurse on argument types, not on the sizes of the domains.

### Term rules and conversion

Logical constants have the ordinary local extensions at both sites, with every current column the auxiliary logical extension; auxiliary tags are the current logical objects. Use the analogous prescription for top relation names and fixed-anchor individual names.

At the current site evaluate application by taking the current section, and abstraction by taking all current sections of the body. For the $n$th column use those same local rules at the auxiliary site on the entrance parameters. At the auxiliary site use ordinary local section and abstraction rules over $B$, and give each resulting term the tag of its current interpretation on the tagged parameters. In particular auxiliary quantifiers range over all auxiliary objects, not just entrances.

These are simultaneous inductions on terms: the local extension rules use only subterms, and the auxiliary tag uses the current interpretation just constructed. Equivariance gives a single support for the current vector from supports of the free representatives, including when a local rule ranges over a whole domain. Almost-everywhere agreement of the finitely many entrances gives independence of representatives even for abstractions. Directly by the rules, for every term $M$ and representative assignment $a$,

$$
 s_n P_M(a)=\llbracket M\rrbracket_B(s_n a),\qquad
 r\llbracket M\rrbracket_B(b)=\llbracket M\rrbracket_D(rb).
$$

These identities give substitution by induction. Beta and eta follow by sections for current extensions, columns and auxiliary extensions, with auxiliary tags following from the current identities. At both sites identity is literal and truth is classical; supported singleton extensions are available. This validates H at both sites. An H-provable biconditional gives equal extensions of its abstracts at both sites on all assignments, hence equal current vectors and equal auxiliary tags as well. Thus Logical Equivalence holds. At the current site necessity tests current truth and almost-everywhere auxiliary truth on entrances, by equality to top.

### Plenitude

There is an equivariant choice of raw representatives for the current objects at each relational type. Indeed, for an object $z$ start with any representative $p$. Its orbit is finite, so among the translates by the stabilizer of $z$ there are only finitely many distinct vectors. Each agrees with $p$ almost everywhere. On the common large set all these translates agree columnwise; replace the other columns of $p$ by empty sets. The result represents $z$ and is fixed by its stabilizer. Choose such a vector for one member of each orbit and transport it equivariantly.

Now let an admitted functional graph have current function $f:D_\sigma\to D_\tau$, with $\tau=\bar\rho t$. The function is equivariant under a finite-support stabilizer. Write the chosen representative of $f(a)$ as $(E^a,(E_n^a)_n)$. Define an operation $X$ by the current sections $E^a$ at $a$, and the column sections $E_n^{r b}$ at every $b\in B_\sigma$. Equivariance of the representative choice gives one finite support for this entire vector. At the entrance of any representative of $a$ its tag is $a$, so the application $Xa$ has precisely the chosen vector of $f(a)$. This proves literal representation, including when the output is propositional, and proves every Plenitude instance.

### Finite Weak Rigidity and failure of Relational Choice

Suppose $F$ is weakly rigid with infinite current extension $E$. Fix a finite-support stabilizer for its representative. Its orbits on $E$ are finite, so choose distinct orbits $O_k$ and representatives $b_k\in O_k$, with raw tuple representatives. By necessary persistence of each instance,

$$
 A_k=\{n:s_n b_k\in E_n\}\in U.
$$

Let $k(n)$ be the largest $k\le n$ with $n\in A_k$, leaving it undefined if none exists. For each fixed $l$, the set where $k(n)\ge l$ is large, since it contains $A_l\cap\{n:n\ge l\}$.

Make $X$ currently full. In column $n$ omit exactly the auxiliary tuples whose componentwise tag belongs to $O_{k(n)}$, omitting nothing if undefined. The single chosen stabilizer fixes every orbit setwise, so this vector is admitted. Any fixed current tuple has entrance tags equal to itself and thus encounters omissions only on a small set. Consequently $\Box X[a]$ holds for every tuple. But on the large set where $k(n)$ is defined, $s_n b_{k(n)}$ belongs to $E_n$ and is omitted. This contradicts weak inextensibility, proving Finite Weak Rigidity.

Finally take the invariant serial relation sending $u_i$ to either member of the $i$th pair and every non-anchor to $u_0$. Its current extension is admitted, for example with empty auxiliary columns. A proposed functional subrelation has finite support. Flipping a pair outside that support fixes its input anchor and exchanges its only two permitted outputs, contradicting functionality. Thus Relational Choice fails at the current site also in this model.
