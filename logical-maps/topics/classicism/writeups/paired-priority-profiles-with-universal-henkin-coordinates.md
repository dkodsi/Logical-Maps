# Universal Henkin coordinates on paired priority profiles

There is a single model satisfying Possibility+, Distinctness and Finite Weak Rigidity in which a 5-necessary proposition is not two-hat necessary. The construction extends **Paired priority profiles** by attaching an entire family of mandatory algebraic coordinates to every state. Crucially, a coordinate records a denotation, not merely its current extension.

## The family of coordinates

Fix a set-sized signature $\Sigma$. Take an infinite set $D$ containing distinct representatives of its individual constants. Enlarge the signature by an individual name $k_d$ for each otherwise unnamed $d\in D$, writing $k_d$ also for the original name when there is one.

For every request consisting of a $C(\Sigma)$-consistent formula $P(\bar x)$ in the Possibility+ schema and a tuple $\bar d$ in $D$ satisfying its distinctness provisos, take a Henkin coordinate $j$ satisfying
$$P(\bar k_{\bar d}).$$
Include requests with no free variables. The sentence is consistent: the substituting names are distinct and absent from $P$, so a refutation would give a refutation with the corresponding free variables. Fresh signature extensions are conservative by replacing the finitely many new names in a purported proof by fresh variables and universally closing.

Here and below the coordinates can be obtained syntactically. Extend the consistent theory with witnesses for existential sentences using fresh constants of the appropriate types, and complete it to a maximal consistent Henkin theory. The witness step preserves consistency by fresh-constant generalization; iterating the completion and witness steps ensures witnesses also for formulas using newly introduced names. Use closed terms modulo provable identity in the completed theory. Substitution of identicals makes application well-defined, and abstraction with parameters is interpreted by substituting closed representatives for the parameters. The ordinary truth lemma follows by induction, using the witnesses for quantifiers. In particular identity is literal equality of denotations, and the equations of $C$, including Logical Equivalence, hold. This construction requires only set-sized languages and ordinary choice.

Write $E_{j,\tau}$ for these type domains, $\rho_j(d)$ for the denotation of $k_d$, and $\top_j,\bot_j$ for the appropriate propositional denotations. Keep the entire family fixed throughout the construction.

## Profiles and their coordinates

Use the two ordinary sites of **Paired priority profiles**: $W$ consists of countably many pairs, and $V$ adds the singleton block $\{*\}$. Ordinary arrows are all maps taking each block into a block. Write composition in travel order. The points of these sites are auxiliary; the individual domain at both is $D$, with identity ordinary and letter actions. At coordinate $j$ its interpretation map is $\rho_j$.

At each site choose increasing finite sets $M_n$ exhausting its points. Add loops $H_{i,n}$ and $R_i$ for natural numbers $i,n$. Construct the relational domains by type induction. A state for type $\tau=\bar\sigma t$ has a site, finite pin $S$, natural cutoff $c$, a current row in the power set of the product of the argument domains there, and a vector
$$ (b_j)_j\in\prod_j E_{j,\tau}.$$
For no arguments the product of argument domains is a singleton.

The state transitions obey the following laws.

* Ordinary arrows act functorially. Arrows to the same site agreeing on $S$ give the same state, whose pin is contained in the image of $S$ and whose cutoff is at most $c$.
* Letters of priority greater than $c$ fix the state. After $H_{i,n}$ the cutoff is at most $i$ and the pin is contained in $S\cup M_n$. The composite $H_{i,n}R_i$ restores the original state exactly.
* There are no further restrictions on returns or on outputs.

A raw profile is the table of rows **and vectors** at all finite paths from a starting state. Identify two tables when they agree throughout a prefix-closed tree containing the root and retaining at every node all ordinary arrows, all returns and cofinitely many entrances of each priority. Call such trees broad. Finite intersections and continuation trees are broad. Thus ordinary arrows and returns act on classes, and equivalent representatives have equivalent entrance residuals eventually at each priority. The coordinate at the root is well-defined on classes. These domains are sets: take the indicated subsets of the sets of tables, then their quotients.

## Interpretation and closure

Finite products of state systems use union pins and maximum cutoffs. Their outputs can be prescribed as any function of their states. In particular one can prescribe a current row as a function of the present parameter classes and site, and prescribe coordinate $j$ by evaluating a term in the Henkin structure on the present parameter coordinates.

Interpret individual names by their representatives in $D$. Relational names have full current rows at both sites and their designated coordinate denotations at every state. Logical operations use the usual current truth tables, diagonals and quantifier tests over the entire current domains, with their Henkin interpretations in the vectors.

More explicitly, for a raw environment $a$, let $v=[a_w]$ at path $w$. The application and abstraction rows are respectively
$$\{\bar z:(\llbracket N\rrbracket_v,\bar z)\in\operatorname{ext}(\llbracket M\rrbracket_v)\},$$
$$\{(b,\bar z):\bar z\in\operatorname{ext}(\llbracket M\rrbracket_{v[x:=b]})\}.$$
Their coordinates are the interpretations of $MN$ and $\lambda x.M$ at the corresponding coordinate environments. The product construction applies even to abstraction, since the outer parameter classes determine the row for all bound arguments simultaneously. Changing representatives preserves the parameter classes and vectors throughout a common broad tree.

On coherent raw representatives, taking the residual of a term table gives its table on the residual environment, by concatenation. Induction therefore gives substitution, using Henkin substitution coordinatewise. The row prescriptions and the coordinate equations give β and η at every path. Every current singleton test is available, since arbitrary site-dependent rows with constant vectors are allowed. Thus Leibniz identity at the paired sites is literal class identity, also for individuals. This validates H. An H-provable biconditional holds at all shifted environments with all bound arguments, so its abstracts have identical rows; their vectors agree by Logical Equivalence in every coordinate. This proves the required validation of $C$.

In particular $\Box p$, identity to top, requires truth on a broad tree **and** literal top denotations at every coordinate throughout that tree. Similarly $F\le X$ requires row inclusion and the corresponding coordinate inequalities throughout a broad tree. A true coordinate of $p$ suffices for $\Diamond p$: it prevents $\neg p$ from being identical to top.

Consequently every requested Possibility+ instance holds, by its designated coordinate. For any closed identity not provable in $C(\Sigma)$, its negation is consistent and has a coordinate witnessing distinct denotations. Equality at the initial site would force equality there. This proves Distinctness as well.

## Infinite rows fail weak inextensibility

We verify the stronger finiteness property at both paired sites. Fix a profile $F$ with infinite current row $U$ at site $C$, and choose $j$ above its initial cutoff. Thus $F_{H_{j,n}}=F$ for every $n$.

There exist $b_n\in U$ such that for every fixed raw tuple $a$ at $C$,
$$[a_{H_{j,n}}]\ne b_n\quad\text{eventually}.$$
Indeed, let $r$ be the return $R_j$ on tuple classes. If $r[U]$ is infinite, choose the $b_n$ with distinct returns. Otherwise choose an infinite fibre with return represented by $u$, and at index $n$ avoid $[u_{H_{j,n}}]$ in that fibre. A hit forces $[a]=[u]$, and equivalent representatives agree eventually at the entrances.

Construct a tester $X$ with a live base of cutoff $j$ and empty pin, and permanently full dead states. Base ordinary moves update the site. Higher letters stutter. An effective entrance pushes a frame storing the preceding state, push site, new cutoff $i$, and the identity map on $T=S\cup M_n$, where $S$ was the preceding pin. Ordinary moves postcompose the exposed map $f$; the exposed pin is $f[T]$. An effective return pops only at matching priority, at the push site, with $f$ identity on $T$; otherwise it goes dead. A pop restores the saved state. Dead states ignore letters. These rules satisfy all transition laws, including exact restoration after an immediate matching return.

Give $X$ top coordinates everywhere. Its rows are full except on a frame pushed directly from the base at $C$ by $H_{j,n}$, back at $C$ with the recorded map identity, where it omits $b_n$.

For each fixed raw tuple $a$, prune at every retained base node the finitely many entrances at each effective priority for which $M_n$ does not cover its current pin. At site $C$ also prune the finitely many hits at priority $j$ given by the preceding avoidance property applied to the actual residual tuple. Retain all other children.

After a retained base push the tuple pin is covered by $T$ and its cutoff is at most the frame cutoff. During exposure of a frame the tuple is its post-push state transformed by the ordinary composite recorded on $T$. Ordinary composition and higher-priority stuttering preserve this assertion. A nested push covers the current tuple pin, and a successful nested pop restores the tuple because the returning composite fixes that covered pin before the matching return. This proves the invariant by induction on completed excursions.

Thus every displayed omission is passed by the tuple. Since the tester has top coordinates, $\Box X[a]$ holds for every fixed tuple. Yet every immediate $H_{j,n}$ omits a member of $F(H_{j,n})$, so $F\not\le X$. This refutes weak inextensibility of $F$.

Finite current rows are Frege-finite by the finite induction for zero and successor, with finite rows available by unions of singleton tests. The argument applies to every arity, including zero. Since weak rigidity includes weak inextensibility, Finite Weak Rigidity follows without any additional characterization of weak persistence.

## The local modal separation

Use the two results about varieties of necessity stated in **Paired priority profiles**: two-hat necessity implies 5-necessity, and 5-necessity satisfies Barcan.

Give $Y^{tt}$ full row at $W$, and at $V$ the propositions admitting a realization with starting pin omitting $*$. Use site-only rows and top property coordinates. The latter row is proper: a proposition remembering the ordinary image of $*$, testing whether it is $*$ at $V$, and ignoring letters can distinguish two ordinary arrows agreeing everywhere except at $*$. Put $P=\forall z\,Yz$.

Fix a proposition $z$ at $W$. Cover its pin by a finite union $S$ of pairs and choose a cutoff at least its cutoff. Use the preceding stack for a proposition $q$, now with a base recording the ordinary composite restricted to $S$, initially identity, and pin its image. Output truth exactly at a live base at $W$ with recorded map identity on $S$. Give $q$ bottom coordinates everywhere.

The stack invariant now applies to $z$ without pruning. At a live base its state is its initial state transported by the base composite. If that composite is injective on $S$, its image misses $*$, so $Yz$ holds. Noninjectivity cannot be undone at a live base. Hence at a base failing $Yz$, or at a dead state, $q$ stays false permanently, giving $\Box_{\ne}\neg q$ with witness top.

At a nonempty frame use a fresh empty-pin stack starting with the current cutoff, tracking effective pushes and matching returns, ignoring ordinary maps, and becoming permanently dead on an unmatched effective return. Let $v$ be true while live, with bottom coordinates. Regaining $q$ requires removing the old frame, hence an unmatched return for the fresh stack. Wherever $q$ subsequently holds, $v$ is therefore literally bottom. This gives $\Box(\Diamond v\to\neg q)$, including the coordinates since $q$ has bottom coordinates. Thus $\Box_{\ne}\neg q$ holds at every required frame. As $Yz$ has top coordinates, the whole argument gives $\hat{\hat\Box}Yz$ at $W$. The two cited results now yield $\Box_5P$.

Finally take the ordinary inclusion $i:W\to V$, where $P$ fails. For any true $q$ at $W$ and true $s$ at $V$, choose a pair disjoint from a pin of $s$. Let $f:V\to W$ fix $W$ and send $*$ into that pair, and let $g:W\to V$ collapse the pair to $*$ and otherwise be inclusion. Then $if$ is identity and $fg$ fixes the pin of $s$. At $f$, therefore, $q_i$ is true and $s$ is possible. No $s$ witnesses $\Box_{\ne}\neg q_i$. All these arrows are mandatory, so no true $q$ witnesses two-hat necessity of $P$.

This establishes the local failure simultaneously with both signature schemas and Finite Weak Rigidity.
