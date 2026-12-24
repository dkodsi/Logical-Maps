# Priority profiles with glued constants

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

Work in ZFC with any set-sized signature $\Sigma$. We extend the [priority profiles](priority-profiles.html) by allowing a new kind of letter. This permits one interpretation of all the names witnessing Logical Necessity.

## Extra letters and the interpretation

Use one individual. Enlarge the priority alphabet $H_{i,n},R_i$ ($i,n\in\mathbb N$) by a letter $G_A$ for every sentence $A$ of $\mathcal L(\Sigma)$. The new letters have **no index**. At relational type $\sigma_1\cdots\sigma_k t$, with argument product $D$ formed from the lower domains, profiles give subsets of $D$ at finite words, hence bits at $t$. Write $p_w(u)=p(wu)$. At each residual $q=p_w$ impose three laws of equality of raw functions.

1. Some finite cutoff $c$ gives $q_L=q$ for every indexed letter $L$ of index above $c$.
2. $q_{H_{i,n}R_i}=q$.
3. $q_{H_{i,n}L}=q_{H_{i,n}}$ for every indexed letter $L$ of index above $i$.

A broad tree contains the empty word, is prefix closed and at every retained node retains every $G_A$, every return and all but finitely many $H_{i,n}$ for each $i$. Take classes of profiles agreeing at every word of some broad tree. Current extension uses the empty word. Broad trees are closed under finite intersection and have broad continuations at retained words. Thus on a witnessing tree the entire shifted classes agree at each retained node. Every return and every $G_A$ act on classes. For fixed $i$ equivalent representatives have equal entrance classes eventually in $n$, which is all we use of individual entrances.

Use the term interpretation of the priority construction, treating all nonlogical names in a term as additional free parameters before assigning them. For a finite raw environment $a$, a rule on the current classes evaluated at $[a_w]$ gives an admitted profile, since the three equations hold componentwise using the maximum cutoff at each residual. Representative independence follows by finite intersection and continuation. Application takes the current operator slice at the operand's value there. Abstraction takes the body's current extension for every argument in its domain with the same shifted outer parameters. These are single rules on the finite environment, including when a bound variable ranges over the whole domain. The raw denotations commute with shifting by concatenation, yielding substitution and the $\beta$ and $\eta$ identities at every word. Current logical tests are classical, and all current subsets occur as constant profiles, so Leibniz identity agrees with class equality. This gives H. H-provable equivalence at all shifted assignments and all bound arguments gives equality of the abstract profiles, hence Logical Equivalence and C. A box requires truth throughout some broad tree. Pure closed sentences have constant profiles.

## Choosing the name assignments

For each sentence $A$ realizable in this pure model by assigning its constants, fix one such assignment, extended to the other constants by defaults. For other sentences take default assignments. For every relational name $c$ choose raw representatives $p_{A,c}$ of these prescribed values. Give $c$ any fixed extension on words with no new letter and set
$$
 P_c(wG_Au)=p_{A,c}(u)
$$
when $w$ has only indexed letters. Before the first new letter every indexed letter fixes the whole residual, so the displayed prescriptions satisfy all three laws there. Afterwards the laws hold in the chosen raw profile. This proves admission without a common cutoff across the prescribed values.

If a pure matrix $P$ has actual witnesses, then $A=P[\bar c]$ is realizable for distinct matching constants. After the mandatory $G_A$ it is true with the prescribed denotations and hence possible. Conversely a possible $P[\bar c]$ must be true at some word, since otherwise its negation holds on the full tree. The shifted representatives at that word give actual witnesses in the fixed domains. This proves the dual form of Logical Necessity for every instance, including the empty tuple.

## Necessary Finite Weak Inextensibility

Full availability of current extensions makes native finiteness agree with ordinary finiteness. The zero and successor definitions count finite tuples by induction, and the collection of standard numeral values itself has a current predicate, so exhausts the numbers. This includes the empty argument tuple.

Let $U$ be the infinite current extension of a relation $F$. Take $j$ above its cutoff so $F_{H_{j,n}}=F$ for all $n$. There exist $b_n\in U$ such that $[a_{H_{j,n}}]\ne b_n$ eventually for each fixed raw tuple $a$. Indeed, for the return $r=R_j$ on classes, if $r[U]$ is infinite take the $b_n$ with distinct returns. A hit requires $[a]=r(b_n)$. Otherwise choose an infinite fibre and a representative $u$ of its common return, then choose $b_n$ there different from $[u_{H_{j,n}}]$. Any hit requires $[a]=[u]$, and such representatives have eventually identical entrance classes.

Use a tester with a base of cutoff $j$ and full output. Above a live cutoff the indexed letters stutter. Other entrances push a frame with their own cutoff, and effective returns pop a matching frame or, on a mismatch or at the base, enter a permanently full state. **Every $G_A$ also enters that permanently full state**, regardless of the stack. Output is full except when the exposed frame is a push $H_{j,n}$ directly over the base, when it omits $b_n$. Matching push and return undo one another, higher indexed letters stutter after a push, and every residual has a cutoff. In particular a subsequent new letter respects every equality of residuals.

For a given tuple $a$, at each retained base word $w$ omit just those children $wH_{j,n}$ for which $[a_{wH_{j,n}}]=b_n$. This is a finite deletion there. Retain every other child. Each exposed omission frame still sees the tuple which passed at its original push. Higher indexed letters preserve that tuple by the third law, nested matched pushes restore it by the second, and neither an effective mismatch nor a new letter can ever lead to an exposed frame again. Thus the tester necessarily accepts each fixed tuple. Yet every initial $H_{j,n}$ gives a counterexample to inclusion of $F$ in the tester, and no broad tree can omit them all. Thus $F$ is not weakly inextensible. This proves the desired law at every argument tuple, and its closed pure instances have constant profiles, giving their necessity.

## Further verdicts at the empty word

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

These ordinary proofs adapt the [priority profiles](priority-profiles.html) arguments to the enlarged domains. We use constancy only for closed pure sentences. The assigned signature names can change at $G_A$.

### Two hats and 5-necessity

Use the tester's stack with initial cutoff $j$, now calling the absorbing state dead. Every $G_A$ kills the stack. Let $L_j$ mean live and $q_j$ mean live with no frames. These bits obey the three laws. A matching entrance and return either both stutter or restore the full state, including its response to every future sentence letter.

Given a true $p$, take $j$ to be a root cutoff of a raw representative. Each time $q_j$ holds, the whole residual of $p$ is the original one. Indeed higher indices fix it at the base. At a push save the preceding residual. Law 3 makes higher indices stutter above the new frame and law 2 restores the saved residual on a matching return, inductively through nested frames.

Where $p$ is false the stack is therefore dead or nonempty. If dead, $v=\top$ witnesses $\Box_{\ne}\neg q_j$. Otherwise start a fresh $v=L_i$ there, with $i$ the exposed cutoff. While live it tracks exactly the frames added above that old frame. Removing the old frame requires an unmatched return for $v$, and a sentence letter kills both stacks. Thus wherever $q_j$ is regained, $v$ is permanently false. This proves $v\land\Box(\Diamond v\to\neg q_j)$ at the starting word. Hence $\Box(\Diamond_{\ne}q_j\to p)$ holds on the full tree at the root. The true $q_j$ witnesses $\hat{\hat\Box}p$, giving [[necessary-truth-implies-two-hat-necessity]] by purity.

For one witness take $p=q_0$ itself. Another is the bit $a$ for an even number of index-zero letters, ignoring every $G_A$. Its matching pairs toggle twice or never. Both truths are 5-necessary by the C inequality $\hat{\hat\Box}\le\Box_5$ (Background, Varieties of necessity). Both are false at every first $H_{0,n}$. Yet for any true $u$ its raw representative satisfies $u_{H_{0,n}R_0}=u$. The mandatory return gives $\Diamond u$ at each such entrance, so no broad tree witnesses $\Box(\Diamond u\to p)$ for either example. This refutes [[two-hat-implies-nd-necessity]] and [[five-implies-nd-necessity]] without an action of individual entrances on classes.

At every word $R_0$ toggles $a$, giving $\Box\Diamond a\land\neg\Diamond\Box a$ and refuting [[mckinsey]]. Wherever $a$ holds take a fresh $L_0$ there. Two successive $R_0$'s give first $\neg a$ and then $a\land\neg\Diamond L_0$. Thus no true residual of $a$ satisfies the condition required by [[irrecoverability]] or by [[grz]].

### Splitting and size

For a nonbottom relation $F$ choose $j<k$ above its cutoff. Give a cutoff-$k$ stack false live output and two absorbing states. Death by $R_j$ at the base gives permanent truth. Every other death, including by $G_A$, gives permanent falsity. Both absorbing states remain fixed under all letters. This bit and its complement restrict $F$ to disjoint parts recovering $F$ after $R_j$ and $R_k$ respectively. Neither part is bottom, for a broad witness of emptiness would survive the indicated return. The opposite settlements also refute [[modal-dot-two]].

This proves [[necessary-atomlessness]] at $t$. No relational type has self-atoms either. A nonbottom self-atom would have a nonempty extension somewhere on a broad tree requiring atomhood whenever instantiated, contrary to splitting there. Both strong-atom implications for atoms and self-atoms thus hold necessarily.

For $i<j$, $R_j$ preserves $L_i$ and kills $L_j$. The distinct $L_j$ give [[necessary-axiom-of-infinity-t]] and refute [[finitude-r]]. Taking $j$ above the cutoff of any proposed true vicinity preserves it at $R_j$ while making $L_j$ impossible, refuting [[vicinity]] and hence [[actuality]]. At $e$ the singleton refutes [[infinity-e]]. Even the second successor of zero, a finite cardinality, has no instance there. Its pure existence sentence is constantly false, refuting [[potential-infinity-e]].

### Choice

Use a constant reflexive well-order of each enlarged domain. Every nonempty extension at every word has a least member, proving [[modal-well-ordering-r]]. Keeping the least output of each nonempty fibre at each word preserves the raw equations as a fixed operation on extensions. The resulting subrelation is functional throughout any broad tree witnessing necessary seriality. This proves [[necessary-modalized-relational-choice-r]] by purity.

The pure numerals $d_k$ of type $\nu_t=(tt)t$ are distinct since properties of propositions realize every finite size. Take the constant graph sending $d_k$ to $L_k$ and every other input to $\top$. A selecting operation would be fixed by $R_k$ for $k$ above its cutoff. That return also fixes $d_k$, hence their application, yet changes $L_k$. This refutes [[functional-choice-r]].

### Countable joins and analysis

For $C\subseteq\mathbb N$ let $P_C$ mean that a live cutoff-zero stack has exactly one frame, labelled by $n\in C$. Partition the naturals into infinite blocks $B_k$, for example by the exponent of two in $n+1$. The $P_{B_k}$ differ on infinitely many first entrances. Their current field is countable relative to $t$ by the constant graph pairing them with $d_k$.

Any representative of an upper bound $z$ accepts cofinitely many first $H_{0,n}$ in each block. Take the least accepted $n_k$ there and put $D=\{n_k:k\in\mathbb N\}$. Then $z\land\neg P_D$ is strictly smaller, since a broad tree cannot prune all these entrances. For each fixed $k$, delete $H_{0,n_k}$ at every node. This broad tree makes $P_{B_k}$ and $P_D$ disjoint, even after sentence letters. Intersect it with a witness of $P_{B_k}\le z$. The smaller bound therefore still works for every $k$, refuting [[countable-boolean-completeness-t]].

The assignment $C\mapsto P_{\bigcup_{k\in C} B_k}$ injects the power set of the naturals into $t$ by the same first-row test. Thus there is room for disjoint copies of the numbers and their subsets. Full current extensions supply successor and membership, giving a real number structure. Every such structure has an infinite number field. Rigidity would make that field weakly inextensible, contradicting the tester above. Hence [[analytic-necessitism]] and [[second-order-analytic-necessitism]] both fail at $t$. Both hold vacuously at $e$, where even the successor axioms are impossible. The sentence principles [[necessity-of-analysis]] and [[necessity-of-second-order-analysis]] hold since full current relations give categoricity and every closed pure sentence has a constant profile.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
