# Realizability models as action models

Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 27 December 2026. All three sections were checked by other Claude Opus 5.6 agents.

The model [[realizability-two-stack-bottoms]] was first given as a structure of entities at a single model $M$ of the valid sentences, with $\Box$ explained in terms of programs. This page shows that the models $M$ are the
worlds of an [[action-model|action model]] in which that structure is what is found at $M$. So $\Box$ is truth at all arrows. The same is shown, with further arrows, for
[[two-stack-words]] and [[two-stack-henkin-exits]].

Section numbers preceded by F refer to [Realizability: two stack bottoms](realizability-two-stack-bottoms.html). In each case we describe a category, let its arrows act on the entities, and show:

* *Transport:* each arrow preserves the values of all terms.
* *Separation:* if two entities of a relational type at $M$ are different, their images after some arrow from $M$ have different extensions.

This is enough. Replace each entity of relational type by the set of tuples $\langle h,\bar b\rangle$ such that $\bar b$ is in the extension of its image under the arrow $h$. By separation different entities are replaced by different sets, and by transport the
result is an action model (*Classicism*, §3.5) with the same domains, extensions and truths at $M$. In it, as in any action model, $\Box p$ is true at $M$ just when $p$ is true at the end of every arrow from $M$.

Fix an infinite set $S$ at least as large as Σ and as the first-order language of F §2, and including the elements of the model chosen for the evaluation point. All models are taken to have their elements in $S$, so that the categories are small, and we keep only the objects that can be reached from the evaluation point.

## 1. The basic model

*Objects:* the models $M$ of the valid sentences of F §2, with $=$ as identity.

*Arrows from $M$ to $N$:* the functions $f$ from the elements of $M$ to those of $N$, sort by sort, such that whenever $\Box A(\bar a)$ is true in $M$, $A(f\bar a)$ is true in $N$. Here $A$ is any formula and $\bar a$ any elements of $M$.

*Action:* an entity $[x]$ is carried to $[f x]$.

**This is a category.** Identity functions are arrows, since $\Box A\to A$ is valid. If $f:M\to N$ and $g:N\to P$ are arrows and $\Box A(\bar a)$ is true in $M$, then so is $\Box\Box A(\bar a)$; so $\Box A(f\bar a)$ is true in $N$ and $A(gf\bar a)$ in $P$.

**Ground functions.** The formula $\Box(x=x)$ is valid, so $x=y\to\Box(x=y)$ is valid at every sort. So arrows commute with (the interpretations of) all ground functions.

**The box.** *$\Box A(\bar a)$ is true in $M$ just when $A(f\bar a)$ is true in $N$ for every arrow $f:M\to N$.* From left to right this is the definition. For the converse suppose $\Box A(\bar a)$ is false in $M$. Add a constant for each element of $M$, and let
$\Gamma$ consist of the sentences $B(\bar c)$ such that $\Box B$ is true in $M$ of the corresponding elements. If the valid sentences and $\Gamma$ implied $A(\bar a)$, there would be finitely many members of $\Gamma$ whose conjunction $B$ is such that $B\to A$ is valid, with variables in
place of the constants. Necessitation holds for formulas with free variables, so $\Box B\to\Box A$ would be valid, and $\Box A(\bar a)$ would be true in $M$. So there is a model $N$ of the valid sentences, of $\Gamma$ and of $\neg A(\bar a)$. Taking each element of $M$ to what its
constant denotes in $N$ gives an arrow after which $A$ is false.

**Transport.** Each comparison $x\approx y$ begins with $\Box$, so it implies its own necessity, and arrows preserve it. So $[x]\mapsto[fx]$ is well defined. The value of a term is a ground function of the values of its variables (F §7), so arrows preserve values.

**Separation.** Let $p\not\approx q$ at type $t$. Then $\Box(\mathbf T(p)\leftrightarrow\mathbf T(q))$ is false in $M$, so $p$ and $q$ differ in truth value after some arrow. Let $F\not\approx G$ at type $\sigma\tau$. Then after some arrow $f:M\to N$ there are $x\approx y$ in $N$ such that
$(fF)(x)\not\approx(fG)(y)$, and so $(fF)(x)\not\approx(fG)(x)$. By induction on types a further arrow gives these different extensions, and hence $F$ and $G$ too. $\square$

The [Lean verification](realizability-two-stack-actions.html) also uses an action model, but builds its worlds in a special way that suits formalization, instead of taking all models of the valid sentences.

## 2. Entities that depend on a word

We use the notation of [the version with conditional instructions](two-stack-paths.html): $o$ is the atom of the four-element Boolean algebra whose complement satisfies $\operatorname{Side}$ (F §3), and $G(o)$ is the statement that it is; $BA$ is $\Box(G(o)\to A)$. The formula
$\mathcal B_wP(w)$ says that $P$ holds *throughout*: there is a condition $Q$ on words that is $B$-necessarily true of the empty word and is such that, $B$-necessarily, whenever $Q$ is true of $w$, so is $P$, $Q$ is $B$-necessarily true of $w$, and $Q$ is true of each word got from $w$ by adding an enabled letter.

*Objects:* pairs $(M,o)$ of a model $M$ of the valid sentences for that machine and the element $o$ of $M$ with $G(o)$. (There is exactly one, so $M$ determines the object. For the other atom $B$ would not even be reflexive.)

*Arrows from $(M,o)$ to $(N,o')$:* pairs $(f,k)$ of a function $f$ from the elements of $M$ to those of $N$ and a word $k$ of $N$, such that whenever $\mathcal B_wP(w,o,\bar a)$ is true in $M$, $P(k,o',f\bar a)$ is true in $N$.

*Composition:* $(g,l)\circ(f,k)=(gf,\,g(k)l)$. *Identity:* the identity function with the empty word.

*Action:* $[F]$ is carried to $[T_k(fF)]$, the table read from the word $k$ on.

**This is a category.** The operator $\mathcal B$ is reflexive, so the identities are arrows. Let $\mathcal B_wP(w,\bar a)$ be true in $M$. By transitivity so is $\mathcal B_w\mathcal B_vP(wv,\bar a)$. So $\mathcal B_vP(kv,f\bar a)$ is true in $N$, and $P(g(k)l,gf\bar a)$ in the target of $(g,l)$. Here $g$
commutes with concatenation, a ground function, by the next remark. Composition is associative because concatenation is and arrows commute with it.

**Ground functions.** For a formula $A$ in which the word variable does not occur, $\mathcal B_wA$ is equivalent to $BA$. So $f$ is itself an arrow in the sense of section 1 with $B$ in place of $\Box$, and it commutes with ground functions. Taking $A$ to be $x=o$ we get $f(o)=o'$.

**The box.** *$\mathcal B_wP(w,\bar a)$ is true at $(M,o)$ just when $P(k,f\bar a)$ is true at the end of every arrow $(f,k)$.* Suppose that it is false. Take a constant for each element of $M$, a further constant $c$ for a word, and the set $\Gamma$ of the sentences $Q(c,\bar c)$ with
$\mathcal B_wQ(w,\cdot)$ true in $M$. This set is closed under conjunction, since $\mathcal B$ preserves conjunctions, and it includes $G(o)$, since $BG(o)$ is valid. If it implied $P(c,\bar a)$ together with the valid sentences, some $G(o)\to(Q\to P)$ would be valid, and since $\mathcal B$ respects valid
implications $\mathcal B_wP(w,\bar a)$ would be true. So there is a model of $\Gamma$ in which $P(c,\bar a)$ is false, and this gives the arrow.

Some arrows have a word of nonstandard length, and these are not composed of finitely many arrows that add at most one letter each. This is why arrows are defined by what holds throughout, and not as the results of adding letters one at a time.

**Transport.** Both $E(F,H)$ and the statement that $F$ has the bound $a$ hold throughout if they hold, for the shifted tables. So arrows preserve sameness and take entities to entities. Shifts compose by $T_lT_k=T_{kl}$, so $T_l\,g(T_k\,fF)=T_{g(k)l}(gfF)$, and the action respects composition. The
values of terms are ground functions of $o$ and their parameters, which $f$ respects, and they commute with shifts by the calculation given there. So arrows preserve the values of terms without constants of Σ, and the fixed names too, as they are ground and do not depend on the word. The witnessing names depend on the word, and for uncountable Σ they are given only in the model chosen for the evaluation point. We treat them as parameters: the argument
gives an action model for the language without Σ, and there the constants are interpreted at the evaluation point and carried to other worlds by the arrows. This agrees with the way they are read at later words.

**Separation.** If $E(F,H)$ is false, then $\mathcal B_wC_0(T_wF,T_wH)$ is, so there is an arrow $(f,k)$ and there are $u\sim v$ at its end such that one, but not the other, of $(T_kfF)[\epsilon;u]$ and $(T_kfH)[\epsilon;v]$ is true. Since $\sim$ includes validity, $u$ and $v$ represent the same arguments, entities at the end of the arrow. The table $T_kfH$ respects $\sim$, so the two entities
have different extensions there: just one of them contains $[u]$. This covers all relational types at once, with the empty tuple at type $t$. $\square$

## 3. Entities with a projection

Here ([Two stacks with additional projections](two-stack-henkin-exits.html)) an entity $F$ has a table and a projection $\ell F$, and $F\sim H$ requires that the tables necessarily agree and that $\ell F=_a\ell H$, where $a$ is an element of the four-element algebra. The
functions of section 1 do not separate two entities that have the same table and different projections: for example $\top$, and the proposition with the table of $\top$ and the projection of $\bot$. So we add arrows to other models.

For a pair $(M,a)$ let $P(M,a)$ be the family of all the sorts of projections in $M$ modulo $=_a$, with the values of terms. (It has no truth values.) Let the projections be elements of a product $\prod_{c\in J}L_c$ of BBK-models of C, where $J$ has one member if there is only one such model, and $J=\omega$ for
the finite projections.

*Objects:* the pairs $(M,a)$, and all BBK-models $K$ of C with domains included in $S$.

*Arrows:* from $(M,a)$ to $(N,a')$, the functions $f$ of section 1 with $f(a)=a'$; from $(M,a)$ to $K$, the maps $h:P(M,a)\to K$ that preserve the values of all terms, which act by $[F]\mapsto h[\ell F]$; between two models $K$, the homomorphisms. No arrow leads from a $K$ to a pair.

**Category and transport.** An arrow $f$ preserves $=_a$ and commutes with ground functions, so it induces a map from $P(M,a)$ to $P(N,a')$, and the composite of this with a map $h$ is again of the second kind. The projection $F\mapsto\ell F$ preserves the values of terms. So all arrows do.

**Separation.** If the tables of $F$ and $H$ do not necessarily agree, argue as in section 1. Otherwise $\ell F\ne_a\ell H$. The four-element algebra has an atom $b\le a$ with $b\le[\ell F\ne\ell H]$. Let $\delta$ be a ground function that gives a coordinate at which two different
members of the product differ, and let $c=\delta(\ell F,\ell H)$. Compare projections by whether their coordinates at $c$ agree at $b$. For relations between ground arguments, "true at $b$" commutes with the connectives, as $b$ is an atom, and with the quantifiers, by ground Skolem functions. So the
projections compared in this way make true every first-order statement that is true of the models $L_c$ for all $c\in J$, and they form a BBK-model of C. Let $K$ be an isomorphic copy in our category. The evident map from $P(M,a)$ to $K$ preserves the values of terms and takes $\ell F$ and $\ell H$ to different elements. By
step (5) in the proof that [[large-set-models-as-action-models|large-set models give action models]], some homomorphism from $K$ gives these different extensions. $\square$

If $a=0$, $P(M,a)$ has one element at each type, no arrows lead from $(M,a)$ to the models $K$, and none are needed. The record evaluates at a pair in which $a$ is an atom, or in the version with another arithmetic at one in which $a=1$.
