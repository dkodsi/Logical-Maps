# A stack and a retraction using one free ultrafilter

Two ZFC models give Atomicity at every relational type. In the stack, Finite
Weak Rigidity and Finite Inextensibility both hold necessarily, although there
are infinitely many propositions. In the retraction the same two finiteness
principles hold at the root, propositions are necessarily Boolean complete,
and there are infinitely many individuals.

These are variants of [[reduced-power-stack]] and [[reduced-power-retraction]].
The change that gives atoms is to use one fixed free ultrafilter $U$ on
$\omega$ instead of cofinite agreement. We give the direct interpretation of
C, including how to use representatives at an entrance.

## Raw tables

In the stack there is one kind of point. Symbols $H_n$ for $n\in\omega$
and $R$ all go from this kind to itself. In the retraction there are two
kinds $r,s$, with $H_n:r\to s$ and $R:s\to r$, and the model is evaluated
at $r$. Words are composable strings, read from left to right, including
the empty word $\epsilon$. In both constructions erase $H_nR$ wherever
it occurs. This gives a unique reduced word, by scanning from the left,
popping the last entrance upon a return if there is one to pop. In
particular reduction respects concatenation.

A broad tree of words from a given kind contains the empty word, is closed
under prefixes, and at each retained node includes the $R$-child if legal
and a $U$-large set of $H_n$-children if legal. A finite intersection of
broad trees is broad, and the continuations on such a tree after a retained
word form a broad tree too. Trees here are on unreduced words.

Let the individual domain be a singleton in the stack, and $\omega$ at
both kinds of the retraction. All shifts on individuals are identities.
Recursively, for a relation type $\tau=\sigma_1\ldots\sigma_l t$ let
$A_b=\prod_i D^b_{\sigma_i}$ at each kind $b$, with a single empty tuple
if $l=0$. A raw table $P$ from kind $a$ assigns to every word $w:a\to b$
a subset $P(w)$ of $A_b$, depending only on the reduced word. All such
tables are allowed. Elements of $D^a_\tau$ are tables modulo equality
of the entire subsets on some broad tree. The current extension is
$P(\epsilon)$. Thus every subset of the current argument domain is
represented. Truth means the current extension contains the empty tuple.

Write $P_w(v)=P(wv)$ for the shifted raw table. If two representatives
agree on a broad tree, their shifts represent the same entities at every
retained word, by the continuation property. Therefore $j[P]=[P_R]$
is well defined when $R$ is legal. Shifting by a particular $H_n$ can
depend on the representative, but shifts by $H_n$ are well defined
together modulo $U$. Exactly for each representative we have
$j[P_{H_n}]=[P]$.

## C and the meaning of necessity

Choose raw representatives of the finitely many parameters. At each
word $w$ let $g_w$ be the assignment of the classes of their shifts.
Changing representatives preserves this assignment on a common broad
tree. All constants of the signature can use a fixed individual or
a full relation. Logical constants are interpreted by their usual
current extensions at the ending kind of each word. Thus identity is
the diagonal of the whole domain, Boolean operations test current
truth, and the universal quantifier tests fullness of the current
extension. Identity defined via predicates gives the same diagonal
since all current subsets occur.

For application of $[P]$ to $a$, use at $w$ the section of $P(w)$ at
the shift of $a$ there, leaving all remaining argument places free.
For $\lambda x.M$, put $(a,\bar b)$ in its table at $w$ iff $\bar b$
is in the current extension of $M$ evaluated at the ending kind
under $g_w[x:=a]$. The test uses all $a$ of that kind. This is a recursion
on terms simultaneously at all kinds. The tables respect reduction,
and changes of representatives leave entire sections unchanged on a
common broad tree, uniformly in the newly supplied arguments.

More explicitly, the raw table computed for a term shifts at $w$ to
a representative of its value at $g_w$. For variables this is the
definition, and for constants the ending kind supplies the same
table. In the application clause use the computed representatives
of both terms, so that the section at $wv$ is precisely the section
at $v$ with those representatives shifted by $w$. In the abstraction
clause the two assignments for the body at $wv$ coincide when shifted
representatives are used, since $(P_w)_v=P_{wv}$. This proves the
assertion by induction, with arbitrary alternative representatives
giving the same classes. It also proves substitution by induction,
using the shifted representative of the substituted term at an
abstraction. For beta, the section at $w$ of the abstract applied to
$a$ is the current extension of the body with the shifted value of
$a$ substituted, hence the word-$w$ extension of that body's value.
For eta the section at each possible new argument reconstructs the
original extension at $w$. Thus H has its ordinary classical truth
conditions at both kinds and the conversion laws hold. H-equivalent
formulas agree at every shifted assignment with arbitrary further bound
arguments, so their abstracts are identical. This verifies Logical
Equivalence and hence C.

Since $\Box\phi$ is $\phi=\top$, it holds iff $\phi$ holds under
$g_w$ at every word on some broad tree. In particular $P\le Q$ amounts
to inclusion of the sets at the words of some broad tree. A closed sentence
true at every kind is necessary. A relation is finite exactly when its
current extension is externally finite. The standard successor iterates
of zero count the ordinary finite sizes by induction, and the current
set of these denotations has a predicate and is inductive, so every
finite cardinality is among them.

## Atomicity

In the stack reduced words have the form $R^m H_{n_1}\ldots H_{n_l}$.
For each $m$ one can take the layer of extensions on the pure entrance
strings following $R^m$, including the empty string. The quotient on
these layers is independent for each $m$, using agreement on a broad
tree of pure entrance strings. Indeed, any broad tree of mixed words
restricts to such a tree after each $R^m$. Conversely, given such trees
$T_m$, keep the mixed words every prefix of which reduces to $R^m H_s$
with $s\in T_m$, writing $H_s$ for the string of entrances. This is
broad. A return either shortens $s$ or moves to the next layer's empty
string, and the permitted next entrances have indices in $U$.

For a fixed tuple domain $A$, let $L$ be the Boolean algebra of one
layer. There is an order isomorphism
$$
 L \simeq \mathcal P(A)\times (L^\omega/U)
$$
by taking the current extension and the sequence of sublayers under
the immediate children. In one direction restrict the tree at each
retained child. In the other direction attach a witnessing tree below
each of a $U$-large set of children. Any prescribed root and sublayers
can be assembled by attaching raw representatives.

Suppose a layer has no atom below it. Its current extension must be empty,
since otherwise we could retain a singleton there and zero elsewhere.
Also $U$-almost every child sublayer has no atom below it. Indeed if
$U$-many had an atom below them, put such atoms at those children,
zero at the others, and zero at the root. This is an atom below the
layer, since a subelement is zero or the chosen atom at almost every
one of those children, and the ultrafilter selects one alternative on
a large set. Keeping all children with no atom below them recursively
therefore gives a broad tree of empty extensions. The layer was zero.
Thus $L$ is atomic. The product over $m$ is atomic by using just one
nonzero factor. There are infinitely many propositions already by the
different choices of $m$ for an isolated nonempty extension.

In the retraction the reduced words at $r$ are $\epsilon,H_n$, and at
$s$ they are $\epsilon,R,RH_n$. The same tree argument (or the rules
for the two outgoing kinds directly) gives the Boolean algebras
$$
 D^r_\tau\simeq\mathcal P(A_r)\times \mathcal P(A_s)^\omega/U,
 \qquad D^s_\tau\simeq\mathcal P(A_s)\times D^r_\tau .
$$
In particular, after selecting a large set of allowed $H_n$ at the
root, repeat that restriction on each new visit there after a return.
The ultrapower factor is atomic by choosing singletons inside nonempty
extensions on a large set and applying the same ultrafilter dichotomy.
For propositions the two domains have respectively four and eight
elements, since $\mathbf 2^\omega/U=\mathbf 2$. Both Boolean algebras
are complete. Hence in the retraction both Atomicity at all types and
Boolean Completeness at $t$ are necessary, and in the stack Atomicity
at all types is necessary.

## Finiteness at a point with entrances

Work at the unique kind of the stack or at $r$ in the retraction.
Let $F$ have infinite current extension $E$ and write $G_n=F(H_n)$,
using a raw representative. Choose distinct tuples $x_k\in E$ for
$k\in\omega$. In either of the following cases, for every fixed $k$,
$$
 C_k=\{n:x_k\in j[G_n]\}\in U.
$$

* If $F$ is weakly persistent, $\Box F[x_k]$ places the shift of $x_k$
  in $G_n$ for $U$-many $n$, and it returns to $x_k$.
* If $F$ is inextensible, $[F_{H_n}]$ is weakly inextensible for
  $U$-many $n$. For each such $n$, necessarily $E\subseteq j[G_n]$
  in the metatheoretic sense. Indeed, if $y\in E$ is missing from
  that image, take at the entrance kind a tester full except for
  omitting $y$ at the reduced word $R$. Every tuple in $G_n$ passes
  necessarily, since its shift at every word reducing to $R$ is its
  return. But after $R$ the shifted $F$ is the original $F$, which
  contains $y$, so the required necessary inclusion fails.

For $n\in C_0$ put $k(n)=\max\{k\le n:n\in C_k\}$. This tends to
infinity modulo $U$, since $C_0\cap C_k\cap\{n:n\ge k\}$ is large
for each fixed $k$. Choose $b_n\in G_n$ returning to $x_{k(n)}$.
The tester $Y$ from the starting kind is full except at reduced
words $H_n$ for $n\in C_0$, where it omits just $b_n$. Every fixed
current tuple $a$ passes necessarily. In fact a failure at such a
word implies $a=x_{k(n)}$ by returning, and these indices form a
$U$-small set. In the stack discard those first entrances in layer
zero and use the broad tree construction above. In the retraction
exclude those indices on every entrance from $r$. This handles
words with cancellations as well.

But $F\le Y$ fails already at the first entrance on a $U$-large set,
since there $b_n$ witnesses failure. Thus in either case $F$ is not
weakly inextensible. No infinite $E$ can belong to an inextensible
or a weakly rigid $F$. This proves both finiteness principles at
the starting kind. In the stack they are necessary since there is
only one kind. The retraction argument for these principles is local
at $r$. Finitude fails in the stack by the propositions, and in the
retraction by the individuals.

## An infinite rigid property at the site of the retraction

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Take $a=\bot_{et}$ at $r$. At $s$ let $b_n=(\{n\},a)$ for $n\in\omega$,
and take the property of type $(et)t$
$$
 F=(\{b_n:n\in\omega\},H_a),\qquad H_a=\lambda x^{et}.\,x=a .
$$
The two coordinates at $s$ are independent. This property is infinite by
the current-extension calculation above.

Every nonempty word from $s$ starts with the return $R$. There $F$ becomes
$H_a$ and every $b_n$ becomes $a$, so each member persists. If a tester $X$
necessarily accepts every current member separately, it includes them now.
By the test on $b_0$ alone, $jX$ necessarily accepts $a$ at $r$, hence
$H_a\le jX$. Attaching the witnessing broad tree after $R$ gives $F\le X$.
Thus $F$ is weakly rigid at $s$. After the return its haecceity is rigid
by the haecceity lemma, giving weak rigidity necessarily there. Consequently
$F$ is rigid at $s$.

The closed universal instance of Finite Rigidity at $(et)t$ therefore
fails at $s$. Every broad tree from $r$ retains a $U$-large set of first
entrances to $s$, so its necessitation fails at $r$.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
