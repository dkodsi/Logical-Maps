# Large-set models

In an [[action-model|action model]] every arrow acts on every entity. In the models described on this page
there are *moves* that look like arrows, but entities are identified when they agree after *almost all*
moves, so that a single move does not act on them. The page explains how such a model is described and
how to read what the records say about it. It also shows that nothing is lost by using them: for each
there is an action model with the same domains at its evaluation point and the same truths there.

## An example

Take a point with a single individual, and infinitely many moves from it, numbered $0,1,2,\dots$, each
leading to a world of its own. Suppose that a proposition is given by saying whether it is true now and after which
moves it is true, and that two such descriptions give the same proposition when they agree about now and about all
but finitely many of the moves. Then a proposition is necessary just when it is true now and after all
but finitely many moves.

Let $p$ be true now and after every move but the third. Then $p$ is $\top$. But $\top$ is true after the third
move and $p$, as described, is not. So it makes no sense to ask of a *proposition* whether it is true
after the third move; the question makes sense only for one of its descriptions.

What does this achieve? Let $x_0,x_1,\dots$ be infinitely many things, and describe a property that everything has now, and
that after move $n$ everything has except $x_n$. Each $x_n$ has this property necessarily, since only one move takes it away. Yet it is
not necessary that all of them have it: after every move one of them lacks it. With arrows in
place of moves this could not happen: if after an arrow one of the things lacked the property, that thing would not have it necessarily. This is how most of these models limit the infinite relations that are
[[weakly-inextensible-comprehension-r|weakly inextensible]] or weakly rigid.

## How the models are described

::: definition {#large-set-model}
title: large-set models; moves, tables, large sets
credit: Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 27 December 2026
---
A *large-set model* has objects, as an action model does. From each object $u$ there are *moves*, each leading to an object;
and some sets of moves from $u$ count as *large*. A set that includes a large set is large, the intersection of two large sets is large, and
the empty set is not. We say that something is so *after almost all moves* if it is so after all the moves in some large
set.

An entity of relational type is given by a *table*, which specifies its actual extension and its extension after each
move, usually together with what it will be after further moves. Two tables give the same entity if they have the
same actual extension and the same extensions after almost all moves. Here whole extensions are compared: there must be one large set of moves after
which the two agree about every tuple. The individuals are given separately.

A move acts on tables, by dropping what can no longer be reached: the result is the *residual* table. It need not act on entities,
since two tables for one entity may have residuals that give different ones. But the residuals give the same entity after almost all moves.
A model may also have moves that belong to every large set. These do act on entities, and are called *exact*. They are
arrows in the ordinary sense, and many records call them so.

A formula is evaluated at an object by the usual clauses for the logical constants and for abstraction, the quantifiers ranging over the entities there. A proposition
is *necessary* when it is true and is true after almost all moves.

For this to give a model of C, two things have to be checked in each case: that every term
denotes an entity, and that for each term and each choice of values for its variables, almost all moves carry the value of the term to its value for the transported
parameters. The large set of moves may depend on the term and the parameters. It may not depend on the values of bound variables.
:::

::: definition {#broad-trees}
title: words of moves and broad trees
---
Often moves can be made one after another. The moves from an object are then finite sequences, or *words*, of simple moves, the empty word being the move that changes nothing. A set of
words is large when it includes a *broad tree*. This is a set of words that contains the empty word and every initial segment of each of
its members, and that at each of its words $w$ allows almost all simple moves as the next: it contains $wa$ for every simple move $a$
of a kind declared to be exact, and for almost all the others.

In the simplest case "almost all" means all but finitely many. In others a free ultrafilter is fixed, or the simple moves fall into several kinds and all but finitely many are kept
of each kind. The moves left out may depend on $w$. There need be no bound on how many must be left out in all: a table may
go wrong for the first time after $n+1$ moves beginning with move $n$.
:::

::: definition {#forecasts}
title: forecasts, priorities and columns
---
A table's *forecast* is the part of it that is compared only up to almost all moves, as opposed to the actual extension and the extensions after exact moves.

A *priority* is an index on simple moves, taken from an ordered set. Among the moves with a given priority each has a number, its *column*, and
"almost all" is understood separately for each priority. Usually a table ignores the moves above some priority. This leaves an unused priority for any
finite list of entities, and with it room to define a new one.
:::

## Every large-set model gives an action model

::: theorem {#large-set-models-as-action-models}
title: large-set models give action models
credit: Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 27 December 2026
writeup: large-sets-to-action-models
---
Let $u$ be an object of a large-set model. There is an action model whose base object has the same individuals and, up to a bijection,
the same domains at the other types, with the same extensions and the same true formulas with parameters.

*Proof.* Write $[\![s]\!]_u(\bar a)$ for the value of a term $s$ at $u$, and $a\cdot v$ for the residual of $a$ after the move $v$, computed from a
table chosen once for all for each entity.

(1) *Terms that have the same extension everywhere have the same value.* Suppose $s$ and $s'$ have the same extension at every object, for all values of their variables. After almost
all moves $v$ the residuals of $[\![s]\!]_u(\bar a)$ and $[\![s']\!]_u(\bar a)$ are the values of $s$ and $s'$ for the parameters $\bar a\cdot v$, which have the same extension. So the two are the
same entity.

(2) *Substitution.* If $r$ is free for $x$ in $s$, then $[\![s[r/x]]\!]_u(\bar a)=[\![s]\!]_u(\bar a,[\![r]\!]_u(\bar a))$. Use induction on $s$, for all objects at once.
When $s$ is an application or an abstraction, the two sides have the same extension at every object by the induction hypothesis, and after almost all moves their residuals are again the two sides, for
the parameters $\bar a\cdot v$. So they are the same entity.

(3) *The entities at $u$ form a BBK-model* (*Classicism*, §3.1). By (2) the value of an application depends only on the values of its parts. $\beta$- and $\eta$-equivalent terms
have the same extension everywhere, by (2) and the clause for abstraction, and so the same value. The clauses for the logical constants are the usual ones.

(4) *It is a model of C.* The theorems of H are true at every object. If H proves $P\leftrightarrow Q$, then
$\lambda\bar v.P$ and $\lambda\bar v.Q$ have the same extension everywhere, and so the same value. So every instance of Logical Equivalence is true at every object.

(5) *It belongs to a small intensional category.* Take all BBK-models of C whose domains are included in a fixed infinite set that includes the domains of the large-set model, with all
homomorphisms between them. Let $d\ne d'$ be entities of the same relational type in one of these, $\mathbf M$. Add a constant for each element of $\mathbf M$, and let $\Gamma$ be the set of closed identities true in
$\mathbf M$. Suppose that finitely many of them, with C, prove $\forall\bar z(d\bar z\leftrightarrow d'\bar z)$. Identities are necessary if true, so the same ones prove $\Box\forall\bar z(d\bar z\leftrightarrow d'\bar z)$, and
hence $d=d'$, which is false in $\mathbf M$. So there is a model of C and $\Gamma$ in which $d$ and $d'$ have different extensions. By $\Gamma$ each constant of $\Sigma$ is identical to one of the added constants, so
the model can be taken of the size of the fixed set, and the map from the elements of $\mathbf M$ to the values of their constants is a homomorphism.

(6) A small intensional category and one of its members give an action model with that member at the base (*Classicism*, §3.5, the proposition that leads to completeness for action models): replace each entity of
relational type by the set of tuples $\langle h,\bar b\rangle$ such that $\bar b$ is in the extension of its image under $h$. $\square$
:::

The action model given by this proof has a great many worlds, which have nothing to do with the moves. A more informative one keeps
them in view. Its arrows are not single moves but ways of choosing a move "at infinity": for each ultrafilter on the moves from $u$ that contains the
large sets there is an arrow, and it leads to an ultraproduct of the objects to which the moves lead. A proposition is true at that arrow
if the moves after which it is true form a set in the ultrafilter. So the actions that single moves do not have
belong to these limits of moves. Steps of this kind have to be repeated, and are the arrows of an action model with the same domains and truths at its
evaluation point; see [the construction](large-sets-to-action-models.html).

This shows also why ultrafilters cannot be avoided. In the example above, any arrow of an action model leading out of the
evaluation point decides, for every set of moves, whether the proposition true after just those moves is true at the arrow; and it treats sets that differ by finitely many moves
alike. That is a free ultrafilter, or else truth at the starting point.

Two warnings. The domains at later worlds of the action model are ultraproducts. So what a record says about every *object* (that
every set of tuples is an extension there, for example) holds of the objects of the large-set model, and not always of the worlds of the action model. And one
free ultrafilter on the simple moves is in general not enough when the large sets are given by broad trees, since a table can go wrong at
depths without a bound.

## Related constructions {#related-to-large-sets}

The [[reduced-power-retractions]] mostly describe entities in the same way, by sequences counted up to a negligible set of indices
([[reduced-returns]]), but take the ultrapowers as their later worlds from the start. Most of them are therefore action models as they stand.

Two other devices occur in a few records. Some models are obtained as *limits*, by compactness or as ultraproducts of simpler models. An ultraproduct of action models is itself an action model
over the ultraproduct of the categories, and a sentence is true in it just when it is true in almost all the factors. In others an entity has, besides its extensions, a *coordinate* that is a closed term of
some language, counted up to provable identity in C. Such a coordinate decides only what is identical with what. It stands for arrows to all the models of that language, which are usually left out of
the description.

Models got by *realizability*, finally, were first described by saying what entities there are at one point, with necessity explained by what programs can do.
Here nothing is identified at almost all of anything, and the other worlds are easily supplied.

::: theorem {#realizability-models-as-action-models}
title: realizability models as action models
credit: Claude Opus 5.6 (Anthropic), prompted by Cian Dorr, 27 December 2026
writeup: realizability-models-as-action-models
---
[[realizability-two-stack-bottoms]], [[two-stack-words]] and [[two-stack-henkin-exits]] are action models. In the first the worlds are the models $M$ of the sentences that some standard program realizes, and the arrows from $M$ to $N$ are the functions
that turn the truth of $\Box A$ into the truth of $A$. In the second an arrow consists of a function and a word $k$ of $N$, and turns what holds *throughout*, at the empty word and as enabled letters are added, into what holds at $k$. In
the third a world is a model $M$ with an element of its four-element algebra, and there are further arrows, to arbitrary models of C.
:::
