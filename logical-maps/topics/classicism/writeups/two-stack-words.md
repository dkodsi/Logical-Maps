# Realizability: two stack bottoms with word parameters

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

**Theorem.** In one model of C, [[necessary-barcan-r|□BF]],
[[necessary-relational-choice-r|□Relational Choice]] and
[[necessary-modalized-relational-choice-r|□Modalized Relational Choice]]
hold at all applicable types. At **each** type the negations of
[[transversal-choice-r|Transversal Choice]] and [[transversal-r|Transversal]]
both hold necessarily. The same model satisfies [[necessary-atomlessness]].

We use the auxiliary model of [Realizability: two stack bottoms](realizability-two-stack-bottoms.html),
by Branden Fitelson with Claude Opus 5.6 (Anthropic) and GPT-6.3 Astra (OpenAI),
23 December 2026. Section numbers below refer to that write-up. We keep the programs,
stacks and tests of sections 1–6 and change the interpretation of the types.

An object can respond to a finite word of instructions. Each property ignores instructions at or
above some ordinal. Given a property, we can therefore append a fresh instruction without changing
it. This will make a single object simulate a potential counterexample. We need only one candidate
per standard program and there are countably many such programs. We can put the fresh instruction
above the bounds of all of them.

## Testing a universal formula

Work in ZFC. Write $M$ for any auxiliary model of Fitelson's validity theory, $D(S)$ for its
interpretation of a ground set $S$, $\mathbf T$ for truth on $D(\mathcal P(\Pi))$, where $\Pi$ is the set of stacks,
and $\Box_0$ for the auxiliary box. We use the ground sets $I=\omega_1$ and
$K=(I\times\omega)^{<\omega}$ of ordinals and words. Both may be coded by fixed bijections with the
ground sort $W=\omega_1+1$. All ground functions are available. Ground equations hold in every $M$.
Each auxiliary formula has a ground function giving its tests. The auxiliary box obeys S4 and
necessitation for valid formulas with free variables.

By §2, validity amounts to truth under all assignments in every such $M$. Applying $\mathbf T$ to
the value of a formula's test function gives its truth clause in $M$. By the box rule of §7, if
$P\to\Box_0 P$ and $P\to Q$ are valid, so is $P\to\Box_0 Q$. Definability allows parameters.

By §6,
$$
\Box_0 A \quad\longleftrightarrow\quad
\exists n\in D(\omega)\;(N(n)\land[\theta_n\Vdash A]=1).
$$
Here $\theta_n$ enumerates the standard programs in the ground, the brackets denote the Boolean
characteristic function of realizability, and $N$ is the fixed predicate of §6. The indices
satisfying $N$ in $M$ need not be standard.

Given an auxiliary formula $B(u,v)$, choose in the ground $f(u,n)$ witnessing failure of
$\theta_n\Vdash B(u,v)$ if possible, with a default otherwise. We have
$$
 \Box_0\forall m\,B(u,f(u,m))\quad\Longrightarrow\quad
 \Box_0\forall v\,B(u,v). \tag{1}
$$
Indeed the ground characteristic functions satisfy
$$
 [\theta_n\Vdash\forall m\,B(u,f(u,m))]
 \le [\theta_n\Vdash\forall v\,B(u,v)]
$$
by the instance $m=n$ and the union clause for universal tests. The inequality transfers as an
equation in the Boolean sort, and the same $N(n)$ witness works. Tuples are allowed. The whole list
on the left must be **inside one box**.

We also use three facts from the construction. Every definable inhabited row admits a definable
selection uniformly in its parameters (§§4–5). For a partial equivalence of the form $\Box_0 A$,
each class has a definable least raw representative (§8). On the individual codes $D(\mathcal C)$
equality of the bounded sets $X_z$ of §10 is a definable equivalence with no definable transversal,
even with parameters.

## Objects that respond to words

Write $kl$ for concatenation, $\epsilon$ for the empty word, and $k|a$ for the word keeping exactly
the letters whose ordinal is strictly below $a$, in order. We use these ground functions also in
$M$. In particular $(kl)|a=(k|a)(l|a)$.

At a relational type $\sigma=\sigma_1\ldots\sigma_r t$ take raw codes $F$ in the ground function
space with arguments a word and a tuple of raw codes of the indicated lower types, and values in
$\mathcal P(\Pi)$. Use the interpretation of this space in $M$. This includes $r=0$ at type $t$. At
$e$ use the same format with one auxiliary argument $z$ of sort $\mathcal C$, compared by actual
equality. Write $F[k;u]$ for $\mathbf T(F(k,u))$. Put
$$
 (T_kF)(l,u)=F(kl,u).
$$
Thus $T_lT_k=T_{kl}$.

Inductively, with $u\sim v$ denoting componentwise relatedness of valid arguments, put
$$
 E(F,H)=\Box_0\forall k,u,v\;
 (u\sim v\to(F[k;u]\leftrightarrow H[k;v])).
$$
At $e$ use the same $z$ on both sides. Say $F$ is **valid with bound $a$**, written $V_a(F)$, if $E(F,F)$ and
$$
 \Box_0\forall k,u\;(u\sim u\to(F[k;u]\leftrightarrow F[k|a;u])).
$$
Take the domain to consist of codes valid with some bound in $D(I)$, modulo $E$. Write $F\sim H$ for
valid codes related by $E$.

Each domain is nonempty by constant profiles. The relation $E$ is symmetric and transitive by
induction and the box rule of §7. For transitivity apply the two comparisons at $u\sim v$ and $v\sim v$.
A code $E$-related to a valid one inherits its bound by applying the comparison at both words.
Relatedness and validity persist under $\Box_0$, since a witness to the bound persists. Shifting
preserves comparisons and bounds by the concatenation equation. For $V_a(F)$,
$$
 T_k F\sim T_{k|a} F
$$
since $kl$ and $(k|a)l$ have identical restrictions below $a$. Bounds can always be enlarged by
ground maximum. All the word laws here are ground equations, including truncation at a maximum
followed by truncation at one constituent.

## Interpretation of C

Truth is read at $\epsilon$. Application has the code
$$
 (F x)(k,u)=F(k,T_k x,u).
$$
It preserves relatedness, has the maximum of the two bounds, and commutes with shifts. These claims
follow from the preceding closure facts. In particular at a common bound $a$ we may replace
$T_k x$ by $T_{k|a}x$ and then restrict the word of $F$. The logical
constants at each word give the tests of their usual local clauses on the supplied arguments,
including $\sim$ for identity. At each word the universal quantifier on a property $P$ gives the
tests of $\forall x\,(x\sim x\to P[\epsilon;x])$.

A term with parameters $p$ observed at $k$ is thus read with parameters $T_k p$. For abstraction,
the code at $(k,x,u)$ reads the body at the empty word with shifted parameters, argument $x$, and
remaining tuple $u$. It respects related inputs by induction, and any common bound of the free
parameters works by $T_k p\sim T_{k|a}p$. Auxiliary validity under related assignments can be boxed
because relatedness persists. Concatenation gives commutation with shifts for abstraction too.
Consequently applying an abstraction to an argument shifts both its parameters and its argument by
$k$, exactly as evaluation of the substituted body does. This gives substitution and $\beta$. For
$\eta$ use $(T_k F)(\epsilon,x,u)=F(k,x,u)$. Give each individual constant the same fixed
word-independent individual and each relational constant of the signature the top of its type.
Together with the empty-word truth clauses this gives a BBK-model as in §7.

If two formulas agree under every assignment in this class of models, their auxiliary truth clauses
agree validly on valid inputs. Apply this also to shifted parameters and related tuples, then the
auxiliary box rule. This gives $E$ of the abstractions, so in particular Logical Equivalence holds
for H-equivalent formulas as in §7. This is a model of C. Its box on a proposition
$p$, namely identity with truth, reads
$$
 \Box_0\forall k\;p[k].
$$

**Boxing a closed instance.** More generally, for a formula $A(p)$ with parameters
$p$, let $A^*(p)$ be its auxiliary truth clause at the empty word. By commutation
with shifts, the clause for $\Box A(p)$ is
$$
 \Box_0\forall k\, A^*(T_k p).
$$
If $A$ is closed and true in the model obtained from every $M$, then its truth
clause holds validly. It is unchanged by every shift. Generalizing over $k$ and
applying auxiliary necessitation proves $\Box A$ in all the models. The same
argument works for a fixed ground code used as a parameter if every shift fixes
it and the instance holds for that code in every $M$.

## One membership selector for every row

Every auxiliary definable relation invariant on valid inputs has a name with that current extension.
For a defining formula $G(z,u)$ use at every word the tests of
$$
 \exists u'\,(u\sim u'\land G(z,u')).
$$
This saturation gives a valid constant profile, even if invariance was asserted only at the
current point.

Fix an output type $\tau$. We construct a single $K_\tau$ of type $(\tau t)\tau t$
whose graph selects a member of each inhabited property of $\tau$-objects. Write
$\operatorname{Mem}(K_\tau)$ for
$$
 \operatorname{Functional}(K_\tau)\ \land\
 \bigl(\forall P\,y\,.\,\bigl((K_\tau P)y\land(\exists z\,.\,Pz)\bigr)\to Py\bigr).
$$
Here functionality requires exactly one output even on the empty properties.

For a valid predicate $P$, take the least raw representative $c$ of its $E$-class
as in §8, Lemma 4. That proof applies to the boxed partial equivalence $E$ itself.
All members of the class inherit validity. Apply §§4–5 to
$$
 G(c,y):=(y\sim y\land c[\epsilon;y]).
$$
Use the output at the lexicographically least successful listing index in $D(W)$
if there is one, and otherwise a fixed ground code that is valid in every $M$.
The same representative is used for related predicates. Closing the chosen
output under relatedness therefore defines an invariant graph. On an inhabited
property it selects a member, since $P$ and $c$ agree on all valid arguments.

This definition needs no parameters of $M$. In particular the listing function,
the order used for canonical representatives and the default are fixed in the
ground. The naming construction gives a single ground code $K_\tau$ independent
of the word. Thus $T_k K_\tau=K_\tau$ literally. Since
$\operatorname{Mem}(K_\tau)$ holds for that code in every $M$, we have
$\Box\operatorname{Mem}(K_\tau)$ by the preceding boxing argument.

For an arbitrary relation $R$ of type $\sigma\tau t$ put
$$
 S=\lambda x\,y\,.\,(K_\tau(Rx))y\land(Rx)y.
$$
The definition gives $S\le R$. The membership law and seriality of $R$ imply
functionality of $S$ by the ordinary truth clauses. The same implication holds
at every word for the shifted parameters, since formation of $S$ commutes with
shifts. Apply the box rule with validity of $R$ as the persistent hypothesis.
By distribution, $\Box\operatorname{Serial}(R)$ gives
$\Box\operatorname{Functional}(S)$. This proves Modalized Relational Choice.
With actual seriality the same $S$ gives Relational Choice, including for
requests defined using other selectors. Both closed instances hold in every
model and hence necessarily.

## Failure of both transversal principles

For each type $\sigma$ we have a definable injection of $D(\mathcal C)$ into
the domain of type $\sigma$.

- At $e$ take the profile giving the tests of $z'=z$ at auxiliary argument $z'$,
  independently of the word. Evaluation at $\epsilon$ proves injectivity.
- At $t$ take the constant profile with value the token proposition $p_z$ of
  §11, Lemma 7. At a higher relational type use the same $p_z$ independently
  of the word and all arguments. These profiles are valid. If two are
  $E$-related, instantiating the comparison at $\epsilon$ and a fixed tuple
  of valid ground codes under $\Box_0$ gives
  $\Box_0(\mathbf T(p_z)\leftrightarrow\mathbf T(p_{z'}))$. The tuple can
  be chosen valid in every $M$, so this instantiation is valid inside the box.
  Lemma 7 now gives $z=z'$.

On the image identify codes when their bounded sets $X_z$ of §10 are equal.
Give every object outside the image a singleton class. This defines an
invariant equivalence on valid codes and hence has a name. Its definition is
uniform, so the name can again be taken constant in the word. Any transversal
would pull back along the injection to a definable set selecting exactly one
code for each coded bounded set, contrary to §10, Lemma 6.

For the same $\sigma$, Transversal would select one property in each coextension
class of properties of $\sigma$-objects. Apply this to the cells of the
equivalence just constructed. Relational Choice at $(\sigma t,\sigma)$ can
choose one member from each selected nonempty property. Coextensive cells give
the very same selected property and hence the same member. This would give
a transversal, by [[transversal-and-relational-choice-imply-transversal-choice|Christopher Sun's argument]].
Thus both principles fail at every type in every model. Applying the boxing
argument to the negation of each closed instance proves both necessary failures.

## One object for the entire list

Fix a valid property $X$ of objects of any type $\sigma$, with bound $a$. The premise of Barcan
gives, for every valid $F$ separately,
$$
 \Box_0\forall l\;X[l;T_lF]. \tag{2}
$$
We want
$$
 \Box_0\forall k,x,b\; (V_b(x)\to X[k;x]). \tag{3}
$$
Indeed, at word $k$ the universal quantifier tests $T_k X$ on every valid argument. This is where
the argument of $X$ in (3) differs from that in (2). Use (1) on the matrix of (3), with parameters
$X,a$. Write the ground counterexample list as $(k_m,x_m,b_m)$. In the ground choose
$j=j(X,a)<\omega_1$ strictly above $a$ and all $b_m$, possible by regularity. In particular the
equations $(k|a)|j=k|a$ and $(v|j)|b_m=v|b_m$ hold in every auxiliary model. The choice of $j$ is a
ground function, before passage to $M$. No internal countability assumption is needed.

Define a code $F$ as follows. In a word $w$ locate the first letter $(j,m)$ with ordinal $j$. Read
its number $m$ and the suffix $v$ after it. Use $0,\epsilon$ as the two defaults if there is no such
letter. These are two total ground functions. Define $F[w;u]$ by taking tests for
$$
 \exists u'\;(u\sim u'\land x_m[v|j;u']).
$$
At type $e$ this is simply $x_m[v|j;z]$ at the given auxiliary argument $z$.
Saturation ensures respect for arguments even for an invalid candidate $x_m$. The code has bound $j+1$, since filtering out letters above $j$ leaves
both the chosen number and the filtered suffix unchanged.

Now let
$$
 l_m=(k_m|a)\,\langle(j,m)\rangle .
$$
It agrees with $k_m$ below $a$. The two parsing functions on $l_m v$ return $m$ and $v$ for every
$v$. These are unconditional ground equations, so they hold also for internal indices and words.
Whenever $V_{b_m}(x_m)$ holds we have
$$
 T_{l_m}F\sim x_m.
$$
Indeed at every later word $v$ the code reads $x_m$ at $v|j$, which agrees with $x_m$ at $v$ by its
bound. Saturation preserves these values on valid tuples. The argument holds under $\Box_0$ by
persistence of the bound. Reading the **suffix** allows the earlier word to affect $X$ without
imposing that same past on the counterexample.

Since $l_m|a=k_m|a$, we can now change $l_m$ to $k_m$ in the test of $X$.
Consequently, in every auxiliary model, given $V_a(X)$,
$$
 (\forall l\;X[l;T_lF])\ \to\
 \forall m\;(V_{b_m}(x_m)\to X[k_m;x_m]).
$$
The implication is uniform in $X,a$, and $V_a(X)$ persists. Box this implication before applying (2)
to the single code $F$. This yields the entire right side under one auxiliary box. Equation (1) now
gives (3), proving Barcan at every type. Each closed instance holds for every
$M$. The boxing argument therefore gives □BF at every type in the same model.

## Splitting a proposition

Let $p$ have bound $a$. Give $q_a$ the empty set of tests if its word contains
the letter $(a,0)$ and all of $\Pi$ otherwise. This ground function of $a$
has bound $a+1$. For any word $k$ put
$$
 l_0=k|a,\qquad l_1=(k|a)\langle(a,0)\rangle.
$$
The ground equations give $l_0|a=l_1|a=k|a$, $q_a(l_0)=\Pi$ and
$q_a(l_1)=\varnothing$. Thus under $\Box_0$ we have, for every $k$,
$$
 \neg q_a[l_0],\qquad q_a[l_1],\qquad
 (p[l_0]\leftrightarrow p[k]),\qquad (p[l_1]\leftrightarrow p[k]).
$$
Here the last two equivalences use the bound, and the first two use the tests
of falsehood and truth. If $p\land q_a=\bot$, instantiate the resulting
boxed universal at $l_1$ to obtain $\Box_0\forall k\,\neg p[k]$, so $p=\bot$.
The same argument at $l_0$ applies if $p\land\neg q_a=\bot$. Thus both parts
of a nonzero proposition are nonzero.

The same splitting works at every relational type. For a nonzero relation,
its existential closure is nonzero. Split that proposition as above and
conjoin the relation pointwise with each sign of $q_a$. The two existential
closures are exactly the two nonzero parts. These arguments hold for every
$M$, so each closed splitting assertion holds necessarily.

## Infinity

The injections used above also give the necessary Axiom of Infinity by the
argument of §12, due to Claude Opus 5.6 (Anthropic), prompted by Branden Fitelson.
Take a ground injection $s:\mathcal C\to\mathcal C$ missing a code $z_0$.
The equations $[s(z)=s(z')]=[z=z']$ and $[s(z)=z_0]=0$ transfer to $M$.
On each type apply $s$ on the embedded copy of $D(\mathcal C)$ and fix its
complement. This definable invariant graph has a name. Thus each whole domain
is Dedekind infinite. By the induction in the first step of §12 no finite
cardinality holds of it. This works for every $M$ and hence necessarily.

## The signature and the modal laws

The fixed interpretations above validate [[signature-b-r|B for the signature]].
If a closed sentence $A$ is true in even one model, no standard program
realizes the auxiliary clause for $\neg A$. Otherwise that clause would be
valid. The characteristic function of realization of this closed clause is
identically zero on the ground indices. This equation transfers to all
indices in every $M$. By §6 the clause cannot hold under $\Box_0$. Since
the constants are fixed by the shifts, $\Diamond A$ holds in every model.
The boxing argument gives $\Box\Diamond A$.

Read only the letters $(0,0)$ and $(0,1)$ as bits. Take the value false if
neither occurs. The following profiles are ground functions giving the tests
of true or false and have bound $1$.

* The first bit can be settled either way by a one-letter prefix. Its value
  then stays fixed under all continuations by the ground equations. Thus
  [[modal-dot-two|.2]] fails.
* After any word, appending one letter sets the last bit to either prescribed
  value. Both values remain possible at every word. This refutes
  [[mckinsey|McKinsey]].

Indeed a ground word substitution at which an assertion holds validly gives
its possibility. Otherwise the opposite would hold under the auxiliary box
at all words, in particular at that substitution. For the second test these
substitutions work uniformly for every starting word in every $M$. Thus
both possibilities hold necessarily. The two closed failures themselves
hold in every model and therefore necessarily.

## An alternative interpretation witnessing possibilities

One can instead require [[possibly-witnessed-possibility-r|Possibly Witnessed Possibility]],
preserving the entire **pure** theory of any chosen word model. The changed
signature retains B for pure sentences. B for the full signature is
[[signature-b-and-witnessed-possibility-incompatible|incompatible with this change]].

For each instance write $P_j(\bar x)$ for its pure formula and $\bar c_j$
for its tuple of distinct matching constants. Treat the constants as
parameters. It suffices to arrange
$$
 \Box\neg P_j(\bar c_j)\ \longrightarrow\
 \Box\forall\bar x\,\neg P_j(\bar x).
$$
Here is a simultaneous assignment for any countable list of instances.
In the auxiliary language apply (1) to each matrix
$$
 B_j(\bar x,\bar b)=
 \left(\bigwedge_i V_{b_i}(x_i)\right)\to\neg P_j^*(\bar x),
$$
where the star denotes the empty-word truth clause. Write its ground list
as $(\bar x_{jm},\bar b_{jm})_{m\in\omega}$. Choose $\alpha<\omega_1$ above
all bounds in all these lists.

Give each constant a single profile. Its first letter of ordinal $\alpha$
specifies a pair $(j,m)$ by a fixed numerical coding. If the constant occurs
in $\bar c_j$, simulate the corresponding entry of $\bar x_{jm}$, using the
suffix restricted below $\alpha$ and the saturation from the Barcan argument.
Use a constant valid default otherwise, including when there is no marker.
Each symbol has its own ground lookup function in its own sort. The profiles
have bound $\alpha+1$. A constant can occur in many requests, since the
marker selects the request first. Distinctness within each tuple makes the
coordinate unambiguous.

For each fixed $j$, parsing the one-letter word marked by $(j,m)$ works by
ground equations universal in $m$. It shifts the tuple to codes related to
$\bar x_{jm}$ whenever the displayed validity conditions hold. Thus the
antecedent supplies $\Box_0\forall m\,B_j(\bar x_{jm},\bar b_{jm})$. As in
the Barcan proof the uniform implication taking all words to all indices
holds inside the box. By (1) we obtain
$\Box_0\forall\bar x,\bar b\,B_j(\bar x,\bar b)$. Since the quantified
sentence is pure and closed its truth clause does not depend on the word.
This gives the required conclusion.

For an arbitrary signature take the auxiliary theory of the chosen $M$ and
add raw constants for the new parameters, their validity conditions, and the
auxiliary translations of all requested instances. Every finite part is
satisfied by the construction above. First-order compactness supplies an
auxiliary model with all the assignments at once. The interpretation of C
allows these parameters by the substitution argument above, treating the
constants as fresh variables also in proofs of logical equivalence. The
closed pure clauses keep their truth values. In particular this second
interpretation still gives necessary Barcan, necessary Modalized Relational
Choice and necessary failure of every instance of Transversal Choice.
