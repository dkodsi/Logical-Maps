# Propositional Barcan and finite rigidity

**Theorem.** In C, the Barcan Formula at type $t$ and Finite Rigidity at relational types together imply Finite Inextensibility at relational types. Neither premise needs to be necessitated.

Write $\bar x$ for a tuple of arguments of arbitrary fixed types. Recall the covering test for inextensibility: if $F$ is inextensible, then for every relation $U$ of the appropriate type,

$$
\forall\bar x\,(F\bar x\to\Box U\bar x)
\quad\Longrightarrow\quad
\Box\forall\bar x\,(F\bar x\to U\bar x).
$$

In applying the test one may use a boxed predicate as $U$. We use the rigidity criterion consisting of persistence and inextensibility. Indeed, persistence gives the reverse direction of the displayed covering test: from the necessary inclusion, an actual instance of $F$ is necessarily an instance of $U$.

## Two finite-induction observations

The following elementary uses of finiteness are internal to the higher-order language.

1. If a property $A$ of propositions is finite, there is a true proposition $a$ entailing every true member of $A$.
2. If a relation admits an injection of its current extension into the current extension of a finite property, the relation is finite.

For the first observation, the empty extension has witness $\top$. When a proposition $p$ is adjoined, retain the previous witness if $p$ is false and take its conjunction with $p$ if $p$ is true. The assertion being inducted on is a property of the extension being counted, expressed using quantification over propositions and entailment.

For the second, induct on the finite target extension, with the assertion universally quantified over the source relation and the injection. The empty target requires an empty source. On adjoining a fresh target member, either it has no preimage or it has one unique preimage tuple. In the latter case remove that tuple, apply the induction hypothesis to the restricted injection, and adjoin the tuple again. Restriction and deletion are given by conjunction and tuple inequality, and adjoining a tuple by disjunction with its equality singleton. Equivalently, these are inductions on finite cardinalities, using the empty-extension and fresh-adjunction clauses, with the assertions universally quantified over the extensions counted. They require neither an external enumeration of an internally finite extension nor comprehension for arbitrary external sets.

## A local consequence of propositional Barcan

Let $T=\lambda p^t.\top$. This property is persistent. Its inextensibility test is precisely

$$
(\forall p\,\Box Up)\to\Box\forall p\,Up,
$$

so propositional Barcan makes $T$ rigid. By Finite Rigidity, $T$ is finite.

Apply observation 1 to $T$. Fix a proposition $a$ such that

$$
a,\qquad \forall p\,(p\to\Box(a\to p)). \tag{1}
$$

In particular, this is a true atom in the entailment order. We need a consequence of (1) which applies even to propositions quantified over inside a box:

$$
\Box\forall r^t\,\bigl(\Diamond(a\land\Box r)\to r\bigr). \tag{2}
$$

To prove it, first fix an arbitrary current proposition $r$ and put

$$
d=\neg r\land\Diamond(a\land\Box r).
$$

Suppose $\Diamond d$. By (1), $\Box(a\to\Diamond d)$. But $\Box r$ precludes $\Diamond d$, since $d$ entails $\neg r$. Consequently $a\land\Box r$ is impossible, contradicting $\Diamond d$ by transitivity of necessity. Thus $\Box\neg d$.

Generalizing over $r$ gives $\forall r\,\Box(\Diamond(a\land\Box r)\to r)$. Apply the assumed Barcan instance to the property $\lambda r.(\Diamond(a\land\Box r)\to r)$ to obtain (2). Notice that (1) was used only at the evaluation point. We have not assumed that a current universal quantification remains exhaustive at later points without Barcan.

## A rigid family of codes

Fix an inextensible $F$ of type $\tau=\bar\sigma\to t$. For each tuple $\bar x$ form the entity of type $\tau$

$$
C\bar x=\lambda\bar y.\bigl(a\land F\bar x\land\bar y=\bar x\bigr),
$$

where tuple equality is componentwise. Define the property of type $\tau\to t$

$$
R=\lambda Z.\bigl(Z=\bot_\tau\lor\exists\bar x\,(Z=C\bar x)\bigr). \tag{3}
$$

All these expressions are lambda terms with the displayed parameters. In particular, (3) uses every tuple in the quantifier's current range, not a purported set of the original tuples carried forward unchanged.

The property $R$ is persistent. An equality to bottom persists, and an equality to $C\bar x$ persists with the same tuple as existential witness, by necessity of identity. This argument also works under necessity.

We verify inextensibility. Let $V$ be any property of entities of type $\tau$ and suppose

$$
\forall Z\,(RZ\to\Box VZ).
$$

By (3) we have both $\Box V\bot_\tau$ and $\forall\bar x\,\Box V(C\bar x)$. By positive introspection and the inextensibility test for $F$, applied to $\lambda\bar x.\Box V(C\bar x)$, it follows that

$$
\Box\forall\bar x\,(F\bar x\to\Box V(C\bar x)). \tag{4}
$$

Now reason inside the outer box, with an arbitrary tuple $\bar x$ there. By transitivity, (4) supplies also the necessary implication for this tuple. There are two cases.

* If $\neg\Diamond(a\land F\bar x)$, then $C\bar x=\bot_\tau$, so $V(C\bar x)$. The equality here is literal: the propositional factor $a\land F\bar x$ is impossible, hence equal to $\bot$, and substitution into the defining abstraction gives the bottom relation. Mere current falsity would not suffice.
* If $\Diamond(a\land F\bar x)$, then (4) gives $\Diamond(a\land\Box V(C\bar x))$. Apply (2) with $r=V(C\bar x)$ to conclude $V(C\bar x)$.

Thus $\Box\forall\bar x\,V(C\bar x)$. Together with $\Box V\bot_\tau$ and (3) this gives $\Box\forall Z\,(RZ\to VZ)$, as required. This proves rigidity of $R$.

## Recovering the original extension

Finite Rigidity at the property type $\tau\to t$ now gives finiteness of $R$. At the evaluation point, $\bar x\mapsto C\bar x$ injects the extension of $F$ into that of $R$. Indeed, if $F\bar x$ and $F\bar z$ and $C\bar x=C\bar z$, application to $\bar x$ and the truth of $a$ yield $\bar x=\bar z$. The injection is represented by the admitted relation $\lambda\bar x Z.(F\bar x\land Z=C\bar x)$.

Observation 2 therefore gives finiteness of $F$. The nullary case has at most the empty tuple as an instance and is finite directly. Since the argument was uniform in the argument types, it establishes the entire Finite Inextensibility schema.

The only uses of Finite Rigidity were at the universal property of propositions and at the code property (3). In particular, no rigidity or finiteness assertion was transported from the evaluation point by an implicit necessitation of a premise.
