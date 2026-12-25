# The join of the identity singletons

The useful application of Boolean Completeness is at a property type, rather than at the type of propositions. The join of the identity singletons has the same current extension as the universal property, but its universal property as a Boolean join gives it a further, intensional feature: it passes the inextensibility test. This distinction allows finite rigidity to be applied without assuming that the universal property itself is rigid.

## Boolean order and singleton properties

Fix a type $\alpha$. All the properties in the first part of the argument have type $\alpha t$. Write

$$S_a=\lambda x^\alpha.\,x=a.$$

These are identity singletons, not properties defined by coextension, even when $\alpha$ is itself a property type.

We use the elementary Boolean-order conversions of C:

$$A\le_{\alpha t} B\quad\longleftrightarrow\quad \Box\forall x^\alpha\,(Ax\to Bx),$$

$$p\le_t q\quad\longleftrightarrow\quad\Box(p\to q).$$

For the first conversion, the Boolean order equation is $A\wedge B=A$. Substitution of this equation into the universal implication makes it a necessary truth. Conversely, put $d=\forall x(Ax\to Bx)$. The logical equivalence of $d\land Ax$ and $d\land(Ax\land Bx)$ gives, by propositional identity and abstraction in C,

$$\lambda x.\,(d\land Ax)=\lambda x.\,(d\land(Ax\land Bx)).$$

Under $\Box d$, substitute $\top$ for $d$ in this identity and simplify. The result is the Boolean order equation. The propositional conversion is the corresponding Boolean calculation without abstraction.

In particular, universal instantiation and substitution of identicals give

$$S_a\le_{\alpha t} B\quad\longleftrightarrow\quad\Box Ba.\tag{1}$$

Indeed, $\forall x(x=a\to Bx)$ and $Ba$ are logically equivalent. This calculation uses no necessity of distinctness.

## A rigid property with universal current extension

Form the property of complements of singletons

$$K=\lambda Z^{\alpha t}.\,\exists a^\alpha\,(Z=\neg S_a),$$

where complementation is pointwise. This is an admitted property by abstraction. Boolean Completeness at type $\alpha t$ gives a greatest lower bound $M$ of $K$. Put $U=\neg M$.

For every $V^{\alpha t}$, the defining greatest-lower-bound equivalence and Boolean order reversal give

$$\begin{aligned}
U\le V
&\longleftrightarrow \neg V\le M\\
&\longleftrightarrow \forall Z\,(KZ\to\neg V\le Z)\\
&\longleftrightarrow \forall a\,(\neg V\le\neg S_a)\\
&\longleftrightarrow \forall a\,(S_a\le V)\\
&\longleftrightarrow \forall a\,\Box Va.
\end{aligned}\tag{2}$$

The last step is (1). Thus $U$ really is the Boolean join of the identity singletons. No choice of joins from a family of existence assertions is needed.

We check rigidity. First, putting $V=U$ in (2) gives

$$\forall a\,\Box Ua.\tag{3}$$

In particular $\forall a\,Ua$, and every member is necessarily a member. This also settles stability of membership in the form $\forall a(\Box Ua\lor\Box\neg Ua)$.

Second, consider the inextensibility test, with an arbitrary property $V$. If every current member of $U$ necessarily satisfies $V$, then, since every current entity belongs to $U$, we have $\forall a\,\Box Va$. Equation (2) consequently gives $U\le V$, that is,

$$\forall a\,(Ua\to\Box Va)\quad\longrightarrow\quad\Box\forall a\,(Ua\to Va).\tag{4}$$

In fact the converse holds as well, by (2) and (3). The same calculation verifies the test in its entailment form, with arbitrary $P,Q^{\alpha t}$:

$$\begin{aligned}
\forall a\,(Ua\to Pa\le_t Qa)
&\longleftrightarrow\forall a\,\Box(Pa\to Qa)\\
&\longleftrightarrow U\le(\lambda a.\,Pa\to Qa)\\
&\longleftrightarrow U\wedge P\le Q.
\end{aligned}$$

In particular there cannot be a nonbottom part of $U$ whose application to every current member of $U$ is bottom. Taking $Q$ to be the bottom property proves this directly.

These are the persistence and inextensibility clauses of rigidity. The argument also gives $U=\lambda a.\,\Box Ua$: by positive introspection in C, (3) gives $\forall a\,\Box\Box Ua$, so (2) gives one inequality, and factivity gives the other.

Consequently we have obtained

$$\operatorname{Rigid}(U)\land\forall a^\alpha\,Ua.\tag{5}$$

An important point about (5) is that we have not inferred $\Box\forall a\,Ua$ from $\forall a\,\Box Ua$. The inextensibility conclusion (4) has $U$ as a restriction inside the box, and follows from the greatest-lower-bound equivalence. Replacing $U$ outright by the universal property would lose precisely this argument.

## Finite induction gives the transversal

Now fix the type $\sigma$ of a desired Transversal instance and take $\alpha=\sigma t$ in (5). By factivity, Necessary Finite Rigidity supplies the current finite-rigidity assertion. Its application to $U$ gives

$$\operatorname{Finite}(U),\qquad \forall X^{\sigma t}\,UX.\tag{6}$$

We give the finite-induction argument explicitly, so that no general choice principle is needed. Write $X\equiv Y$ for $\forall z^\sigma(Xz\leftrightarrow Yz)$. For a property $A^{(\sigma t)t}$ let $T(A)$ assert that there exists $B^{(\sigma t)t}$ such that

$$\begin{gathered}
\forall Y\,(BY\to AY),\\
\forall X\left(AX\to\exists Y\left(BY\land X\equiv Y\land
\forall Z\big((BZ\land X\equiv Z)\to Z=Y\big)\right)\right).
\end{gathered}$$

This is an admitted induction condition by abstraction, including its higher-order existential quantifier. It is invariant under current coextension of $A$: all occurrences of $A$ in the displayed condition concern its current members.

The empty property satisfies $T$, witnessed by the empty property. For the adjunction step suppose $T(A)$, with witness $B$, and let $X$ be the element to be adjoined.

* If some $Y$ satisfies $BY\land X\equiv Y$, retain $B$. It already represents the class of $X$, uniquely: $Y$ belongs to $A$, and uniqueness for its class follows from the induction hypothesis applied to $Y$ and transitivity of coextension.
* Otherwise use $B'=\lambda Z.\,BZ\lor Z=X$. This represents the class of $X$ precisely by $X$. No old class represented by $B$ is affected, since any old representative coextensive with $X$ would contradict the case assumption. Moreover $B'$ is contained in $\lambda Z.\,AZ\lor Z=X$.

Thus $T$ is closed under adjunction. Both witnesses in the step are properties supplied by the hypothesis or by ordinary abstraction; the construction does not require selecting witnesses simultaneously for different induction stages. Finite induction applied to (6) yields $T(U)$.

Finally, every property $X^{\sigma t}$ belongs to $U$. Hence the witness $B$ to $T(U)$ satisfies

$$\forall X^{\sigma t}\,\exists Y^{\sigma t}\left(BY\land X\equiv Y\land
\forall Z^{\sigma t}\big((BZ\land X\equiv Z)\to Z=Y\big)\right).$$

This is Transversal at $\sigma$. The equivalence relation used to form the classes is current coextension, whereas the uniqueness requirement and the singleton adjunctions use literal identity throughout.

The choice of $\sigma$ was arbitrary. The proof is uniform in the signature and uses no nonlogical constants. In fact only the unboxed consequence of Necessary Finite Rigidity was needed, so the same argument establishes the implication with Finite Rigidity in its place.
