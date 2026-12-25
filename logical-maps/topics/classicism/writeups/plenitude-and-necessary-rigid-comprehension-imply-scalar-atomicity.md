# Classifying current truth and transferring scalar atomicity

Necessary Rigid Comprehension implies scalar Atomicity in the presence of any one of Gallin Extensional Comprehension, Plenitude or Functional Choice. The example below separates scalar and relational Atomicity when Rigid Comprehension is assumed only locally.

## Transfer lemma

Assume necessary Rigid Comprehension at the designated point. Suppose there is a classifier k of type tt satisfying, for every actual proposition p,

$$
(p \to \Box kp) \land (\neg p \to \Box\neg kp). \tag{1}
$$

Gallin Extensional Comprehension gives this by applying it to λp.p. Alternatively use Plenitude, or the stronger Functional Choice, to represent the functional relation assigning literal ⊤ to true propositions and literal ⊥ to false ones. These are whole propositional outputs, not merely currently correct truth values.

Use two consequences. First, distinct actual propositions remain distinct: for x≠y, k(x=x) and k(x=y) necessarily have opposite truth values, precluding subsequent identity of x and y. Second, every actually true u satisfies □◇u: otherwise u would become identical to ⊥, contrary to this preservation of distinctions and Intensionality.

Write A and P for rigid copies of the full current domains of propositions and properties of propositions, respectively. We use the weak inextensibility clause of rigidity: if every current member of a rigid field necessarily passes a tester, the field necessarily lies in the tester. This applies also to two rigid fields jointly: from ∀x∈A ∀y∈B □φ(x,y), first apply the clause to B with x fixed, then to A with tester λx.∀y∈B φ(x,y). All these testers are abstractions with the indicated parameters.

Consequently the following hold necessarily:

$$
\begin{aligned}
&\forall x,y\in A\; (x\ne y \to \Box(x\ne y)),\\
&\forall F\in P\;\forall x\in A\; ((k(Fx) \to \Box k(Fx))\land (\neg k(Fx)\to\Box\neg k(Fx))).
\end{aligned}\tag{2}
$$

Indeed each matrix holds necessarily on actual pairs, by preservation of distinctions (and necessary reflexivity in the equal case), or by (1) and 4. Use the joint-field observation. This step covers fresh members of the transported fields, not just transported actual members.

Suppose w is non-bottom with no atom below it. For each actual F form

> q_F := w ∧ ∀x∈A (k(Fx) ↔ x).

Since A necessarily contains every actual x and k(Fx) has a fixed truth value along all observations, q_F decides every actual proposition. If non-bottom it would be an atom by [the atom decision characterization](../index.html#background/atoms). Hence every actual F necessarily satisfies ¬q_F. Weak inextensibility of P gives □∀F∈P ¬q_F.

Move to an observation satisfying w. By necessary Rigid Comprehension take a rigid D currently coextensive with λx.Ax∧x. For each current x∈A, D necessarily retains its current answer on x. The positive case is persistence. In the negative case every current D-member is necessarily distinct from x by (2); apply weak inextensibility of D to λy.y≠x.

Each current F∈P has some x∈A with k(Fx) disagreeing with x. Thus k(Fx) necessarily disagrees with Dx, by (2) and the preceding paragraph. Put

> u := (∀F P F) ∧ ∀p(kp↔p).

This proposition was true at the designated point, so is possible here. Every current F∈P necessarily satisfies u→F≠D: at u, identity would contradict the retained disagreement. Weak inextensibility of the transported rigid P therefore yields □∀F∈P (u→F≠D). This contradicts ◇u, since at u the field P is full. The transfer lemma follows.

## A retraction with asymmetric support

Use two sites R,T, arrows h:R→T and j:T→R with jh=id, and all composites. Write G=Sym(ℕ). At R the individual domain is {0}; at T it is {0} disjointly adjoined to the set L of all infinite coinfinite subsets of ℕ. G fixes 0 and permutes L naturally. On individuals h includes 0 and j is constant. A set or object is supported if fixed by the pointwise stabilizer of some finite subset of ℕ.

Construct domains by type depth. For every relational type, including scalars, let M_R,M_T be its local argument-tuple domains (singletons for scalars). Set

> R objects: (A,B), A⊆M_R and B⊆M_T, jointly finitely supported;
> T objects: (a,C), a an R object and C⊆M_T arbitrary.

Use the induced G-actions. Current extensions are A and C respectively; h(A,B)=((A,B),B) and j(a,C)=a. Thus jh=id on whole objects. In particular T objects need not be finitely supported.

Use 0 and top for names. Evaluate terms by current rows on transported assignments, using full local binder domains. More explicitly an R abstraction records its current extension and its extension at h; a T abstraction records the abstraction on the parent assignment and its current extension. Evaluation is equivariant by induction: the domains are G-stable, the arrows equivariant, and quantifiers range over whole domains. At R the union of the parameter supports therefore supports both rows, giving closure; T imposes no current-row restriction. Application slices rows, including the parent row at T. The arrow identities give transport and substitution, hence the classical clauses and beta and eta validate H. Current singleton tests exist at R because every R argument is supported, and at T without restriction. Distinct relational objects differ at an observation and tuple, including differences of parents detected by j. Thus equality is literal, and H-equivalent matrices give identical abstracted objects throughout, validating C.

The scalar algebras are finite at both sites, hence complete and atomic. At R the relational order is coordinatewise inclusion. For an admitted property of R objects the intersection of each coordinate over its current field is supported by the property's support, so gives the required GLB, including empty intersections.

For Plenitude, a currently functional U determines a whole-output function d on R inputs. Uniqueness makes d equivariant under the stabilizer of a finite support of U. Give the operation at R the current sections of d(x), and at T input v the T sections of d(jv). These rows have that same support. Application at R returns precisely d(x), since jh=id.

For any supported current field A the R object (A,h[A]) has exact direct images at every observation, hence is rigid. Using instead (A,j⁻¹[A]) makes both signs persistent, giving Gallin Extensional Comprehension.

Now the R individual property (∅,L) is non-bottom. Every non-bottom part has form (∅,B) with nonempty supported B⊆L. Choose b∈B and coordinates m∈b, n∉b outside a finite support of B. Transposing m,n keeps the resulting subset in B. The admitted test for membership of m splits B properly, so there is no atom below this property.

Finally, the missing necessary comprehension is genuine. Let a_m be the R individual property with empty current field and T field {b∈L:m∈b}. At T take the current field {h(a_m):m∈b₀} for any b₀∈L. A rigid copy would have to have exactly {a_m:m∈b₀} as its parent current field: persistence forces inclusion, and each extra parent member can be excluded by a tester full at T and at hj, omitting just that member at j. Such testers are admitted because individual R objects are supported. But the required parent field is not finitely supported. This also explains why the transfer argument does not apply to the countermodel.
