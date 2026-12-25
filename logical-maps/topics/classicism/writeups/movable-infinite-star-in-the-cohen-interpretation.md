# Movable infinite star in the Cohen interpretation

Necessary Finite Inextensibility and Second-Order Analytic Necessitism hold while Finite Weak Inextensibility fails already for a property of individuals.

Work in ZFC. Use the Boolean-valued ordinal-priority construction of [Descending maps in the Cohen interpretation](three-point-stars-cohen.html), but replace its ordinary action as follows.

## Ordinary action

Take an isolated point s, one star with centre m and countably infinitely many leaves E, and countably many stars of each positive finite size (size counts leaves). Use all maps h fixing s, sending centres to centres or s and leaves to leaves or s, satisfying:

* each centre has at most one preimage;
* adjacent outputs require adjacent inputs.

These conditions compose. Erasing any single point to s is allowed. Two facts will matter. If h fixes m, changing the image of any one leaf of E to any member of E is allowed: m has no other preimage. Also, for every finite S there are f,g with f[S] contained in finitely many finite stars together with s, and gf fixing S pointwise. Indeed, enlarge S to include the parents of its leaves. Leave its finite stars alone and embed its fragment of the infinite star into a fresh sufficiently large finite star. Use the partial inverse for g, sending unspecified points to s in both maps.

## Interpretation

Here are details of the interpretation and the hypotheses of the Cohen calculation. Use the regular open algebra of finite binary conditions on an uncountable set of labels times ω, with label permutations. All ordinary data, priorities ω₁, and the free ultrafilter on ω are ground data with trivial action. Words reduce to their first letter of least priority, as in [Descending maps with three-point stars](three-point-stars-ordinal-priority.html).

Recursively at each relational type take tables of Boolean-valued functions on the product of the already constructed argument domains (singleton for propositions). Require countable label support for the entire table, a common finite ordinary pin, and a priority cutoff above which rows equal the empty-word row for the same ordinary move. Identify tables agreeing as entire functions at the empty word for every move and, separately at each priority, on an ultrafilter-large set of columns uniformly for all moves. The residual at (w,h) reads the original table at (wv,kh) on input (v,k). Individuals transport by h.

Ordinary residuals have pin h[S]; agreeing on a pin gives identical whole residuals. Priority residuals retain lower rows and repeat the selected row at equal and higher priorities. Thus representative changes give equal residual classes on large sets of columns uniformly in ordinary moves. These are precisely the shift requirements of the priority interpretation; neither descent nor the old graph is needed.

For clarity, current application takes the section of the current Boolean function at the argument class; abstraction gathers the current values over all bound classes. At each row perform these operations on the shifted free assignment. Boolean connectives use the algebra operations, quantification the meet over the domain, and identity the crisp diagonal of classes. Every supported current Boolean function is available as a constant table. These rules are equivariant, use unions of finitely many pins and supports and maximum cutoffs, and respect representative agreement simultaneously for all bound arguments. Residual composition gives substitution and both conversions. The current clauses give H; H-equivalent formulas agree in Boolean value at every shifted assignment and every bound tuple, giving identical abstracted tables and hence C. Interpret individual constants by s and relational constants by top.

As in the Cohen construction one can take a countable elementary substructure of a sufficiently large Hθ containing the data and evaluate its domains at a generic over that substructure. Genericity gives the current quantifier clauses; quantifier witnesses and all ground constructions below are taken in the substructure by elementarity. This requires no transitive-model hypothesis. Box, being identity to top, requires Boolean one at the empty word for all moves and on large column sets uniformly in moves at each priority. In particular a true closed sentence at every generic has top table. Frege finiteness is ordinary current finiteness: standard numeral deletion counts finite extensions, and the invariant field of standard numerals is an available inductive property.

The no-real-structure calculation of [Descending maps in the Cohen interpretation](three-point-stars-cohen.html) applies unchanged: its hypotheses are availability of supported constant Boolean functions, equivariance, and countable support of every object, all verified above. Recall the obstruction: the standard-number field is supported, and a proposed structure must uniquely represent subsets of its numbers by reals. Outside its support use a fresh selector label and distinct fresh labels αₙ to specify membership by selector bit n AND bit zero of αₙ. This is an admitted Boolean property. If a finite condition decides a representing object, choose n untouched by the condition and swap αₙ with another fresh label. With selector bit n off, uniqueness forces the object and its translate to be literally identical (identity is crisp). With that bit on and the two data bits different, the identical object would represent distinct subsets. Thus absence holds at every generic, hence necessarily, giving Second-Order Analytic Necessitism vacuously.

## A weakly inextensible infinite field

Give P the crisp extension E when h fixes m, and empty extension otherwise, independently of priority. Its pin is {m}. If X necessarily accepts every current member, choose just one x in E outside its pin. Throughout the rows witnessing necessary acceptance of x, whenever h fixes m modify h at x to yield any desired y in E. The tester row is unchanged, so accepts y with Boolean one. The same large column sets work for every y and h. Thus P≤X. Its current extension is infinite.

## Finite-star pin lemma

At any generic let Q be merely weakly inextensible with a pin contained in finitely many finite stars and s. Enlarge the pin S to their union with s. Write U for its current extension. For each v outside S there is a finitely pinned event on ordinary moves attainable while fixing S, on which v is absent from the image:

* For a leaf v with parent c, send a fresh finite-star centre z to c and all its leaves to s. Any preimage of v would have to be adjacent to z.
* For a centre v, send two leaves from distinct fresh stars to the same leaf of v. A preimage of v would have to be adjacent to both inputs.

In either case send unspecified points off S to s. The displayed assignments satisfy both map restrictions.

Write dᵥ for erasure of v. If y in U were not fixed by dᵥ, the tester omitting exactly y on the indicated event, full elsewhere, would necessarily accept every transported tuple: dᵥh=h there, also after any priority shift. This tester is admitted, with the countable support of y. At an event move fixing S it misses y while Q's entry there is nonzero. Contradiction. Thus every y in U is fixed by every such erasure. The map retaining S and erasing everything else fixes y too, since on any finite tuple pin it agrees with a finite product of these erasures. Applying it gives representatives pinned by S.

If U is infinite, the ground collection of tuples admitting S-pinned representatives with nonzero current Q-entry is infinite. Choose a ground sequence of distinct such yₙ and representatives, then priorities k < i above all their cutoffs and Q's. Use the tester full except at (i,n) when h fixes S, where it omits yₙ. The sequence has a common countable support. Each actual member a passes necessarily: on S-pinned representatives ordinary moves fixing S do nothing; two hits in different columns would, by further shifting at k on a common large column set, equate the same lower residual of a to two distinct yₙ. Yet inclusion fails at every i-column at the identity by nonzero entry. This proves the lemma at every tuple type, without assuming a ground sequence inside the actual extension.

## Return argument

Let F be inextensible, with arbitrary finite pin T. Choose f,g as above. Necessity of weak inextensibility gives weak inextensibility of Q=fF at the current generic. Its pin f[T] satisfies the lemma, so its current extension consists of finitely many tuples a₁,…,aᵣ. The finite disjunction of literal tuple equalities to these parameters (bottom if empty) necessarily accepts every current member of Q. Weak inextensibility therefore gives inclusion in this tester. Read inclusion at the empty word and ordinary move g: the extension of gQ is contained in {ga₁,…,gaᵣ}. But gQ=F as whole classes, since gf fixes T. Hence F is finite.

This last step uses neither persistence nor the invalid inference that a finite current extension automatically has finite shifted extensions. It is weak inextensibility at the intermediate position that supplies the return bound. The proof holds at every generic and every argument list, so all the Finite Inextensibility instances are necessary.
