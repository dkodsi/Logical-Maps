# Atomicity, self-atoms and selection in two diagram models

## Interpretation

We use diagrams with a map on each type for every arrow of the diagram, respecting identities and composition. Write $fu$ for transport of an object $u$ along $f$. A relation of type $\bar\sigma t$ has a current extension on the product of the current argument domains. Its identity is determined by the current extensions of all its transports, including itself. Propositions use the empty product, so their current extensions are truth bits.

Application takes sections: at an arrow $f$, the section of a relation at $x$ is taken at $fx$. Connectives, identity and quantification are evaluated at each site by ordinary two-valued operations, literal identity of objects at that site, and quantification over its entire indicated domain. In particular identity need not be determined by current coextension. Abstraction forms the profile of extensions obtained by evaluating the body with transported parameters and arbitrary local arguments.

We verify below that these prescriptions give admitted objects. Once this is done, the classical axioms and quantified rules of H hold at every site, Leibniz's law holds by literal identity, and beta and eta hold by sections and determination by profiles. An H-provable equivalence holds at every site for every assignment, hence gives identical abstracted profiles. This validates Logical Equivalence and thus C, with no necessitation of optional premises.

Since $\Box p$ is $p=\top$, a box holds just when the transported proposition is true along every outgoing arrow. Likewise the relational order is inclusion of extensions along all arrows, by its definition using Boolean operations and identity. Bottom has empty extensions throughout. Consequently the specified atom predicate tests for minimal nonzero profiles. These observations concern the admitted profiles, not the full powerset of their coordinates.

## 1. Finite exceptions over a Cantor family of returns

Let $S=2^\omega$. A locally constant family below will mean one constant on the cells of some finite initial-bit partition of $S$.

Use sites $A,B,R$, with arrows

$$f_s:A\to B\quad(s\in S),\qquad g_i:B\to A\quad(i=0,1),$$
$$h:R\to A,\qquad d_s:R\to B\quad(s\in S).$$

Impose $g_i f_s=1_A$ and $g_i d_s=h$, with no further generating equations. Besides identities, the remaining arrows are $f_sg_i$ and $f_sh$. This list is closed under composition by the displayed equations. Individuals form a singleton throughout.

Define the domains simultaneously at the three sites by type complexity. For a relational type $\tau=\bar\sigma t$, let $E_J$ be the full powerset of the local argument product at $J$. Define:

* An $A$-object is $(U,V)$ with $U\in E_A$ and $V:S\to E_B$ locally constant.
* A $B$-object is $(W,x_0,x_1)$ with $W\in E_B$ and $x_i\in D_\tau(A)$.
* An $R$-object is $(T,x,Z)$ with $T\in E_R$, $x=(U,V)\in D_\tau(A)$ and $Z:S\to E_B$ agreeing with $V$ except on a finite set.

The first coordinate is always the current extension. Transport is

$$f_s x=(V(s),x,x),\qquad g_i(W,x_0,x_1)=x_i,$$
$$h(T,x,Z)=x,\qquad d_s(T,x,Z)=(Z(s),x,x).$$

The equations hold literally, and these coordinates recover exactly the whole arrow profile. All definitions use only argument domains already constructed.

### Closure

For any finite list of parameters at $A$, their images along $f_s$ are jointly constant on a finite initial-bit partition, as entire $B$-objects. For parameters at $R$, their images along $d_s$ and $f_sh$ are literally identical outside a common finite exceptional set. Both assertions include individual parameters.

These two facts verify closure under sections: the section at an entrance uses the transported argument as well as the transported relation. They also verify abstraction. Indeed, at $A$ the extension of the body at $B$ with arbitrary local bound arguments is unchanged when the transported free parameters are unchanged. Thus the entire extension, not merely each of its membership bits separately, is locally constant. At $R$ the same reasoning gives equality of entire extensions off a finite set. At $B$ there is no restriction on the current extension and the two return components are the abstractions at $A$ with the corresponding parameters. All further coordinates agree by composition. This argument applies inductively to arbitrary terms and to the logical operations, including identity tests and quantifiers over higher domains: equal lists at a site give the same test on the same full local domain. It also works for relational-valued bodies by including the remaining arguments in the extension. Thus all admitted arrows of the type system are covered.

### The atoms

At $A$ the order is the product of inclusion on $U$ and pointwise inclusion on $V$. Every nonempty $V$ has a proper nonzero restriction: take a nonempty cell on which it is nonempty and retain just one half of that cell. Hence the atoms are exactly current singletons with empty $V$.

At $B$ the order is the product of inclusion on $W$ and the two $A$-orders. Its atoms are current singletons with zero returns, or a single return atom in one coordinate with everything else zero.

At $R$ the order is coordinatewise on $T,U,V,Z$ subject to the finite-exception condition. Its atoms are precisely:

1. a singleton in $T$ alone;
2. a singleton in $U$ alone;
3. a singleton in one $Z(s)$ alone.

Each is admitted and minimal. To see density, nonempty $T,U$ or $Z(s)$ immediately supplies one of these. If $V$ is nonempty, it is nonempty on an infinite cell, so some $Z(s)$ is nonempty as well. This proves Atomicity at $R$ at every relational type.

For self-atomicity, an $A$-atom has empty current extension at every entrance into $B$, and returns to itself. A current $B$-atom vanishes on all nonidentity arrows; a return atom goes to zero or an $A$-atom, whose subsequent entrances have empty current extension. Root atoms of the first kind vanish away from the root. Those of the second kind go to an $A$-atom and have empty current extension at all $B$-arrows. Those of the third kind have just one nonempty transported extension, at their exceptional entrance, where the image is a current $B$-atom. Thus whenever any transported atom is instantiated, its image is an atom. This proves the necessary schema, including its propositional instance.

### Failure of necessary strong actuality

At $A$ the unique true propositional atom is $a=(1,0)$, with the second coordinate constantly false. At every $f_s$ its image is $(0,a,a)$. The $B$-proposition $(0,a,0)$ splits this image into two nonzero parts. Hence $a$ is not strong. Any true strong atom would already be a local atom, since decision of every local proposition precludes a proper nonzero part. There is therefore no true strong atom at $A$. The arrow $h$ witnesses failure of necessary Strong Actuality at $R$.

## 2. Partial access to a distinguished block

Use the thin chain $R\to Q\to K$, including its composite and identities. At $K$ let the individuals be countably many disjoint copies of $2^\omega$, called blocks. Distinguish one block $L$; call the others ordinary. Let $G$ consist of all permutations of the individuals sending blocks to blocks, with arbitrary within-block bijections.

For a finite collection $F$ of blocks let $G_F$ fix their union pointwise. Construct the terminal hierarchy recursively: a relation is a subset of its argument product invariant under some $G_F$. The group action on relations is direct image under the argument actions. This defines a $G$-action at every type since conjugation transports the support blocks. Every terminal object, individuals included, has a finite block support.

Call a terminal object **root-admissible** if it has a support consisting entirely of ordinary blocks. Call it **intermediate-admissible** if it is fixed by the subgroup fixing finitely many ordinary blocks pointwise and preserving each cell of some finite initial-bit partition of $L$ setwise. These latter subgroups also allow depth zero. Root-admissibility implies intermediate-admissibility.

Take singleton individual domains at $R,Q$, mapping to a fixed individual in an ordinary block at $K$. At $Q$ a relation consists of an unrestricted current extension and an intermediate-admissible terminal object. At $R$ it consists of unrestricted extensions at $R,Q$ and a root-admissible terminal object. Transport forgets earlier coordinates. Again this is a recursion on argument types.

### Closure and propositional strength

At $K$ application is equivariant, as are identity, connectives and quantification: the action permutes the entire bound domain bijectively. Induction on terms shows that an abstraction with parameters is fixed by every group element fixing those parameters. Finite lists of terminal parameters have a common finite block support. For root-admissible lists one can use only ordinary blocks; for intermediate-admissible lists take the union of the ordinary supports and the maximum partition depth. These common subgroups verify closure under abstraction and sections at both earlier sites, where the remaining extensions are unrestricted. In particular the terminal restriction is preserved even for quantification over objects not admissible from an earlier site.

At each site the propositional profiles are all subsets of its remaining chain. A singleton profile is strong: along any arrow its restriction is empty or still a singleton, and therefore decides every proposition there. Every nonempty profile contains a singleton. This proves necessary Strong Atomicity at type $t$.

### Selection at the root

The key observation is that any nonempty root-admissible terminal relation contains a tuple of root-admissible objects. Fix its finite ordinary support $F$ and take any tuple in it. The tuple has a common finite block support $H$. A block permutation fixing $F$ pointwise can send $H\setminus F$ into ordinary blocks outside $F$, since there are infinitely many such blocks. Transport the tuple by this permutation. Membership is preserved and its new support is entirely ordinary.

Now let $F^{\sigma t}$ at $R$ be necessarily instantiated. Choose a witness in its current extension and another in its $Q$-extension. By the observation choose a root-admissible witness in its terminal extension. The three singleton extensions form an admitted root property: in particular the terminal singleton is fixed by the support subgroup of its member. This property entails $F$ and is uniquely instantiated at every site. This proves Intensional Choice for every admitted input type, including individuals.

The same observation for tuples proves root Atomicity. A nonempty current or intermediate coordinate admits an isolated singleton there, with the other coordinates empty. A nonempty terminal coordinate admits a root-admissible singleton there, again with the other coordinates empty. Each such profile is minimal nonzero.

### Nonatomicity at the intermediate site

At $Q$ take the unary individual property with empty current extension and terminal extension $L$. It is admitted using depth zero. Any nonzero subproperty has empty current extension and a nonempty terminal subset of $L$ invariant under the subgroup for some finite partition depth. Since that subgroup permits arbitrary permutations within each cell of $L$, this subset is a union of cells. Retaining one half of one included cell gives a proper nonempty intermediate-admissible subset, using the next partition depth. It is also a terminal object, supported by the single block $L$.

Thus no atom lies below this property at $Q$. The arrow from $R$ to $Q$ refutes necessary Atomicity at relational type $et$, despite both root Intensional Choice and necessary propositional Strong Atomicity.
