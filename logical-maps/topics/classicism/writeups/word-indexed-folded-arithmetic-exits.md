# Word-indexed folded arithmetic exits

At the infinite site R, Barcan holds at every type along with Finite Inextensibility and Finite Rigidity. Necessity of Arithmetic fails at type t.

Use singleton individuals. All constructions below are in ZFC.

## Arithmetic exits

Take two independent constant-domain modal models L⁺ and L⁻ with universal accessibility, singleton individuals, infinite propositional domain, and opposite answers to one arithmetical sentence A at type t, with I_t true throughout both.

Here are details ensuring their availability. Start with the full constant-domain model on countably infinitely many worlds, with relational domains the sets of all world-indexed extensions. Use its recursive many-sorted Henkin axiomatization: world and entity sorts, application at a world, extensionality over all worlds and tuples, and world-indexed comprehension for every first-order matrix in this presentation. Include singleton individuals, infinity of the proposition sort, and universal truth of I_t. These axioms hold in the full model: current predicates and graphs are unrestricted, so the finite cardinalities are exactly the ordinary natural numbers, by finite adjunction and induction using the collection of externally finite cardinalities. Thus its arithmetic is standard. The recursively enumerable theory cannot prove the universal translations of every true arithmetic sentence, since otherwise enumerating those proofs would enumerate true arithmetic. Choose such an unproved true sentence A. First-order completeness gives a Henkin model with A false somewhere. For the exits it suffices to use this model and the full model; no uniformity of A within the Henkin model is needed. Comprehension and extensionality give the ordinary constant-domain interpretation of C, with necessity testing all worlds. In particular all witnesses are already available in the common domain of their exit model.

## Sites

The ordinary sites are R with countably many slots and S_m with m slots, m≥1. Ordinary arrows are all maps of slots decorated at each source slot by a finite word over ℕ. Compose by following slots and concatenating words in traversal order. Identities use empty words.

For each m,n add T_{mn}, with m+1 slots. From any ordinary site to T_{mn} allow all decorated maps h. Write d for the undecorated map of its slots onto S_m fixing the first m and sending the extra slot to 1. The only continuation needed at T_{mn}, besides its current evaluation, is a return j to S_m; after h this gives the ordinary map dh. All further continuations use that return. At each ordinary site, an assignment of a finite word to each slot specifies an entrance into each arithmetic model. Under ordinary precomposition, prefix each assigned target word by the word at the corresponding source slot. At T use these entrances through j.

## Domains

Recursively on relational types, let E_V be the powerset of the product of the local argument domains at V (bits for scalars). At an ordinary site U take:

* an E_V row at every ordinary arrow U→V;
* for each m, a sequence indexed by n of entire tables h↦E_{T_{mn}} for arrows U→T_{mn}, modulo eventual equality of entire tables;
* for each arithmetic model, a table of whole exit entities of the corresponding type indexed by assignments of finite words to the source slots.

At R require a common finite pin of source slots: each table entry depends only on the decorated map on the pin, for fixed target. Use representatives satisfying this restriction. At S_m no restriction is needed. At T_{mn} take E_{T_{mn}} times the whole S_m domain of the same type. This is a noncircular specification: ordinary domains use only lower-type local argument domains, then the T domains use the resulting ordinary domains.

Ordinary transport precomposes rows, including the exit tables by prefixing words. The h entrance reads the chosen current row and takes as its return coordinate the whole ordinary transport along dh. Return projects. Individuals have unique transports. Relational constants can be top.

For precision, evaluate terms simultaneously at all sites by local application, quantification and abstraction, assembling ordinary values from the local calculations on transported assignments at every indicated row, and the whole exit values. Assemble T values from their local calculation and the calculation on the return assignment. This is induction on terms, not on paths. Ordinary precomposition commutes with assembly by word concatenation; return commutes by projection. At h the assembled entrance calculation agrees because the return assignment is exactly the dh assignment. Changing any parameter representative changes only finitely many entire n tables for each m; this is uniform in the local bound arguments, which are quantified afresh. A common finite pin of the free parameters suffices for the assembled R tables, including the return assignments. Exit closure is Henkin comprehension. These facts give substitution, abstraction and beta and eta; local classical rules hold, and universally coextensive bodies have identical assembled abstractions. Unequal values are separated by current singleton tests at the new sites, and by comprehension at the exits. This verifies C as in the simultaneous semantics of [the folded return model](folded-return-atom.html).

Consequently necessity at an ordinary site tests all ordinary rows, all h rows for cofinitely many n separately for each m, and necessity in each exit. At T it tests the current row and necessity at the return. In particular necessary inclusion is row inclusion with these same qualifications. All current extensions at the new sites are available.

## Barcan at R

Use the possible-witness formulation. For an ordinary arrow a and witness y, reserve fresh R slots outside a pin of the tested property F, one per slot of a pin of y (all slots at a finite target). Embed those slots back into the reserves by an empty-word map g. Modify a there to invert g, leaving its action on F unchanged. The current witness gy now works. Exit witnesses lift by the constant exit tables.

The remaining case supplies, for fixed m and infinitely many n, arrows h_n and T witnesses y_n=(B_n,z_n). Reserve m+1 fresh slots outside F's pin. Modify h_n on them to hit respectively the m ordinary slots and the extra slot, with one-letter word n on each. Call the result b_n. This preserves the entire transported F, including its return.

Construct one R witness x with entrance y_n at b_n on these indices. On ordinary and T rows use the following decoding rule. Require that the first m reserved slots have common initial letter n from the selected indices and that the last reserve has precisely the same decorated image as the first. Remove the common initial letter on the first m slots and read the resulting decorated m-slot map as the argument of the corresponding table of z_n. On exit tables do the same using just the words, requiring equality of the first and last reserved words.

After db_n and every continuation, the first and last reserves have identical decorated images. Thus the ordinary transport along db_n is z_n in every table. At b_n itself the last reserve instead reaches the extra slot. At that target T_{mn}, whenever the reserved images and words match those of b_n, prescribe B_n. This is disjoint from every decoding prescription. Use arbitrary defaults elsewhere. The resulting entity is pinned by the reserves and gives precisely (B_n,z_n) at b_n. Individuals need no coding. Infinitely many successful indices suffice for possibility, proving the lifting at R.

## Finiteness

Let F at R be inextensible with infinite current extension. Factor its pin through some S_m by empty-word maps a:R→S_m and k:S_m→R with ka fixing the pin. Thus kaF=F. Put Z=aF. It is weakly inextensible and necessarily weakly inextensible. Its current extension must be infinite: otherwise at the single ordinary row k omit a tuple of F outside the image of that finite extension, leaving the tester full elsewhere. Every current Z tuple passes necessarily, contrary to weak inextensibility.

Choose distinct current Z tuples x_i. At each n use the empty-word inclusion u_n:S_m→T_{mn} into the first m slots. Its return is identity. Cofinitely the transported Z is weakly inextensible. At each such n every x_i is the return of some tuple in its current extension: otherwise use a T tester full except for omitting x_i at the identity row of its return coordinate. This contradicts weak inextensibility there.

Choose at each such n a tuple returning to x_n. The S_m tester full except for omitting this tuple at u_n is admitted, since S_m has finitely many slots. Every fixed current tuple passes necessarily, since failure requires equality to x_n. Yet Z does not entail the tester. This contradiction proves finite inextensibility; finite rigidity follows by the defining inextensibility clause of rigidity. External finiteness implies internal finiteness by finite adjunction.

Finally both arithmetic exits are accessible at R and have witnesses to opposite answers under I_t. Thus the arithmetic necessity instance fails. The construction uses local Barcan only: at the finite sites the diagonal tester is precisely why the corresponding witness lifting fails.
