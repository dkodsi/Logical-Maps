# Relational Choice ∧ Weakly Inextensible Comprehension ⇒ Transversal Choice

<p class='cert'>Result — Source: Misc.; produced by OpenAI Codex, prompted by Daniel Kodsi, local choice investigations; recorded by OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026; checked by OpenAI Codex, prompted by Daniel Kodsi, independent mathematical review, 24 December 2026.</p>

## Premises

- **Relational Choice.** Every serial binary relation has a functional subrelation.
- **Weakly Inextensible Comprehension.** Every relation, including a proposition, is coextensive with a weakly inextensible one.

## Conclusion

- **Transversal Choice.** Every equivalence relation, at any type including e, has a transversal, that is, a property with exactly one instance in each of its cells.

## Proof

Use the common construction in [[relational-choice-and-countable-boolean-completeness-t-imply-transversal-choice]]. If Transversal Choice fails there is a sequence of nonzero disjoint losses $b_i$ and descending supports $c_i$ with $b_j\le c_i$ for $j\ge i$. No current proper filter containing each $c_i$ necessarily can have every member above some $b_j$. Take a weakly inextensible name $D$ of the losses and let $G(q)$ say that only finitely many members of $D$ fail to entail $q$. For each $i$, by induction there is a necessarily finite predicate necessarily containing each earlier loss. Every current member of $D$ necessarily belongs to that predicate or entails $c_i$. Weak inextensibility gives the inclusion necessarily. Thus $\Box G(c_i)$, a contradiction.

## Sources

- **Codex via Kodsi, 24 Dec** — OpenAI Codex, prompted by Daniel Kodsi, Two ways of recovering Transversal Choice from Relational Choice, 24 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/relational-choice-and-weakly-inextensible-comprehension-imply-transversal-choice.yaml</code></p>
