# Priority profiles with an exit to an index-symmetric stack

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.

**Claim.** In ZFC there is a model of C with Finite Weak Inextensibility and necessary Finite Inextensibility in which necessary Finite Weak Rigidity fails. The counterexample to the last principle is at argument type $t$.

Use the construction in the first section of [[priority-profiles-unpaired-exit]] with the base of [[index-symmetric-stack-base]] as $K$. Both the root and the exit have one individual. At each relational type the second coordinate is the whole symmetric base entity with all its layers. The root uses all the priority profiles on its enlarged argument domains. The term, signature and diagonal arguments of that section apply unchanged. In particular the tester of an infinite root extension takes top in the whole stack coordinate. Hence the root satisfies Finite Weak Inextensibility, and for each closed instance $A$,
$$
 \text{root}\models\Box A
 \quad\Longleftrightarrow\quad
 (\text{root}\models A)\ \land\ (K\models\Box A).
$$

Here are the two inputs from the stack construction. At the base, finitary permutations of the entrance indices preserve forecasts equivariantly. Each forecast condition on symmetric parameters that holds on a broad tree holds on every sequence of distinct indices, since every finite length occurs with distinct indices on the tree and all such sequences of a given length form one orbit. For an infinite set of distinct base propositions one can take the propositions true only in layer $k$ with empty forecasts, one for each $k$. Form the property whose members are this set, with their images used after each number of returns and each sequence of entrances. The property is weakly persistent. A base tester necessarily accepting each member must accept every such image on sequences of distinct indices by the orbit argument. Those sequences form a common broad tree, giving weak inextensibility. This is the infinite weakly rigid property from the stack write-up.

Nevertheless Finite Inextensibility is necessary there. At positive depth the top forecast is unrestricted. For an inextensible relation, at cofinitely many entrances the arriving extension must return onto at least the entire present extension. Indeed, a missed tuple can be removed by a tester solely at the first return, contradicting weak inextensibility after that entrance. If the current extension were infinite, omit one arriving tuple with a different return at each such entrance in the unrestricted top forecast. Every fixed tuple then passes after deleting at most one first entrance, while inclusion fails. This is the positive-depth diagonal of [[reduced-power-stack]]. At the symmetric base one entrance reaches positive depth. Inextensibility persists there, so cofinitely many arriving extensions are finite. The same first-return test applies since removing a fixed base tuple leaves a symmetric extension. Its coverage bound makes the base extension finite too. This proves the boxed input at all types as in [[index-symmetric-stack-base]].

Now the root also satisfies local Finite Inextensibility because inextensibility entails weak inextensibility. The transfer formula gives necessary Finite Inextensibility, hence necessary Finite Rigidity. The exit's infinite weakly rigid property refutes both necessary Finite Weak Rigidity and necessary Finite Weak Inextensibility. Locally, Finite Weak Inextensibility implies Finite Weak Rigidity and therefore Tame Rigidity and Weakly Rigid Power by the map's finite rigid bound lemma.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
