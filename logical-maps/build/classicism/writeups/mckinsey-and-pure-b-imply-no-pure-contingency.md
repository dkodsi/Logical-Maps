# Pure recurrence and the McKinsey principle

The interaction between pure B and McKinsey yields a general settlement theorem, of which No Pure Contingency is the immediate consequence.

Write

$$M(p):=\Box\Diamond p\to\Diamond\Box p,$$

and let $\mathsf{MK}$ abbreviate $\forall p\,M(p)$. The two McKinsey principles are $\mathsf{MK}$ and $\Box\mathsf{MK}$, respectively.

We use the normal modal laws of $C$, in particular reflexivity and transitivity. The relevant consequences of transitivity are

$$\Diamond\Diamond P\to\Diamond P,\qquad \Box P\to\Box\Box P.$$

No instance of 5 is assumed.

## Recurrence of pure possibilities

**Lemma 1.** Assume pure B. For every closed pure sentence $P$,

$$\Diamond P\to\Box\Diamond P.$$

**Proof.** The sentence $\Diamond P$ is itself closed and pure. The pure B instance for this sentence is

$$\Diamond P\to\Box\Diamond\Diamond P.$$

By transitivity and normality,

$$\Box\Diamond\Diamond P\to\Box\Diamond P.$$

Composition proves the claim. $\square$

This is a schema restricted to closed pure sentences. In particular, the argument has not established the universally quantified principle $\forall p(\Diamond p\to\Box\Diamond p)$.

## Incompatible possibilities obstruct McKinsey

**Lemma 2.** Let $P,Q$ be closed pure sentences such that $C$ proves $P\to\neg Q$. Under pure B,

$$\Diamond P\land\Diamond Q\to\Box\neg\mathsf{MK}.$$

**Proof.** Suppose $\Diamond P$ and $\Diamond Q$. Lemma 1 gives

$$\Box\Diamond P\land\Box\Diamond Q.$$

Since $P$ and $Q$ are provably incompatible, normality gives

$$\Box\Diamond Q\to\Box\Diamond\neg P.$$

By modal duality, $\Box\Diamond\neg P$ is equivalent to $\neg\Diamond\Box P$. Consequently,

$$\Box\Diamond P\land\neg\Diamond\Box P,$$

which is precisely the failure of $M(P)$.

In fact this failure is necessary. Transitivity applied separately to the two recurrent possibilities gives

$$\Box\Box\Diamond P\land\Box\Box\Diamond Q.$$

The implication

$$(\Box\Diamond P\land\Box\Diamond Q)\to\neg M(P)$$

is a theorem of the underlying modal logic given the provable incompatibility. Necessitating this implication and applying normality therefore yields $\Box\neg M(P)$.

Finally, universal instantiation gives the theorem $\mathsf{MK}\to M(P)$. Its necessitated contrapositive yields $\Box\neg\mathsf{MK}$. $\square$

Notice that the necessity in this conclusion does not come from necessitating pure B. Pure B was used only at the initial point, to obtain the two necessary possibilities. Their further persistence follows from transitivity.

## Settlement of closed pure sentences

**Theorem.** Under pure B, even $\Diamond\mathsf{MK}$ suffices for the schema

$$\Box P\lor\Box\neg P\qquad(P\text{ closed and pure}).$$

**Proof.** Failure of an instance is equivalent to $\Diamond P\land\Diamond\neg P$. Apply Lemma 2 with $Q=\neg P$ to obtain $\Box\neg\mathsf{MK}$, contradicting $\Diamond\mathsf{MK}$. $\square$

By reflexivity, each of $\mathsf{MK}$ and $\Box\mathsf{MK}$ implies $\Diamond\mathsf{MK}$. Thus either McKinsey premise, together with pure B, suffices for this settlement theorem.

## No Pure Contingency

Let $P$ be a closed pure sentence. By the theorem, $\Box P\lor\Box\neg P$. If $P$ is true, the second disjunct is false by reflexivity, so $\Box P$. Hence McKinsey and pure B imply $P\to\Box P$ for every closed pure $P$, which is No Pure Contingency.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
