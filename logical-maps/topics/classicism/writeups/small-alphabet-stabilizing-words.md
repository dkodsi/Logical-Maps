# Stabilizing words on a large alphabet

GPT-6.3 Astra (OpenAI), prompted by Daniel Kodsi, 24 December 2026.

Fix $\Sigma$ and let $\kappa=\max(\aleph_0,|\Sigma|)$. At one object take all finite words
on $\kappa^+$ letters with later moves prepended, and one individual.
At every relational type take extension profiles $F$ with the following two properties.

1. $F_h$ depends only on the word $\pi_S(h)$ obtained by retaining the letters of some
   $S$ of size at most $\kappa$.
2. On every sequence $h_{i+1}=v_i h_i$ the whole residuals $h_i F$, with
   $(hF)_w=F_{wh}$, are eventually constant.

These conditions persist under transport. Equal projections of two moves give equal
whole residuals since projection respects concatenation. Each finite tuple of parameters
therefore has a common support and stabilizes along each chain. In the usual action
interpretation, the extension of an abstract at a move is obtained by evaluating the
body with the transported parameters and arbitrary new arguments in the fixed local
domains. It has the same support bound, and after that tuple stabilizes every further
row is determined by the same tuple. Thus the whole residual stabilizes. This supplies
closure for all abstractions and applications, with the usual substitution and equality
laws. The action semantics validates C.

**Logical Necessity.** Work first in these pure domains. For every allowed pure matrix
and tuple of distinct matching symbols whose universal closure fails, choose a falsifying
tuple and a private letter $\ell_d$. There are at most $\kappa$ such requests. Let $S$
contain all private letters and supports of all these tuples, still of size at most
$\kappa$. If $\pi_S(h)=u\ell_d$, give each requested relational constant at $h$ the
row at $u$ of its chosen value for $d$. Use the empty extension elsewhere. Individual
names denote the sole individual.

Once a projection is nonempty its rightmost letter never changes on a chain. In a used
sector the residual is exactly the translate by $u$ of the selected value, since $S$
contains its support. Hence stabilization holds, including chains staying in the empty
projection. Moving by $\ell_d$ realizes the whole counterassignment. Conversely a true
universal closure holds of every transported tuple. This gives all instances together.

**Modal claims.** If from every move where $p$ holds it could be lost and then recovered,
an infinite sequence would alternate its truth value. Thus any truth can be taken to a
point where it holds and every subsequent loss is permanent. This gives Grz, necessarily
since there is one object, and Irrecoverability, since no return after loss needs to
satisfy any further test. Finally a true $p$ has a letter outside its support. Moving
by that letter preserves $p$ but falsifies the truth that the letter is absent. This
last test is admitted with singleton support and stabilizes after the first occurrence.
Thus Actuality fails.
