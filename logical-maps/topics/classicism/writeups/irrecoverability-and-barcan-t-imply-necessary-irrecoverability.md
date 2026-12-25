# Propagating Irrecoverability, and 5 versus ND

Write J(p) for p together with the local condition that after a loss and subsequent recovery of p, every truth at the starting point is still possible. Irrecoverability says that each truth p has ◇J(p). Write B for Barcan at type t.

## Irrecoverability and B imply necessary Irrecoverability

Otherwise, by B at the source there is a current proposition t such that w := t ∧ □¬J(t) is possible. By Irrecoverability w is false here. At every w there is a then-true r with

$$
\Diamond(\neg t\land\Diamond(t\land\Box\neg r)).
$$

Indeed J(t) fails there. Every later t is again w. Thus from every w we can go via L := ¬t ∧ ◇w to another w.

Put b := □(w → □(L → B)). Consider two cases.

* Suppose w ∧ b is possible. Use the current truth p := B ∧ ¬w ∧ ◇(w ∧ b). Pass to a J(p) point y. By B there, move ∃r in the displayed witness at the possible w ∧ b point out through the possibility, retaining w ∧ b, the truth of r there, and the entire displayed condition. Thus ◇r is true at y. Proceed through that w ∧ b, where p is lost, to the indicated t ∧ □¬r. Take a further L. At L we have B by the earlier b, and ◇(w ∧ b) since b persists. So p is regained. But ◇r has become impossible by 4, contradicting J(p).
* Otherwise every w can reach an L ∧ ¬B followed by w, by expanding ¬b. Use the current truth p := w ∨ (B ∧ ◇w). Pass to a J(p) point y. If w holds there take r as displayed. Otherwise B there again gives one r with a possible w where r holds and the display holds. Either way ◇r is true at y. Proceed to the indicated t ∧ □¬r, hence w. Now take L ∧ ¬B and then w. This loses and regains p after ◇r became impossible, again a contradiction.

## Necessary Irrecoverability implies necessarily 5 ⇒ ND

There is no Barcan assumption here. Reason anywhere under necessary Irrecoverability. Suppose w := T ∧ □₅ T ∧ ¬$\Box_{\mathrm{ND}}$ T holds. Whenever w holds it is possible to lose w and regain it, since ¬$\Box_{\mathrm{ND}}$ T with guard w gives ◇(¬T ∧ ◇w).

Use the operator X(r)=□(◇w → r). Necessarily it has N and K. At every w it cannot be S5, since X(T) fails while □₅ T holds. Thus the B-law of S5 operators (modal symmetry, not Barcan) must fail somewhere. Expanding this failure, every w sees

$$
s:=\exists r\,(r\land\Diamond(\Diamond w\land\neg\Diamond(r\land\Diamond w))).
$$

In particular each s has a current truth r ∧ ◇w that can be made permanently impossible on the way to a w. No lifting to an earlier point is needed.

If some accessible w cannot see w ∧ s, work in that cone. There s is possible, and every s can lose the indicated truth permanently on reaching a w, thus losing s, and regain s subsequently. Hence no s there satisfies J(s), contradicting Irrecoverability at an s point.

Otherwise every w in the original cone can see w ∧ s. At any w ∧ s make the indicated truth permanently impossible on the way to w. From that w lose w and regain w, then proceed to w ∧ s. Thus every w ∧ s can lose and regain w ∧ s after a current truth has become impossible. This contradicts Irrecoverability at a w ∧ s point.

OpenAI Codex, prompted by Daniel Kodsi, 24 December 2026.
