import Classicism.Semantics.TwoStack.Logical
import Classicism.Semantics.TwoStack.McKinsey

/-!
# An unsettled proposition in the concrete action

Transport of a ground token is constant. The truth of its box, and
of the box of its negation, is decided by standard realizability at
every point. The two-bottom switch rules out both.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World

variable {B : Ground}

noncomputable def token (R : B.Site) (a : B.W.O) : Dom R .t :=
  name (x := ⟨_,Local.const (tokenTests B.W a)⟩) (rel_t.mpr fun _ _ => .rfl)

theorem not_mckinsey (Sig : Signature) (R : B.Site) {a b : B.W.O} (e : a ≠ b) :
    ¬ (action Sig R).HoldsAx P.McKinsey.schemaIn := by
  apply not_mckinsey_of_token e _ (isModel Sig R) (token R a)
  intro M h
  constructor
  · intro pos
    apply (M.toPoint.ground_box _).mp
    apply (box_iff _ _).mpr
    rw [Premodel.holds_box _ (isModel Sig R)] at pos
    exact fun _ k => pos k
  · intro neg
    apply (M.toPoint.ground_box _).mp
    apply (box_iff _ _).mpr
    rw [Premodel.holds_box _ (isModel Sig R)] at neg
    intro N k
    specialize neg k
    rw [Premodel.holds_neg _ (isModel Sig R)] at neg
    have e' : negTests B.W (tokenTests B.W a) = B.neg (tokenTests B.W a) := by
      funext π
      simp [negTests,Ground.neg,Tests.imp,Tests.absurd]
    rw [e']
    exact (N.toPoint.neg_iff (p := fun _ => tokenTests B.W a)).mpr neg

/-- A small concrete choice of indices suffices for the modal result. -/
def two : Ground where
  W := ⟨Bool,false,true,fun _ _ => False,fun _ => id,fun h => h.elim⟩
  E := Unit
  first := ()
  aux := ⟨Unit,fun _ => Unit,fun _ => ()⟩

theorem example_action (Sig : Signature) :
    ∃ A : Premodel Sig two.Site, A.IsModel ∧ ¬ A.HoldsAx P.McKinsey.schemaIn := by
  obtain ⟨R⟩ := World.exists_world two.sorts two.W
  exact ⟨action Sig R,isModel Sig R,not_mckinsey Sig R (a := false) (b := true) Bool.false_ne_true⟩

end Classicism.TwoStack.Ground
