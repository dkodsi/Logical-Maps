import Classicism.Semantics.TwoStack.OrdinalIndex
import Classicism.Semantics.TwoStack.Full

/-!
# The positive half of Fitelson's theorem

The individual carrier is arbitrary and can be chosen for the negative
half. The auxiliary slots supply the two-element sort, the index order,
and an extra arbitrary sort for the coding argument.
-/
namespace Classicism.TwoStack
open Meta Sorts Sorts.World CategoryTheory
variable {E X : Type}

noncomputable def ground (e : E) (x : X) : Ground where
  W := omegaOne
  E := E
  first := e
  aux := ⟨Unit,fun _ => Bool × omegaOne.O × X,fun _ => (false,omegaOne.zero,x)⟩

noncomputable def groundSetup (e : E) (x : X) : Ground.Setup (ground e x) where
  bits := ⟨.inr (),Prod.fst,fun b => ⟨(b,omegaOne.zero,x),rfl⟩⟩
  indices := ⟨.inr (),fun v => v.2.1,fun a => ⟨(false,a,x),rfl⟩⟩
  order := omegaOne_order
  list := catalogue

theorem aux_cover (e : E) (x : X) : Covers (ground e x).sorts X :=
  ⟨.inr (),fun v => v.2.2,fun a => ⟨(false,omegaOne.zero,a),rfl⟩⟩

theorem positive (e : E) (x : X) (Sig : Signature) (R : (ground e x).Site) :
    (Ground.action Sig R).HoldsAx P.NecModalizedRelationalChoice.schemaIn :=
  Ground.modal_choice Sig R (groundSetup e x) fun σ => ranks ((ground e x).space σ).zero

theorem fitelson_of_obstruction (e : E) (x : X) (j : E ↪ Set omegaOne.O)
    (bad : ∀ M : (ground e x).Site, Ground.Obstruction M .e)
    (Sig : Signature) (R : (ground e x).Site) : Fitelson (Ground.action Sig R) :=
  Ground.choice_result j bad (positive e x) Sig R

/-- A concrete model, before choosing the individuals for the negative half. -/
theorem choice_model (Sig : Signature) :
    ∃ A : Premodel Sig (ground () ()).Site, A.IsModel ∧
      A.HoldsAx P.NecModalizedRelationalChoice.schemaIn := by
  obtain ⟨R⟩ := Sorts.World.exists_world (ground () ()).sorts omegaOne
  exact ⟨Ground.action Sig R,Ground.isModel Sig R,positive () () Sig R⟩

end Classicism.TwoStack
