import Classicism.Semantics.TwoStack.Infinity
import Classicism.Semantics.TwoStack.Branches
import Classicism.Semantics.Interpretations

/-!
# A common witness for the map's individual verdicts

The general theorems allow any signature and any root. The map records
one model, so take the usual one-symbol signature and fix the root once.
-/
namespace Classicism.Meta.Premodel
open CategoryTheory

/-- Counterpart of Intensional.Premodel.Admitted for ordinary action models. -/
def Admitted {Sig : Signature} {J : Type} [SmallCategory J] (_ : Premodel Sig J) : Prop :=
  Sig.Admitted

end Classicism.Meta.Premodel

namespace Classicism.TwoStack
open Meta Cardinal

noncomputable def root : model.Site := Classical.choice exists_root

noncomputable abbrev witness := Ground.action Signature.sigmaTop root

theorem strengthened (Sig : Signature) (R : model.Site) :
    Fitelson (Ground.action Sig R) ∧
    ∀ σ, (Ground.action Sig R).HoldsSentence
      (Term.box (Term.ofPure (P.AxiomOfInfinity.quoted σ))) :=
  ⟨fitelson Sig R,necessary_infinity Sig R⟩

theorem no_mckinsey (Sig : Signature) (R : model.Site) :
    ¬ (Ground.action Sig R).HoldsAx P.McKinsey.schemaIn := by
  have : Infinite omegaOne.O := aleph0_le_mk_iff.mp (omegaOne_size.symm ▸ aleph0_lt_aleph_one.le)
  obtain ⟨a,b,e⟩ := exists_pair_ne omegaOne.O
  exact Ground.not_mckinsey Sig R (B := model) (a := a) (b := b) e

theorem no_dotTwo (Sig : Signature) (R : model.Site) :
    ¬ (Ground.action Sig R).HoldsAx P.DotTwo.schemaIn :=
  Ground.not_dotTwo Sig R (groundSetup _ _).bits

end Classicism.TwoStack
