import Classicism.Semantics.TwoStack.Logical
import Classicism.Semantics.ActionFacts
import Classicism.Certified.Signatures

/-!
# A closed sentence has a fixed ground test

Necessity of such a sentence only depends on standard realizability.
Thus a sentence true here remains possible at every later point.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {Sig : Signature}

theorem closed_test (R : B.Site) (p : Meta.Sentence Sig) :
    ∃ A : Tests B.W, ∀ (M : B.Site) (h : R ⟶ M),
      (action Sig R).Holds h p .nil ↔ M.holds (fun _ => A) := by
  obtain ⟨F,u⟩ := realized R p
  refine ⟨F .nil,fun M h => ?_⟩
  have a := u h ⟨_,Local.const .nil⟩ .nil (by intro σ v; cases v)
  exact (tracks_t.mp a M (𝟙 M)).symm

theorem signatureB (Sig : Signature) (R : B.Site) :
    (action Sig R).HoldsAx (AxiomSet.signatureB Sig) := by
  rintro _ ⟨_,p,rfl⟩
  have m : (action Sig R).IsModel := isModel Sig R
  obtain ⟨A,t⟩ := closed_test R (Term.neg p)
  unfold Premodel.HoldsSentence
  rw [Premodel.holds_imp _ m,Premodel.holds_box _ m]
  intro yes M h
  rw [Premodel.holds_dia _ m]
  by_contra none
  have boxA : M.holds (Sentence.box (fun _ => A)) := by
    apply (box_iff _ _).mpr
    intro N k
    apply (t N ((𝟙 R ≫ h) ≫ k)).mp
    rw [Premodel.holds_neg _ m]
    exact fun a => none ⟨N,k,a⟩
  have no := (t R (𝟙 R)).mpr
    (R.toPoint.dropBox ((R.toPoint.ground_box A).mpr ((M.toPoint.ground_box A).mp boxA)))
  exact ((action Sig R).holds_neg m _ _ _).mp no yes

end Classicism.TwoStack.Ground
