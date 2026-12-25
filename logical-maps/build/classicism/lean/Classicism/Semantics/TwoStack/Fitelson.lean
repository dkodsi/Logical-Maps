import Classicism.Semantics.TwoStack.Ordinals

/-!
# Fitelson's theorem in action semantics

One category and one choice of inner domains work for every signature
and every root. Every instance of each transversal principle fails
necessarily. No conjectural axiom or external proof oracle is used.
-/
namespace Classicism.TwoStack
open Meta Sorts Sorts.World

noncomputable abbrev model : Ground :=
  ground firstCode (zeroHeight,fun _ : Height => Tests.absurd omegaOne)

theorem height_cover : Covers model.sorts Height :=
  ⟨.inr (),fun u => u.2.2.1,fun a =>
    ⟨(false,omegaOne.zero,a,fun _ => Tests.absurd omegaOne),rfl⟩⟩

theorem field_cover : Covers model.sorts (Height → Tests omegaOne) :=
  ⟨.inr (),fun u => u.2.2.2,fun f => ⟨(false,omegaOne.zero,zeroHeight,f),rfl⟩⟩

theorem negative (M : model.Site) : Ground.Obstruction M .e :=
  Ground.code_obstruction (B := model) tables (groundSetup _ _) height_cover
    field_cover zeroHeight thin M

/-- Full type-by-type choice separation, with both failures boxed. -/
theorem fitelson (Sig : Signature) (R : model.Site) : Fitelson (Ground.action Sig R) := by
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp code_size
  exact fitelson_of_obstruction _ _ j negative Sig R

theorem exists_root : Nonempty model.Site :=
  Sorts.World.exists_world model.sorts model.W

theorem relational_choice_without_transversal_choice (Sig : Signature) :
    ∃ A : Premodel Sig model.Site, Fitelson A := by
  obtain ⟨R⟩ := exists_root
  exact ⟨Ground.action Sig R,fitelson Sig R⟩

theorem transversal_choice_not_derivable (Sig : Signature) (σ : Meta.Ty) (c : σ.Closed) :
    let T : AxiomSet Sig := Meta.C.axioms ∪
      (P.NecRelationalChoice.schemaIn ∪ P.NecModalizedRelationalChoice.schemaIn)
    ¬ Theorem T (Term.ofPure (P.TransversalChoice.quoted σ)) ∧
    ¬ Theorem T (Term.ofPure (P.Transversal.quoted σ)) := by
  obtain ⟨R⟩ := exists_root
  exact (fitelson Sig R).instances_not_derivable σ c

theorem rc_not_tc (Sig : Signature) :
    ¬ AxiomSet.Entails (P.RelationalChoice.schemaIn : AxiomSet Sig) P.TransversalChoice.schemaIn := by
  obtain ⟨R⟩ := exists_root
  exact (fitelson Sig R).ordinary_not_entailed

end Classicism.TwoStack
