import Classicism.Semantics.TwoStack.Negative
import Classicism.Semantics.TwoStack.Dependent
import Classicism.Certified.Entailed

/-!
# From the two semantic arguments to Fitelson's theorem

Use the map's derivations of the two positive implications and Sun's
type-specific argument at every future point.
-/
namespace Classicism.TwoStack
open Meta CategoryTheory
variable {Sig : Signature} {J : Type} [SmallCategory J] {A : Premodel Sig J}

/-- Strengthen both negative claims to necessary failures. -/
structure Fitelson (A : Premodel Sig J) : Prop where
  model : A.IsModel
  modal : A.HoldsAx P.NecModalizedRelationalChoice.schemaIn
  necessary : A.HoldsAx P.NecRelationalChoice.schemaIn
  ordinary : A.HoldsAx P.RelationalChoice.schemaIn
  noTC : ∀ σ : Meta.Ty, σ.Closed →
    A.HoldsSentence (Term.box (Term.neg (Term.ofPure (P.TransversalChoice.quoted σ))))
  noTransversal : ∀ σ : Meta.Ty, σ.Closed →
    A.HoldsSentence (Term.box (Term.neg (Term.ofPure (P.Transversal.quoted σ))))

private theorem lift_entails {X Y : AxiomSet Signature.pure} (e : X ⟹ Y) :
    AxiomSet.ofPure (Sig := Sig) X ⟹ AxiomSet.ofPure Y := by
  rintro _ ⟨a,h,rfl⟩
  exact Derivable.mono (AxiomSet.ofPure_union_subset X) (Theorem.ofPure (e a h))

/-- Sun's argument works at the particular type in question, even at a
future world. Only one instance of ordinary choice is used there. -/
theorem fitelson_of_mrc (m : A.IsModel)
    (modal : A.HoldsAx P.NecModalizedRelationalChoice.schemaIn)
    (bad : ∀ σ : Meta.Ty, σ.Closed →
      A.HoldsSentence (Term.box (Term.neg (Term.ofPure (P.TransversalChoice.quoted σ))))) :
    Fitelson A := by
  have nec : A.HoldsAx P.NecRelationalChoice.schemaIn :=
    A.entails_holds m (lift_entails
      Proofs.necessary_modalized_relational_choice_implies_necessary_relational_choice.entails) modal
  have rc : A.HoldsAx P.RelationalChoice.schemaIn :=
    A.entails_holds m (lift_entails
      Proofs.necessary_relational_choice_r_implies_relational_choice_r.entails) nec
  refine ⟨m,modal,nec,rc,bad,?_⟩
  intro σ c
  have c' : (Meta.Ty.rel (σ ⇒ RTy.t)).Closed := by simp [c]
  have useRC : A.HoldsSentence (Term.box
      (Term.ofPure (P.RelationalChoice.quoted (σ ⇒ RTy.t) σ))) :=
    nec _ ⟨_,⟨_,_,c',c,rfl⟩,rfl⟩
  have useTC := bad σ c
  rw [Premodel.HoldsSentence, A.holds_box m] at useRC useTC ⊢
  intro W k
  have sun : Meta.Theorem (AxiomSet.ofPure (Sig := Sig) Meta.C.axiomsMinus)
      (Term.imp (Term.ofPure (P.Transversal.quoted σ))
        (Term.imp (Term.ofPure (P.RelationalChoice.quoted (σ ⇒ RTy.t) σ))
          (Term.ofPure (P.TransversalChoice.quoted σ)))) :=
    Theorem.ofPure (Proofs.transversal_and_relational_choice_imply_transversal_choice.derivable σ)
  have step := A.sound m (𝟙 A.W₀ ≫ k) (fun _ h => by obtain ⟨_,p,_⟩ := h; exact p.elim)
    sun .nil (fun _ h => nomatch h)
  rw [A.holds_imp m,A.holds_imp m] at step
  rw [A.holds_neg m]
  exact fun tr => (A.holds_neg m _ _ _).mp (useTC k) (step tr (useRC k))

theorem Fitelson.noTCSchema (t : Fitelson A) : ¬ A.HoldsAx P.TransversalChoice.schemaIn := by
  intro h
  have n := A.holdsSentence_of_box t.model (t.noTC .e (by trivial))
  exact (A.holdsSentence_neg t.model _).mp n (h _ ⟨_,⟨.e,by trivial,rfl⟩,rfl⟩)

theorem Fitelson.ordinary_not_entailed (t : Fitelson A) :
    ¬ AxiomSet.Entails (P.RelationalChoice.schemaIn : AxiomSet Sig) P.TransversalChoice.schemaIn :=
  fun h => t.noTCSchema (A.entails_holds t.model h t.ordinary)


/-- Even granting both necessitated choice schemes, no single closed
instance of either transversal principle follows. -/
theorem Fitelson.instances_not_derivable (t : Fitelson A) (σ : Meta.Ty) (c : σ.Closed) :
    let T : AxiomSet Sig := Meta.C.axioms ∪
      (P.NecRelationalChoice.schemaIn ∪ P.NecModalizedRelationalChoice.schemaIn)
    ¬ Theorem T (Term.ofPure (P.TransversalChoice.quoted σ)) ∧
    ¬ Theorem T (Term.ofPure (P.Transversal.quoted σ)) := by
  have H := A.holdsAx_union t.necessary t.modal
  have drop {p : Meta.Sentence Sig} (n : A.HoldsSentence (Term.box (Term.neg p))) :=
    (A.holdsSentence_neg t.model p).mp (A.holdsSentence_of_box t.model n)
  exact ⟨A.not_theorem_of_model t.model H (drop (t.noTC σ c)),
    A.not_theorem_of_model t.model H (drop (t.noTransversal σ c))⟩

namespace Ground
variable {B : Ground}

theorem choice_result (j : B.E ↪ Set B.W.O) (bad : ∀ M : B.Site, Obstruction M .e)
    (modal : ∀ (Sig : Signature) (R : B.Site),
      (action Sig R).HoldsAx P.NecModalizedRelationalChoice.schemaIn)
    (Sig : Signature) (R : B.Site) : Fitelson (action Sig R) :=
  fitelson_of_mrc (isModel Sig R) (modal Sig R) fun σ _ => no_instance_box Sig R j bad σ

end Ground
end Classicism.TwoStack
