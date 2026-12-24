import Classicism.Semantics.TwoStack.Closed

/-!
# Signature constants

All relational constants denote the corresponding pure top. This
choice immediately violates Independence in every admitted signature.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {Sig : Signature} {M R : B.Site}

noncomputable abbrev baseVal (M : B.Site) (σ : Meta.Ty) : Dom M σ := name ((laws B σ).default M)

theorem incl_top (M : B.Site) : incl RTy.t M (baseVal M .t) = Set.univ := by
  ext ⟨N,h⟩
  exact iff_true_intro ((N.toPoint.implication (Sentence.bot B.W B.Param)
    (Sentence.bot B.W B.Param)).mpr id)

theorem const_top (Sig : Signature) (R : B.Site) : ∀ (ρ : RTy) (M : B.Site),
    (action Sig R).apply ((action Sig R).constRead ρ M) (incl RTy.t M (baseVal M .t)) =
      incl ρ M (baseVal M ρ)
  | .t, M => by
    change (action Sig R).apply _ ((action Sig R).Incl .t M (baseVal M .t)) = _
    rw [Premodel.apply_Incl]
    rfl
  | .arr σ ρ, M => by
    change (action Sig R).apply _ ((action Sig R).Incl .t M (baseVal M .t)) = _
    rw [Premodel.apply_Incl]
    funext N h x
    obtain ⟨v,e,rfl⟩ := names x
    exact const_top Sig R ρ N

theorem sem_topR (Sig : Signature) (R : B.Site) (ρ : RTy) :
    (action Sig R).sem (𝟙 R) (Term.topR ρ) .nil = incl ρ R (baseVal R ρ) := by
  change (action Sig R).apply ((action Sig R).constRead ρ R)
    ((action Sig R).sem (𝟙 R) Term.top .nil) = _
  rw [Premodel.sem_top _ (isModel Sig R),← incl_top]
  exact const_top Sig R ρ R

theorem not_independent (adm : Sig.Admitted) (R : B.Site) :
    ¬ (action Sig R).HoldsAx (AxiomSet.independence Sig) := by
  obtain ⟨c,ne⟩ := adm.2
  have cl := adm.1 c
  obtain ⟨ρ,e⟩ : ∃ ρ, Sig.typeOf c = Ty.rel ρ := by
    cases eq : Sig.typeOf c with
    | e => exact (ne eq).elim
    | rel ρ => exact ⟨ρ,rfl⟩
    | var n => simp [eq] at cl
  rw [e] at cl
  have sem : (action Sig R).HoldsSentence
      (Term.eq' (e ▸ Term.const c : Term Sig [] (.rel ρ)) (Term.topR ρ)) := by
    rw [Premodel.HoldsSentence,Premodel.holds_eq _ (isModel Sig R),sem_topR]
    have cast : ∀ (τ : Meta.Ty) (r : τ = Ty.rel ρ) (a : Term Sig [] τ),
        (action Sig R).sem (𝟙 R) a .nil = (action Sig R).Incl τ R (baseVal R τ) →
        (action Sig R).sem (𝟙 R) (r ▸ a : Term Sig [] ρ) .nil = incl ρ R (baseVal R ρ) := by
      intro τ r a h
      subst τ
      exact h
    exact cast _ e _ rfl
  intro independent
  apply ((action Sig R).holds_neg (isModel Sig R) (𝟙 R) .nil _).mp _ sem
  refine independent _ ⟨?_,c,[],ρ,e,Term.topR ρ,List.nodup_singleton _,rfl⟩
  have const_cl : (e ▸ Term.const c : Term Sig [] ρ).closedTypes = true := by
    have cast : ∀ (τ : Meta.Ty) (r : τ = Ty.rel ρ) (a : Term Sig [] τ),
        (r ▸ a : Term Sig [] ρ).closedTypes = a.closedTypes := by
      intro τ r a
      subst τ
      rfl
    rw [cast _ e (Term.const c)]
    simp [Term.closedTypes,adm.1 c]
  have hρ : ρ.Closed := cl
  change (Term.neg (Term.eq' (e ▸ Term.const c : Term Sig [] ρ) (Term.topR ρ))).closedTypes = true
  simp [Term.closedTypes,const_cl,hρ]

end Classicism.TwoStack.Ground
