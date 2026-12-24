import Classicism.Semantics.TwoStack.Lift
import Classicism.Semantics.TwoStack.Unsettled

/-!
# Failure of each quoted instance of Transversal Choice

The semantic obstruction at one type transfers to all types by equality of
rows. Here we discharge the syntax of the map question, including at
arbitrary arrows out of the chosen root.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory
variable {B : Ground} {Sig : Signature} {R M : B.Site} {Γ : Ctx} {σ τ : Meta.Ty}
variable (h : R ⟶ M) (g : IEnv (Dom M) Γ)

theorem one (u : Var Γ (σ ⇒ RTy.t)) (x : Var Γ σ) :
    (action Sig R).Holds h (.app (.var u) (.var x)) g ↔
    trueAt (ap (g.get u) (g.get x)) := by
  simp only [Premodel.Holds,Premodel.sem,Premodel.apply_Incl]
  change trueAt (move (𝟙 M) _ (ap (move (𝟙 M) _ (g.get u)) (g.get x))) ↔ _
  rw [move_id,move_id]

theorem pair (u : Var Γ (Binary σ τ)) (x : Var Γ σ) (y : Var Γ τ) :
    (action Sig R).Holds h (.app (.app (.var u) (.var x)) (.var y)) g ↔
      related (g.get u) (g.get x) (g.get y) := by
  simp only [Premodel.Holds,Premodel.sem,Premodel.apply_Incl]
  change trueAt (move (𝟙 M) _
    (ap (move (𝟙 M) _ (ap (move (𝟙 M) _ (g.get u)) (g.get x))) (g.get y))) ↔ _
  rw [move_id,move_id,move_id]
  rfl

theorem eq_var (x y : Var Γ σ) :
    (action Sig R).Holds h (Term.eq' (.var x) (.var y)) g ↔ g.get x = g.get y :=
  ((action Sig R).holds_eq (isModel Sig R) h g _ _).trans
    ((action Sig R).Incl_injective σ M).eq_iff

theorem no_instance {R M : B.Site} (i : R ⟶ M) (bad : Obstruction M σ) :
    ¬ (action Sig R).Holds i (Term.ofPure (P.TransversalChoice.quoted σ)) .nil := by
  obtain ⟨U,e,none⟩ := bad
  intro tc
  have m : (action Sig R).IsModel := isModel Sig R
  simp only [Term.ofPure,Premodel.holds_forall _ m,Premodel.holds_exists _ m,
    Premodel.holds_imp _ m,Premodel.holds_conj _ m,one,pair,eq_var,IEnv.get] at tc
  obtain ⟨S,s⟩ := tc U ⟨e.refl,fun _ _ => e.symm,fun _ _ _ => e.trans⟩
  exact none S s

theorem no_instance_box (Sig : Signature) (R : B.Site)
    (j : B.E ↪ Set B.W.O) (bad : ∀ M : B.Site, Obstruction M .e) (σ : Meta.Ty) :
    (action Sig R).HoldsSentence (Term.box (Term.neg (Term.ofPure (P.TransversalChoice.quoted σ)))) := by
  unfold Premodel.HoldsSentence
  rw [Premodel.holds_box _ (isModel Sig R)]
  intro M k
  rw [Premodel.holds_neg _ (isModel Sig R)]
  exact no_instance _ (obstruction_at_all_types j (bad M) σ)

end Classicism.TwoStack.Ground
