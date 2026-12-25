import Classicism.Semantics.ActionFacts
import Classicism.Certified.Signatures
import Classicism.Semantics.TwoStack.Token

/-!
# The token argument against McKinsey

The two implications in `count` isolate the use of the counting formula
for two fixed ground predicates. They are required at every continuation
of the original proposition. They do not follow from the machine alone.
-/

namespace Classicism.TwoStack
open Meta CategoryTheory

variable {Sig : Signature} {C : Type} [SmallCategory C]

/-- If p never settles in either direction, it refutes McKinsey. -/
theorem not_mckinsey_of_unsettled (A : Premodel Sig C) (M : A.IsModel)
    (p : A.Dom A.W₀ .t)
    (hu : ∀ {v : C} (h : A.W₀ ⟶ v),
      ¬ A.Holds h (Term.box Term.v0) (A.push h (.cons p .nil)) ∧
      ¬ A.Holds h (Term.box (Term.neg Term.v0)) (A.push h (.cons p .nil))) :
    ¬ A.HoldsAx P.McKinsey.schemaIn := by
  intro hmc
  have mc : A.HoldsSentence (Term.forall' (σ := .t)
      (Term.imp (Term.box (Term.dia Term.v0)) (Term.dia (Term.box Term.v0)))) :=
    hmc _ ⟨P.McKinsey.quoted, rfl, rfl⟩
  unfold Premodel.HoldsSentence at mc
  rw [A.holds_forall M] at mc
  specialize mc p
  rw [A.holds_imp M, A.holds_box M, A.holds_dia M] at mc
  have pos : ∀ {v : C} (h : A.W₀ ⟶ v),
      A.Holds (𝟙 A.W₀ ≫ h) (Term.dia Term.v0) (A.push h (.cons p .nil)) := by
    intro v h
    rw [Category.id_comp, A.holds_dia M]
    by_contra hn
    apply (hu h).2
    rw [A.holds_box M]
    intro u i
    rw [A.holds_neg M]
    exact fun hyp => hn ⟨u, i, hyp⟩
  obtain ⟨v, h, settle⟩ := mc pos
  rw [Category.id_comp] at settle
  exact (hu h).1 settle

/-- The only counting instances needed for this verdict are the ones
for a fixed token and its negation. -/
theorem not_mckinsey_of_token {W : Indices} {a b : W.O} (ab : a ≠ b)
    (A : Premodel Sig C) (M : A.IsModel) (p : A.Dom A.W₀ .t)
    (count : ∀ {v : C} (h : A.W₀ ⟶ v),
      (A.Holds h (Term.box Term.v0) (A.push h (.cons p .nil)) →
        StandardRealizer W (tokenTests W a)) ∧
      (A.Holds h (Term.box (Term.neg Term.v0)) (A.push h (.cons p .nil)) →
        StandardRealizer W (negTests W (tokenTests W a)))) :
    ¬ A.HoldsAx P.McKinsey.schemaIn := by
  obtain ⟨hl, hr⟩ := token_unsettled ab
  exact not_mckinsey_of_unsettled A M p fun h =>
    ⟨fun h1 => hl ((count h).1 h1), fun h2 => hr ((count h).2 h2)⟩

end Classicism.TwoStack
