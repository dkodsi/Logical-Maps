import Classicism.Certified.Entailed
import Classicism.Background.FiniteRelations

/-!
# A one-sided infinite chain suffices for Infinity

Only the domain of the partial injection needs to be mapped into itself.
This keeps the construction at higher types independent of the elements
outside the embedded copy of the individuals.
-/
namespace Classicism.TwoStack

theorem infinite_of_shift {σ : Type} [Ty σ] :
    ∀ R : σ → σ → Prop,
    (∀ x y, R x y → ∃ z, R y z) →
    (∀ x y z, R x y → R x z → y = z) →
    (∀ x y z, R x z → R y z → x = y) →
    (∃ a, (∃ b, R a b) ∧ ¬ ∃ x, R x a) →
    P.AxiomOfInfinity σ :=
  fun R next fn inj start h => start.elim fun a ha => ha.2
    ((dedekind_finite_rel (λ x ↦ ∃ y, R x y) R
      (finiteRel_subset (λ _ ↦ True) _ h (fun _ _ => trivial))
      (fun x y _ => next x y)
      (fun x hx => hx.elim fun y r => ⟨y,r,fun z s => fn x z y s r⟩)
      (fun x y z _ _ => inj x y z) a ha.1).elim fun m u => ⟨m,u.2⟩)

#classicism_derive Classicism.TwoStack.infinite_of_shift

end Classicism.TwoStack
