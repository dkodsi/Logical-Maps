import Classicism.ModelStatements

/-! Certificates for the two-stack action model. All use the same witness.
The type-by-type theorem is TwoStack.strengthened. -/
namespace Classicism.Map.Models.realizability_two_stack_bottoms
open Meta TwoStack

private theorem valid : witness.IsModel := (fitelson Signature.sigmaTop root).model

theorem necessary_modalized_relational_choice_r :
    Statements.Models.realizability_two_stack_bottoms.necessary_modalized_relational_choice_r :=
  ⟨valid, (fitelson Signature.sigmaTop root).modal⟩

theorem necessary_axiom_of_infinity_e :
    Statements.Models.realizability_two_stack_bottoms.necessary_axiom_of_infinity_e :=
  ⟨valid, infinity_e Signature.sigmaTop root⟩

theorem necessary_axiom_of_infinity_t :
    Statements.Models.realizability_two_stack_bottoms.necessary_axiom_of_infinity_t :=
  ⟨valid, infinity_t Signature.sigmaTop root⟩

theorem signature_b_r :
    Statements.Models.realizability_two_stack_bottoms.signature_b_r :=
  ⟨Signature.sigmaTop_admitted, valid, Ground.signatureB Signature.sigmaTop root⟩

theorem transversal_choice_r :
    Statements.Models.realizability_two_stack_bottoms.transversal_choice_r :=
  ⟨valid, (fitelson Signature.sigmaTop root).noTCSchema⟩

theorem modal_dot_two :
    Statements.Models.realizability_two_stack_bottoms.modal_dot_two :=
  ⟨valid, no_dotTwo Signature.sigmaTop root⟩

theorem mckinsey :
    Statements.Models.realizability_two_stack_bottoms.mckinsey :=
  ⟨valid, no_mckinsey Signature.sigmaTop root⟩

theorem independence_signature_r :
    Statements.Models.realizability_two_stack_bottoms.independence_signature_r :=
  ⟨Signature.sigmaTop_admitted, valid, Ground.not_independent Signature.sigmaTop_admitted root⟩

end Classicism.Map.Models.realizability_two_stack_bottoms
