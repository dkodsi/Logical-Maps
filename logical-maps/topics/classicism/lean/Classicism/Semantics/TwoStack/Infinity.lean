import Classicism.Semantics.TwoStack.Shift
import Classicism.Semantics.TwoStack.Dedekind

/-!
# Necessary Infinity at every type

The quantified axiom uses the internal finite cardinalities. Cite a
derived theorem of C to use their induction principle, without assuming
that the natural numbers of a world are standard.
-/
#classicism_schema Classicism.P.AxiomOfInfinity

namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {σ : Meta.Ty} {M R : B.Site}

theorem Copy.infinity (C : B.Copy σ) (f : Option B.E ≃ B.E)
    (Sig : Signature) (h : R ⟶ M) :
    (action Sig R).Holds h (Term.ofPure (P.AxiomOfInfinity.quoted σ)) .nil := by
  let s : B.E ↪ B.E := ⟨fun x => f (some x),fun _ _ e => Option.some.inj (f.injective e)⟩
  let D := C.pre s
  obtain ⟨U,u⟩ := C.linkage D M
  have m : (action Sig R).IsModel := isModel Sig R
  have rule := (action Sig R).sound m h (fun _ h => by obtain ⟨_,p,_⟩ := h; exact p.elim)
    (Theorem.ofPure (Sig := Sig) (infinite_of_shift.derivable σ)) .nil (fun _ h => nomatch h)
  simp only [Term.ofPure,Premodel.holds_forall _ m,Premodel.holds_exists _ m,
    Premodel.holds_imp _ m,Premodel.holds_conj _ m,Premodel.holds_neg _ m,
    pair,eq_var,IEnv.get] at rule
  specialize rule U
  simp only [u] at rule
  unfold P.AxiomOfInfinity.quoted
  simp only [Term.ofPure,Premodel.holds_forall _ m,Premodel.holds_exists _ m,
    Premodel.holds_imp _ m,Premodel.holds_conj _ m,Premodel.holds_neg _ m]
  refine rule ?_ ?_ ?_ ?_
  · rintro _ _ ⟨t,rfl,rfl⟩
    obtain ⟨z,_,rfl⟩ := names t
    exact ⟨_,name (rel_e_refl M (act s z)),rfl,rfl⟩
  · rintro _ _ _ ⟨a,rfl,rfl⟩ ⟨b,e,rfl⟩
    rw [C.injective M e]
  · rintro _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,e⟩
    rw [D.injective M e]
  · let z : B.TermName .e := ⟨_,Local.const (f none)⟩
    let a := name (rel_e_refl M z)
    refine ⟨C.toFun M a,⟨D.toFun M a,a,rfl,rfl⟩,?_⟩
    rintro ⟨_,b,_,e⟩
    obtain ⟨x,_,rfl⟩ := names b
    have bad : name (rel_e_refl M (act s x)) = a := C.injective M e
    have p := (rel_e_iff _ _).mp (name_eq.mp bad)
    exact Sentence.Point.Full.absurd p fun i eq =>
        (Option.some_ne_none (x.val i)) (f.injective eq)

end Classicism.TwoStack.Ground

namespace Classicism.TwoStack
open Meta Sorts Sorts.World CategoryTheory Cardinal

theorem code_infinite : (ℵ₀ : Cardinal.{0}) ≤ #Code := by
  have c : #Height ≤ #Code :=
    mk_le_of_injective (f := fun b : Height => tables.write (fun _ => Tests.absurd omegaOne) b)
      (fun _ _ e => congrArg Sigma.fst e)
  refine le_trans ?_ c
  rw [mk_toType,card_ord]
  exact aleph0_lt_aleph_one.le.trans (Order.le_succ _)

/-- Section 12 at arbitrary types, in the very same action model. -/
theorem necessary_infinity (Sig : Signature) (R : model.Site) (σ : Meta.Ty) :
    (Ground.action Sig R).HoldsSentence
      (Term.box (Term.ofPure (P.AxiomOfInfinity.quoted σ))) := by
  obtain ⟨f⟩ := Cardinal.eq.mp (mk_option.trans (add_one_eq code_infinite))
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp code_size
  rw [Premodel.HoldsSentence,Premodel.holds_box _ (Ground.isModel Sig R)]
  intro M h
  exact (Ground.copy (B := model) j σ).infinity f Sig (𝟙 R ≫ h)

theorem infinity_e (Sig : Signature) (R : model.Site) :
    (Ground.action Sig R).HoldsAx P.NecAxiomOfInfinityE.schemaIn := by
  rintro _ ⟨_,rfl,rfl⟩
  exact necessary_infinity Sig R .e

theorem infinity_t (Sig : Signature) (R : model.Site) :
    (Ground.action Sig R).HoldsAx P.NecAxiomOfInfinityT.schemaIn := by
  rintro _ ⟨_,rfl,rfl⟩
  exact necessary_infinity Sig R .t

end Classicism.TwoStack
