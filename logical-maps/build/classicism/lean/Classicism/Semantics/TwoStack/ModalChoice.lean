import Classicism.Semantics.TwoStack.Functional

/-!
# Modalized Relational Choice in the action model

The subrelation test in the actual quotation is an equality with a
binary disjunction. It is checked on every pair of future arguments.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Meta.Term Sorts.World

variable {Sig : Signature} {B : Ground} {R M : B.Site} {σ τ : Meta.Ty}

private abbrev v3 {Γ : Ctx} {a b c d : Meta.Ty} : Term Sig (d :: c :: b :: a :: Γ) a :=
  .var (.succ (.succ (.succ .zero)))

private abbrev serialF (σ τ : Meta.Ty) : Formula Sig [Binary σ τ] :=
  forall' (σ := σ) (exists' (σ := τ) (.app (.app v2 v1) v0))

private abbrev functionalF (σ τ : Meta.Ty) : Formula Sig [Binary σ τ, Binary σ τ] :=
  forall' (σ := σ) (exists' (σ := τ) (Term.conj (.app (.app v2 v1) v0)
    (forall' (σ := τ) (Term.imp (.app (.app v3 v2) v0) (eq' v1 v0)))))

private abbrev joinF (σ τ : Meta.Ty) : Term Sig [Binary σ τ, Binary σ τ] (Binary σ τ) :=
  .lam (.lam (Term.disj (.app (.app v2 v1) v0) (.app (.app v3 v1) v0)))

private theorem serial_iff (i : R ⟶ M) (U : Dom M (Binary σ τ)) :
    (action Sig R).Holds i (serialF σ τ) (.cons U .nil) ↔ Setup.Serial U := by
  have m : (action Sig R).IsModel := isModel Sig R
  simp only [serialF,Premodel.holds_forall _ m,Premodel.holds_exists _ m,
    pair,IEnv.get,Setup.Serial]

private theorem functional_iff (i : R ⟶ M) (S U : Dom M (Binary σ τ)) :
    (action Sig R).Holds i (functionalF σ τ) (.cons S (.cons U .nil)) ↔ Setup.Functional S := by
  have m : (action Sig R).IsModel := isModel Sig R
  simp only [functionalF,Premodel.holds_forall _ m,Premodel.holds_exists _ m,
    Premodel.holds_imp _ m,Premodel.holds_conj _ m,pair,eq_var,IEnv.get,Setup.Functional]

private theorem join_eq (i : R ⟶ M) (S U : Dom M (Binary σ τ))
    (sub : ∀ {N : B.Site} (j : M ⟶ N), Setup.Sub (move j _ S) (move j _ U)) :
    (action Sig R).Holds i (eq' v1 (joinF σ τ)) (.cons S (.cons U .nil)) := by
  rw [Premodel.holds_eq _ (isModel Sig R)]
  funext N j x P k y
  simp only [Premodel.sem,Premodel.apply_Incl,IEnv.get,Premodel.push,IEnv.map]

  let u := ap (ap (move k _ (move j _ U)) (move k _ x)) y
  let s := ap (ap (move k _ (move j _ S)) (move k _ x)) y
  have a (T : Dom M (Binary σ τ)) :
      (action Sig R).Incl _ P (move k _ (move j _ T)) P (𝟙 P) (move k _ x) P (𝟙 P) y =
        (action Sig R).Incl _ P (ap (ap (move k _ (move j _ T)) (move k _ x)) y) := by
    change incl .t P (ap (move (𝟙 P) _
      (ap (move (𝟙 P) _ (move k _ (move j _ T))) (move k _ x))) y) = _
    rw [move_id,move_id]
    rfl
  change incl .t P (ap (move k _ (ap (move j _ U) x)) y) =
    (action Sig R).apply ((action Sig R).apply ((action Sig R).orRead P)
      ((action Sig R).Incl _ P (move k _ (move j _ S)) P (𝟙 P) (move k _ x) P (𝟙 P) y))
      ((action Sig R).Incl _ P (move k _ (move j _ U)) P (𝟙 P) (move k _ x) P (𝟙 P) y)
  rw [move_ap,a,a,Premodel.apply_Incl,Premodel.apply_Incl]
  change incl .t P u = incl .t P (move (𝟙 P) _ s) ∪ incl .t P u
  rw [move_id]
  apply (Set.union_eq_self_of_subset_left _).symm
  rintro ⟨L,h⟩
  change trueAt (move h _ s) → trueAt (move h _ u)
  unfold s u
  simp only [move_ap,← move_comp]
  exact sub ((j ≫ k) ≫ h) _ _

/-- The same selected *name* works after every change of world. -/
theorem modal_instance (Sig : Signature) (R : B.Site) (D : Setup B)
    (σ τ : Meta.Ty) [LinearOrder (B.X σ)]
    (rank : ∀ A : B.X σ → Tests B.W, Ranked B.W (· < ·) A) :
    (action Sig R).HoldsSentence (Term.ofPure (P.NecModalizedRelationalChoice.quoted σ τ)) := by
  let A := action Sig R
  have m : A.IsModel := isModel Sig R
  change A.Holds (𝟙 R) (Term.box (forall' (σ := Binary σ τ)
    (Term.imp (Term.box (serialF σ τ)) (exists' (σ := Binary σ τ)
      (Term.conj (Term.box (functionalF σ τ)) (eq' v1 (joinF σ τ))))))) .nil
  rw [A.holds_box m]
  intro M i
  rw [A.holds_forall m]
  intro U
  obtain ⟨u,h,rfl⟩ := names (M := M) (σ := Binary σ τ) U
  rw [A.holds_imp m,A.holds_box m,A.holds_exists m]
  intro serial
  refine ⟨name (D.admissible M u),?_⟩
  rw [A.holds_conj m,A.holds_box m]
  constructor
  · intro N k
    apply (functional_iff (Sig := Sig) ((𝟙 R ≫ i) ≫ k)
      (name (D.admissible N (transport k u))) (name (h.move k))).mpr
    exact D.chooses rank (h.move k)
      ((serial_iff (Sig := Sig) ((𝟙 R ≫ i) ≫ k) (name (h.move k))).mp (serial k))
  · exact join_eq (𝟙 R ≫ i) (name (D.admissible M u)) (name h)
      (fun k => D.contained (h.move k))

theorem modal_choice (Sig : Signature) (R : B.Site) (D : Setup B)
    (ranks : ∀ σ : Meta.Ty, ∃ _ : LinearOrder (B.X σ),
      ∀ A : B.X σ → Tests B.W, Nonempty (Ranked B.W (· < ·) A)) :
    (action Sig R).HoldsAx P.NecModalizedRelationalChoice.schemaIn := by
  rintro _ ⟨_, ⟨σ,τ,_,_,rfl⟩,rfl⟩
  obtain ⟨inst,rank⟩ := ranks σ
  exact modal_instance Sig R D σ τ fun A => Classical.choice (rank A)

end Classicism.TwoStack.Ground
