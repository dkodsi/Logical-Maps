import Classicism.Semantics.TwoStack.Realized

/-!
# The logical operations

Quantification over the inner domain is quantification over admissible
names. Each direction uses only one representative at a time.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {M N R : B.Site} {σ : Ty} {Γ : Ctx} {Sig : Signature}

def neg (B : Ground) (a : Tests B.W) := Tests.imp B.W a (Tests.absurd B.W)
def conj (B : Ground) (a b : Tests B.W) := B.neg (Tests.imp B.W a (B.neg b))
def disj (B : Ground) (a b : Tests B.W) := Tests.imp B.W (B.neg a) b

theorem realizes_not : Realized R (Sig := Sig) (Γ := Γ) .not := by
  refine ⟨fun _ => B.neg,?_⟩
  intro M h d g a
  apply tracks_arr.mpr
  intro N k p r
  exact tracks_t.mpr fun U j => U.toPoint.neg_iff (p := (transport j p).val)

theorem realizes_and : Realized R (Sig := Sig) (Γ := Γ) .and := by
  refine ⟨fun _ => B.conj,?_⟩
  intro M h d g a
  apply tracks_arr.mpr
  intro N i p r
  apply tracks_arr.mpr
  intro V j q s
  apply tracks_t.mpr
  intro U k
  let A : Sentence B.W B.Param := (transport k (transport j p)).val
  let C : Sentence B.W B.Param := (transport k q).val
  change U.holds (Sentence.neg (Sentence.imp A (Sentence.neg C))) ↔ U.holds A ∧ U.holds C
  rw [Sentence.Point.neg_iff,U.toPoint.implication,Sentence.Point.neg_iff]
  tauto

theorem realizes_or : Realized R (Sig := Sig) (Γ := Γ) .or := by
  refine ⟨fun _ => B.disj,?_⟩
  intro M h d g a
  apply tracks_arr.mpr
  intro N i p r
  apply tracks_arr.mpr
  intro V j q s
  apply tracks_t.mpr
  intro U k
  let A : Sentence B.W B.Param := (transport k (transport j p)).val
  let C : Sentence B.W B.Param := (transport k q).val
  change U.holds (Sentence.imp (Sentence.neg A) C) ↔ U.holds A ∨ U.holds C
  rw [U.toPoint.implication,Sentence.Point.neg_iff]
  tauto

theorem realizes_eq (σ : Ty) : Realized R (Sig := Sig) (Γ := Γ) (.eq σ) := by
  refine ⟨fun _ => (B.space σ).same,?_⟩
  intro M h d g a
  apply tracks_arr.mpr
  intro N i p r
  apply tracks_arr.mpr
  intro V j q s
  exact tracks_t.mpr fun U k =>
    (name_eq (a := (r.move j).move k) (b := s.move k)).symm

def every (B : Ground) (σ : Ty) (f : B.X σ → Tests B.W) : Tests B.W :=
  Tests.all B.W fun x => Tests.imp B.W ((B.space σ).same x x) (f x)

theorem every_iff (f : B.TermName (σ ⇒ RTy.t)) :
    M.holds (act (B.every σ) f).val ↔
      ∀ x : B.TermName σ, Rel M x x → M.holds (app f x).val := by
  refine (forall_iff (M := M) (σ := σ) (f.property.map fun p x =>
    Tests.imp B.W ((B.space σ).same x x) (p x))).trans ?_
  exact forall_congr' fun x => M.toPoint.implication
    (fun i => (B.space σ).same (x.val i) (x.val i)) (app f x).val

theorem realizes_all (σ : Ty) : Realized R (Sig := Sig) (Γ := Γ) (.all σ) := by
  refine ⟨fun _ => B.every σ,?_⟩
  intro M h d g a
  apply tracks_arr.mpr
  intro N i f r
  apply tracks_t.mpr
  intro U j
  refine (every_iff (M := U) (σ := σ) (transport j f)).trans ?_
  change _ ↔ ∀ y : Dom U σ, trueAt (move (𝟙 U) _ (ap (move j _ (name r)) y))
  simp only [move_id]
  constructor
  · intro t y
    obtain ⟨x,e,rfl⟩ := names y
    exact t x e
  · exact fun t x e => t (name e)

def someTest (B : Ground) (σ : Ty) (f : B.X σ → Tests B.W) : Tests B.W :=
  B.neg (B.every σ (fun x => B.neg (f x)))

theorem realizes_ex (σ : Ty) : Realized R (Sig := Sig) (Γ := Γ) (.ex σ) := by
  refine ⟨fun _ => B.someTest σ,?_⟩
  intro M h d g a
  apply tracks_arr.mpr
  intro N i f r
  apply tracks_t.mpr
  intro U j
  let v : B.TermName (σ ⇒ RTy.t) := transport j f
  let w : B.TermName (σ ⇒ RTy.t) := act (fun p x => B.neg (p x)) v
  change U.holds (Sentence.neg (act (B.every σ) w).val) ↔
    ∃ y : Dom U σ, trueAt (move (𝟙 U) _ (ap (move j _ (name r)) y))
  rw [Sentence.Point.neg_iff,every_iff]
  simp only [move_id]
  constructor
  · intro t
    by_contra no
    exact t fun x e => (U.toPoint.neg_iff (p := (app v x).val)).mpr
      fun yes => no ⟨name e,yes⟩
  · rintro ⟨y,yes⟩ t
    obtain ⟨x,e,rfl⟩ := names y
    exact (U.toPoint.neg_iff (p := (app v x).val)).mp (t x e) yes

theorem realized (R : B.Site) (t : Term Sig Γ σ) : Realized R t :=
  Term.LogicalInduction.all (P := fun {_ _} => @Realized B _ _ Sig R)
    ⟨realizes_var,realizes_const,realizes_app,realizes_lam,realizes_and,
      realizes_or,realizes_not,realizes_all,realizes_ex,realizes_eq,realizes_delta⟩ t

theorem isModel (Sig : Signature) (R : B.Site) : (action Sig R).IsModel := by
  intro Γ σ M h t g
  obtain ⟨F,p⟩ := realized R t
  obtain ⟨d,e⟩ := fits_exists g
  obtain ⟨u,v⟩ := p h d g e
  exact ⟨name u,v⟩

end Classicism.TwoStack.Ground
