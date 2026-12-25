import Classicism.Semantics.TwoStack.Spaces

/-!
# Admissibility by a partial equivalence relation

At an arrow type we can reason directly with all accessible arguments.
The only substitution lemma needed here concerns ordinary ground equality.
-/
namespace Classicism.TwoStack
open Meta CategoryTheory Sorts Sorts.World Sentence

namespace Sentence.Point
variable {W : Indices} {I X : Type} (M : Point W I) {x y : I → X}

theorem eq_refl (x : I → X) : M.holds (fun i => Tests.equal W (x i) (x i)) :=
  M.valid ⟨Tests.ident,by simp [Tests.ident,Prog.standard],fun i => Tests.refl _⟩

theorem replace (F : I → X → Tests W) (e : M.holds (fun i => Tests.equal W (x i) (y i)))
    (a : M.holds (fun i => F i (x i))) : M.holds (fun i => F i (y i)) := by
  have h : M.holds (imp (fun i => Tests.equal W (x i) (y i))
      (imp (fun i => F i (x i)) (fun i => F i (y i)))) :=
    M.valid ⟨Tests.replaceEq, by simp [Tests.replaceEq,Prog.standard],
      fun i => Tests.subst_eq (F i) (x i) (y i)⟩
  exact (M.implication _ _).mp ((M.implication _ _).mp h e) a

end Sentence.Point

namespace Ground
variable {B : Ground} {M : B.Site} {σ : Ty} {ρ : RTy}

theorem rel_t {p q : B.TermName .t} : Rel M p q ↔
    ∀ (N : B.Site) (h : M ⟶ N), (N.holds (transport h p).val ↔ N.holds (transport h q).val) := by
  change M.holds (box (fun i => B.iffTest (p.val i) (q.val i))) ↔ _
  rw [box_iff]
  refine forall_congr' fun N => forall_congr' fun h => ?_
  let a := (transport h p).val
  let b := (transport h q).val
  change N.holds (neg (imp (imp a b) (neg (imp b a)))) ↔ _
  rw [Point.neg_iff,N.toPoint.implication,Point.neg_iff,
    N.toPoint.implication a b,N.toPoint.implication b a]
  change (¬((N.holds a → N.holds b) → ¬(N.holds b → N.holds a))) ↔ (N.holds a ↔ N.holds b)
  tauto

structure Laws (B : Ground) (σ : Ty) : Prop where
  sym : ∀ {M : B.Site} {x y : B.TermName σ}, Rel M x y → Rel M y x
  trans : ∀ {M : B.Site} {x y z : B.TermName σ}, Rel M x y → Rel M y z → Rel M x z
  default : ∀ M : B.Site, Rel M (σ := σ)
    ⟨_,Local.const (B.space σ).zero⟩ ⟨_,Local.const (B.space σ).zero⟩

theorem ind_laws (e : B.space σ = B.ind) : Laws B σ := by
  have law : ∀ (X : Type) (M : B.Site) (x y z : B.Param → X),
      let E := fun a b : B.Param → X => M.holds (box (fun i => Tests.equal B.W (a i) (b i)))
      (E x y → E y x) ∧ (E x y → E y z → E x z) ∧ E x x := by
    intro X M x y z
    dsimp only
    simp only [box_iff]
    refine ⟨fun e N h => ?_,fun a b N h => ?_,fun N h => N.toPoint.eq_refl _⟩
    · exact N.toPoint.replace (fun i w => Tests.equal B.W w (x (h.pull i)))
        (x := x ∘ h.pull) (y := y ∘ h.pull) (e N h) (N.toPoint.eq_refl _)
    · exact N.toPoint.replace (fun i w => Tests.equal B.W (x (h.pull i)) w)
        (x := y ∘ h.pull) (y := z ∘ h.pull) (b N h) (a N h)
  constructor <;> simp only [Rel, TermName, X] <;> rw [e]
  · intro M x y
    exact (law _ M x.val y.val x.val).1
  · intro M x y z
    exact (law _ M x.val y.val z.val).2.1
  · intro M
    exact (law _ M (fun _ => B.first) (fun _ => B.first) (fun _ => B.first)).2.2

theorem arrow_laws (a : Laws B σ) (b : Laws B ρ) : Laws B (σ ⇒ ρ) where
  sym e := rel_arr.mpr fun N h x y r => b.sym (rel_arr.mp e N h y x (a.sym r))
  trans e d := rel_arr.mpr fun N h x y r =>
    b.trans (rel_arr.mp e N h x y r) (rel_arr.mp d N h y y (a.trans (a.sym r) r))
  default _ := rel_arr.mpr fun N _ _ _ _ => b.default N

theorem laws (B : Ground) (σ : Ty) : Laws B σ :=
  @Ty.rec (Laws B) (fun ρ => Laws B ρ)
    (ind_laws rfl) (fun _ a => a) (fun _ => ind_laws rfl)
    ⟨fun e => rel_t.mpr fun N h => (rel_t.mp e N h).symm,
     fun e d => rel_t.mpr fun N h => (rel_t.mp e N h).trans (rel_t.mp d N h),
     fun _ => rel_t.mpr fun _ _ => .rfl⟩
    (fun _ _ => arrow_laws) σ

end Ground
end Classicism.TwoStack
