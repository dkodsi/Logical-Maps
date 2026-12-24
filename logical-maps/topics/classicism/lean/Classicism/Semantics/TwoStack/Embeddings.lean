import Classicism.Semantics.TwoStack.TokenSets

/-!
# The same codes at every type

The cardinal input is just a ground injection of the code set into
sets of token indices. All the maps are uniform in the world, including
on entirely new names available at a successor.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {M : B.Site} {σ : Ty} {ρ : RTy}

theorem rel_e_refl (M : B.Site) (x : B.TermName .e) : Rel M x x := by
  apply (box_iff M (fun i => Tests.equal B.W (x.val i) (x.val i))).mpr
  exact fun N h => N.toPoint.eq_refl (x.val ∘ h.pull)

theorem rel_e_map (f : B.E → B.X σ) {x y : B.TermName .e} (e : Rel M x y)
    (good : Rel M (σ := σ) (act f x) (act f x)) :
    Rel M (σ := σ) (act f x) (act f y) := by
  have a := M.toPoint.dropBox (p := fun i => Tests.equal B.W (x.val i) (y.val i)) e
  exact M.toPoint.replace (x := x.val) (y := y.val)
    (fun i u => (B.space σ).same (f (x.val i)) (f u)) a good

structure Copy (B : Ground) (σ : Ty) where
  put : B.E → B.X σ
  exactRel : ∀ (M : B.Site) (x y : B.TermName .e),
    Rel M (σ := σ) (act put x) (act put y) ↔ Rel M x y

def copyT (j : B.E ↪ Set B.W.O) : B.Copy .t where
  put x := tokenSet B.W (j x)
  exactRel M x y := by
    refine ⟨fun h => ?_, fun h => rel_e_map _ h (rel_t.mpr fun _ _ => .rfl)⟩
    apply (box_iff M (fun i => Tests.equal B.W (x.val i) (y.val i))).mpr
    intro N k
    let A : Sentence B.W B.Param := fun i =>
      B.iffTest (tokenSet B.W (j (x.val i))) (tokenSet B.W (j (y.val i)))
    let E : Sentence B.W B.Param := fun i => Tests.equal B.W (x.val i) (y.val i)
    apply (N.toPoint.implication (Sentence.box (A ∘ k.pull)) (E ∘ k.pull)).mp _ (h.move k)
    exact N.toPoint.valid ⟨Tests.ident,by simp [Tests.ident,Prog.standard],
      fun _ => Tests.box_equal fun r => j.injective (tokenSet_injective (B := B) r)⟩

def Copy.arrow (C : B.Copy ρ) (σ : Ty) : B.Copy (σ ⇒ ρ) where
  put x _ := C.put x
  exactRel M x y := by
    constructor
    · intro e
      apply (C.exactRel M x y).mp
      exact rel_app e ((laws B σ).default M)
    · intro e
      apply rel_arr.mpr
      intro N h _ _ _
      exact ((C.exactRel M x y).mpr e).move h

noncomputable def copy (j : B.E ↪ Set B.W.O) : ∀ σ : Ty, B.Copy σ :=
  @Ty.rec (B.Copy) (fun ρ => B.Copy ρ)
    ⟨id,fun _ _ _ => Iff.rfl⟩ (fun _ a => a) (fun _ => ⟨id,fun _ _ _ => Iff.rfl⟩)
    (copyT j) (fun σ _ _ a => a.arrow σ)

noncomputable def Copy.toFun (C : B.Copy σ) (M : B.Site) : Dom M .e → Dom M σ :=
  Quotient.map (fun x : Good M .e =>
    (⟨act C.put x.val,(C.exactRel _ _ _).mpr x.property⟩ : Good M σ))
    (fun x y => (C.exactRel M x.val y.val).mpr)

theorem Copy.injective (C : B.Copy σ) (M : B.Site) : Function.Injective (C.toFun M) := by
  intro x y
  obtain ⟨x,u,rfl⟩ := names x
  obtain ⟨y,v,rfl⟩ := names y
  exact fun e => name_eq.mpr ((C.exactRel M x y).mp
    ((name_eq (a := (C.exactRel _ _ _).mpr u) (b := (C.exactRel _ _ _).mpr v)).mp e))

theorem Copy.natural (C : B.Copy σ) {N : B.Site} (h : M ⟶ N) (x : Dom M .e) :
    move h σ (C.toFun M x) = C.toFun N (move h .e x) := by
  obtain ⟨x,u,rfl⟩ := names x
  rfl

end Classicism.TwoStack.Ground
