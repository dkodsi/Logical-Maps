import Classicism.Semantics.TwoStack.Coded

namespace Classicism.TwoStack.Sorts.World.Defined
variable {G : Sorts} {W : Indices} {X P : Type} {M : G.World W}

theorem member (M : G.World W) (f : Family G W X) (x : P → X) :
    M.Defined (fun p : Name G W P => M.el (act x p) ∈ M.field f) :=
  ⟨⟨_,f.property.map fun h => h ∘ x⟩,fun _ => .rfl⟩

theorem member_var (M : G.World W) (f : P → X → Tests W) (x : P → X) :
    M.Defined (fun p : Name G W P => M.el (act x p) ∈ M.field (act f p)) :=
  test M (fun s => f s (x s))

theorem lt [LinearOrder X] (M : G.World W) (x y : P → X) :
    M.Defined (fun p : Name G W P => M.before (M.el (act x p)) (M.el (act y p))) :=
  test M (fun s => Tests.check W (x s < y s))

theorem eq (M : G.World W) (x y : P → X) :
    M.Defined (fun p : Name G W P => M.el (act x p) = M.el (act y p)) :=
  (test M (fun s => Tests.check W (x s = y s))).iff fun p => (el_eq (M := M) (x := act x p) (x' := act y p)).symm

theorem eq_fixed (M : G.World W) (x : Elem M X) :
    M.Defined (fun p : Name G W X => M.el p = x) := by
  obtain ⟨x,rfl⟩ := M.el_onto X x
  exact ⟨⟨_,x.property.map fun z y => Tests.equal W y z⟩,fun _ => el_eq.symm⟩

end Classicism.TwoStack.Sorts.World.Defined

namespace Classicism.TwoStack.Codes
open Sorts Sorts.World
variable {W : Indices} {G : Sorts} {X E : Type} [LinearOrder X]
variable (C : Codes W X E) (M : G.World W)

theorem common (c : Covers G X) (A B : Family G W X) :
    (C.system M).definable ((C.system M).Common (M.field A) (M.field B)) := by
  apply C.define
  have e : M.Defined (fun x : Name G W X =>
      ∀ y, (y ∈ M.field A ∧ M.before y (M.el x)) ↔
        (y ∈ M.field B ∧ M.before y (M.el x))) := by
    apply Defined.all_el c
    exact ((Defined.member M A Prod.snd).and (Defined.lt M Prod.snd Prod.fst)).equiv
      ((Defined.member M B Prod.snd).and (Defined.lt M Prod.snd Prod.fst))
  exact ((Defined.member M A id).and ((Defined.member M B id).and
    (e.iff fun _ => Set.ext_iff.symm)))

theorem laws (c : Covers G X) (w : Covers G W.O) (bits : Covers G Bool)
    (L : Catalogue W) (d : X) (thin : Thin W X) : (C.system M).Laws where
  inter := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact C.define M ((Defined.member M f id).and (Defined.member M g id))
  diff := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact C.define M ((Defined.member M f id).and (Defined.member M g id).neg)
  insert := by
    rintro _ ⟨f,rfl⟩ x
    exact C.define M ((Defined.eq_fixed M x).or (Defined.member M f id))
  common := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact C.common M c f g
  bounded := by
    rintro _ ⟨f,rfl⟩ h
    exact bound L w d thin f h bits
  code := by
    rintro _ ⟨f,rfl⟩ b h
    exact C.encode M f b h

end Classicism.TwoStack.Codes
