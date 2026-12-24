import Classicism.Semantics.TwoStack.Elements

/-!
# Closure under auxiliary definitions

A free parameter is a tuple of ground names. Quantification appends one
more name to the tuple. Quantifying over the definable fields requires
only the ground sort of test-valued functions.
-/
namespace Classicism.TwoStack.Sorts.World
open Sentence
variable {G : Sorts} {W : Indices} {M : G.World W}
variable {X Y Z : Type}

def zip (x : Name G W X) (y : Name G W Y) : Name G W (X × Y) :=
  ⟨_,x.property.pair y.property⟩

def Defined (M : G.World W) (P : Name G W X → Prop) :=
  ∃ f : Family G W X, ∀ x, M.holds (fun i => f.val i (x.val i)) ↔ P x

namespace Defined
variable {P Q : Name G W X → Prop}

theorem iff (h : M.Defined P) (e : ∀ x, P x ↔ Q x) : M.Defined Q := by
  obtain ⟨f,k⟩ := h
  exact ⟨f,fun x => (k x).trans (e x)⟩

theorem test (M : G.World W) (f : X → Tests W) :
    M.Defined (fun x => M.holds (fun i => f (x.val i))) :=
  ⟨⟨_,Local.const f⟩,fun _ => .rfl⟩

theorem pull (h : M.Defined P) (u : Y → X) : M.Defined (fun y => P (act u y)) := by
  obtain ⟨f,e⟩ := h
  exact ⟨⟨_,f.property.map fun t => t ∘ u⟩,fun y => e (act u y)⟩

theorem and (h : M.Defined P) (k : M.Defined Q) : M.Defined (fun x => P x ∧ Q x) := by
  obtain ⟨f,e⟩ := h
  obtain ⟨g,d⟩ := k
  exact ⟨⟨_,(f.property.pair g.property).map fun t x => both W (t.1 x) (t.2 x)⟩,
    fun x => (M.both_iff _ _).trans (and_congr (e x) (d x))⟩

theorem neg (h : M.Defined P) : M.Defined (fun x => ¬P x) := by
  obtain ⟨f,e⟩ := h
  exact ⟨⟨_,f.property.map fun t x => Tests.imp W (t x) (Tests.absurd W)⟩,
    fun x => M.toPoint.neg_iff.trans (not_congr (e x))⟩

theorem imp (h : M.Defined P) (k : M.Defined Q) : M.Defined (fun x => P x → Q x) :=
  (h.and k.neg).neg.iff fun _ => by tauto

theorem or (h : M.Defined P) (k : M.Defined Q) : M.Defined (fun x => P x ∨ Q x) :=
  (h.neg.imp k).iff fun _ => by tauto

theorem equiv (h : M.Defined P) (k : M.Defined Q) : M.Defined (fun x => P x ↔ Q x) :=
  ((h.imp k).and (k.imp h)).iff fun _ => iff_def.symm

theorem all (c : Covers G Y) {F : Name G W X → Name G W Y → Prop}
    (h : M.Defined (fun z : Name G W (X × Y) => F (act Prod.fst z) (act Prod.snd z))) :
    M.Defined (fun x => ∀ y, F x y) := by
  obtain ⟨f,e⟩ := h
  refine ⟨⟨_,f.property.map fun t x => Tests.all W fun y => t (x,y)⟩,fun x => ?_⟩
  refine (c.all M ((f.property.pair x.property).map fun t y => t.1 (t.2,y))).trans
    (forall_congr' fun y => ?_)
  exact e (zip x y)

theorem ex (c : Covers G Y) {F : Name G W X → Name G W Y → Prop}
    (h : M.Defined (fun z : Name G W (X × Y) => F (act Prod.fst z) (act Prod.snd z))) :
    M.Defined (fun x => ∃ y, F x y) :=
  (all c (F := fun x y => ¬F x y) h.neg).neg.iff fun _ => by simp

theorem all_el (c : Covers G Y) {F : Name G W X → Elem M Y → Prop}
    (h : M.Defined (fun z : Name G W (X × Y) => F (act Prod.fst z) (M.el (act Prod.snd z)))) :
    M.Defined (fun x => ∀ y, F x y) :=
  (all c (F := fun x y => F x (M.el y)) h).iff fun _ => (M.el_onto Y).forall.symm

theorem ex_el (c : Covers G Y) {F : Name G W X → Elem M Y → Prop}
    (h : M.Defined (fun z : Name G W (X × Y) => F (act Prod.fst z) (M.el (act Prod.snd z)))) :
    M.Defined (fun x => ∃ y, F x y) :=
  (ex c (F := fun x y => F x (M.el y)) h).iff fun _ => (M.el_onto Y).exists.symm

end Defined
end Classicism.TwoStack.Sorts.World
