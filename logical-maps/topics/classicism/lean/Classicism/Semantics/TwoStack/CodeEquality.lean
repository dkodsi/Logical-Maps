import Classicism.Semantics.TwoStack.TowersDefined

/-!
# Equality of the fields of two individual codes

At the individual type, equality at the point and modal equality agree.
An admitted predicate on individuals therefore gives a definable set
of auxiliary codes. Applying this to a proposed transversal contradicts
the tower theorem.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {M : B.Site} {X : Type} [LinearOrder X]

theorem rel_e_iff (x y : B.TermName .e) :
    Rel M x y ↔ M.toPoint.Eqv x.val y.val := by
  refine ⟨M.toPoint.dropBox (p := fun i => Tests.equal B.W (x.val i) (y.val i)),?_⟩
  exact fun h => M.toPoint.replace (x := x.val) (y := y.val)
    (fun i u => (B.space .e).same (x.val i) u) h (rel_e_refl M x)

noncomputable def individuals (M : B.Site) : Elem M B.E ≃ Dom M .e where
  toFun := Quotient.lift (fun x => name (rel_e_refl M x))
    (fun x y e => name_eq.mpr ((rel_e_iff x y).mpr e))
  invFun := Quotient.lift (fun x => M.el x.val)
    (fun x y e => el_eq.mpr ((rel_e_iff x.val y.val).mp e))
  left_inv x := Quotient.inductionOn x fun _ => rfl
  right_inv x := Quotient.inductionOn x fun _ => rfl

theorem field_of_predicate (F : Dom M (Ty.e ⇒ RTy.t)) :
    ∃ A : Sorts.World.Family B.sorts B.W B.E, ∀ z,
      z ∈ M.field A ↔ trueAt (ap F (individuals M z)) := by
  obtain ⟨f,_,rfl⟩ := names F
  exact ⟨f,fun z => Quotient.inductionOn z fun _ => Iff.rfl⟩

variable (C : Codes B.W X B.E)
noncomputable def equalityTest (x y : B.E) : Tests B.W :=
  Tests.all B.W fun z => B.iffTest (C.entry x z) (C.entry y z)

theorem equal_fields (c : Covers B.sorts X) (x y : B.TermName .e) :
    M.holds (fun i => equalityTest C (x.val i) (y.val i)) ↔
      C.coded M (M.el x) = C.coded M (M.el y) := by
  let T := fun t : B.E × B.E => fun z => B.iffTest (C.entry t.1 z) (C.entry t.2 z)
  refine (c.all M ((x.property.pair y.property).map T)).trans ?_
  rw [Set.ext_iff,(M.el_onto X).forall]
  refine forall_congr' fun z => ?_
  let p : Sentence B.W B.Param := fun i => C.entry (x.val i) (z.val i)
  let q : Sentence B.W B.Param := fun i => C.entry (y.val i) (z.val i)
  open Sentence in
    change M.holds (Sentence.neg (Sentence.imp (Sentence.imp p q) (Sentence.neg (Sentence.imp q p)))) ↔
      (M.holds p ↔ M.holds q)
  rw [Sentence.Point.neg_iff,M.toPoint.implication,Sentence.Point.neg_iff,
    M.toPoint.implication p q,M.toPoint.implication q p]
  tauto

theorem code_relation (c : Covers B.sorts X) (M : B.Site) :
    ∃ U : Dom M (Binary .e .e), ∀ x y,
      related U x y ↔ C.coded M ((individuals M).symm x) = C.coded M ((individuals M).symm y) := by
  let v : B.TermName (Binary .e .e) := ⟨_,Local.const (equalityTest C)⟩
  have h : Rel M v v := by
    apply rel_arr.mpr
    intro N g x x' b
    apply rel_arr.mpr
    intro T j y y' d
    apply rel_t.mpr
    intro L k
    have e := el_eq (M := L) (x := transport k (transport j x)) (x' := transport k (transport j x'))
      |>.mpr ((rel_e_iff _ _).mp ((b.move j).move k))
    have r := el_eq (M := L) (x := transport k y) (x' := transport k y')
      |>.mpr ((rel_e_iff _ _).mp (d.move k))
    exact (equal_fields C c _ _).trans ((iff_of_eq (congrArg₂
      (fun u w => C.coded L u = C.coded L w) e r)).trans (equal_fields C c _ _).symm)
  refine ⟨name h,fun x y => ?_⟩
  obtain ⟨x,_,rfl⟩ := names x
  obtain ⟨y,_,rfl⟩ := names y
  exact equal_fields C c x y


include C in
theorem code_obstruction (D : Setup B) (c : Covers B.sorts X)
    (p : Covers B.sorts (X → Tests B.W)) (x : X) (thin : Thin B.W X) (M : B.Site) :
    Obstruction M .e := by
  obtain ⟨U,h⟩ := code_relation C c M
  refine ⟨U,⟨fun z => (h z z).mpr rfl,fun {a b} e => (h b a).mpr ((h a b).mp e).symm,
    fun {a b z} e f => (h a z).mpr (((h a b).mp e).trans ((h b z).mp f))⟩,?_⟩
  intro F chosen
  obtain ⟨A,t⟩ := field_of_predicate F
  apply C.omission M c (covers B .e) p D.indices D.bits D.list x thin A
  intro (z : Elem M B.E)
  obtain ⟨u,e,k,g⟩ := chosen (individuals M z)
  obtain ⟨a,rfl⟩ := (individuals M).surjective u
  have rel (b : Elem M B.E) :
      related U (individuals M z) (individuals M b) ↔ C.coded M z = C.coded M b := by
    rw [h,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact ⟨a,(t a).mpr k,((rel a).mp e).symm,fun b hb eq =>
    (individuals M).injective (g _ ⟨(rel b).mpr eq.symm,(t b).mp hb⟩)⟩

end Classicism.TwoStack.Ground
