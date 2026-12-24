import Classicism.Semantics.TwoStack.Proposals

/-!
# Ground sorts at a world

The auxiliary quotient uses ordinary ground equality. Every ground
operation respects it, with parameters at the current world. This is
separate from the modal quotient at the types of Classicism.
-/
namespace Classicism.TwoStack.Sorts.World
open Sentence
variable {G : Sorts} {W : Indices} {X Y : Type}
variable {M : G.World W} {x x' : Name G W X} {y y' : Name G W Y}

def same (M : G.World W) (X : Type) : Setoid (Name G W X) where
  r x y := M.toPoint.Eqv x.val y.val
  iseqv := ⟨fun x => M.toPoint.eq_refl x.val,
    fun {_ _} h => Point.Full.mono h fun _ e => e.symm,
    fun {_ _ _} h k => (Point.Full.and h k).mono fun _ e => e.1.trans e.2⟩

abbrev Elem (M : G.World W) (X : Type) := Quotient (same M X)

def el (M : G.World W) (x : Name G W X) : Elem M X := Quotient.mk (same M X) x

theorem el_onto (M : G.World W) (X : Type) : Function.Surjective (M.el (X := X)) :=
  fun a => Quotient.inductionOn a fun x => ⟨x,rfl⟩

theorem el_eq : M.el x = M.el x' ↔ M.toPoint.Full (fun i => x.val i = x'.val i) :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

theorem respect (f : G.Env W → X → Y → Tests W)
    (a : M.toPoint.Eqv x.val x'.val) (b : M.toPoint.Eqv y.val y'.val)
    (h : M.holds (fun i => f i (x.val i) (y.val i))) :
    M.holds (fun i => f i (x'.val i) (y'.val i)) :=
  M.toPoint.replace (fun i u => f i (x'.val i) u) b
    (M.toPoint.replace (fun i u => f i u (y.val i)) a h)

def link (M : G.World W) (f : G.Env W → X → Y → Tests W) : Elem M X → Elem M Y → Prop :=
  Quotient.lift₂ (fun x y => M.holds (fun i => f i (x.val i) (y.val i)))
    fun x y x' y' a b => propext
      ⟨respect (x := x) (y := y) (x' := x') (y' := y') f a b,
       respect (x := x') (y := y') (x' := x) (y' := y) f
         ((same M X).symm a) ((same M Y).symm b)⟩

abbrev Family (G : Sorts) (W : Indices) (X : Type) := Name G W (X → Tests W)

def field (M : G.World W) (f : Family G W X) : Set (Elem M X) :=
  {a | M.link (fun i (_ : Unit) => f.val i) (M.el ⟨_,Local.const ()⟩) a}

def eltMap (M : G.World W) (f : X → Y) : Elem M X → Elem M Y :=
  Quotient.map (act f) fun _ _ h => Point.Full.mono h fun _ e => congrArg f e

def before (M : G.World W) [LT X] (x y : Elem M X) :=
  M.link (fun _ a b => Tests.check W (a < b)) x y

theorem before_iff [LT X] : M.before (M.el x) (M.el x') ↔
    M.toPoint.Full (fun i => x.val i < x'.val i) := Iff.rfl

theorem before_irrefl [LinearOrder X] (x : Elem M X) : ¬ M.before x x := by
  obtain ⟨x,rfl⟩ := M.el_onto X x
  exact fun h => (before_iff.mp h).absurd fun _ => lt_irrefl _

theorem before_trans [LinearOrder X] {a b d : Elem M X} (e : M.before a b)
    (f : M.before b d) : M.before a d := by
  obtain ⟨a,rfl⟩ := M.el_onto X a
  obtain ⟨b,rfl⟩ := M.el_onto X b
  obtain ⟨d,rfl⟩ := M.el_onto X d
  exact ((before_iff.mp e).and (before_iff.mp f)).mono fun _ h => lt_trans h.1 h.2

end Classicism.TwoStack.Sorts.World
