import Classicism.Semantics.TwoStack.Bounded
import Classicism.Semantics.TwoStack.Tower

namespace Classicism.TwoStack
open Sorts Sorts.World Sentence

/-- Ground codes have a length and a test table below that length. -/
structure Codes (W : Indices) (X E : Type) [LinearOrder X] where
  length : E → X
  read : E → X → Tests W
  write : (X → Tests W) → X → E
  size : ∀ A b, length (write A b) = b
  eval : ∀ A b x, x < b → read (write A b) x = A x

namespace Codes
variable {W : Indices} {G : Sorts} {X E : Type} [LinearOrder X]
variable (C : Codes W X E) (M : G.World W)

def entry (z : E) (x : X) :=
  both W (Tests.check W (x < C.length z)) (C.read z x)

def coded (z : Elem M E) : Set (Elem M X) :=
  {x | M.link (fun _ => C.entry) z x}

theorem coded_iff (z : Name G W E) (x : Name G W X) :
    M.el x ∈ C.coded M (M.el z) ↔
      M.toPoint.Full (fun i => x.val i < C.length (z.val i)) ∧
        M.holds (fun i => C.read (z.val i) (x.val i)) :=
  M.both_iff _ _

theorem bounded (z : Elem M E) (x : Elem M X) (e : x ∈ C.coded M z) :
    M.before x (M.eltMap C.length z) := by
  obtain ⟨x,rfl⟩ := M.el_onto X x
  obtain ⟨z,rfl⟩ := M.el_onto E z
  exact ((C.coded_iff M z x).mp e).1

def system : Coding where
  Obj := Elem M X
  Code := Elem M E
  lt := M.before
  irrefl := before_irrefl
  trans := before_trans
  field := C.coded M
  length := M.eltMap C.length
  bound := C.bounded M
  definable S := ∃ f : Family G W X, M.field f = S

theorem encode (A : Family G W X) (b : Elem M X)
    (h : ∀ x ∈ M.field A, M.before x b) : ∃ z, C.coded M z = M.field A := by
  obtain ⟨b,rfl⟩ := M.el_onto X b
  let z : Name G W E := ⟨_,(A.property.pair b.property).map fun t => C.write t.1 t.2⟩
  refine ⟨M.el z,Set.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := M.el_onto X x
  rw [C.coded_iff]
  have s : ∀ i, C.length (z.val i) = b.val i := fun _ => C.size _ _
  have k (a : M.toPoint.Full (fun i => x.val i < b.val i)) :
      M.toPoint.Eqv (fun i => C.read (z.val i) (x.val i)) (fun i => A.val i (x.val i)) :=
    a.mono fun _ e => C.eval _ _ _ e
  constructor
  · rintro ⟨u,r⟩
    have a := k (u.mono fun i e => s i ▸ e)
    exact M.toPoint.replace (fun _ t => t) a r
  · intro e
    have a := before_iff.mp (h _ e)
    have k' := (Point.Full.mono (k a) fun _ f => f.symm)
    exact ⟨a.mono fun i t => (s i).symm ▸ t,M.toPoint.replace (fun _ t => t) k' e⟩

theorem define {S : Set (Elem M X)} (e : M.Defined (fun x => M.el x ∈ S)) :
    (C.system M).definable S := by
  obtain ⟨f,u⟩ := e
  refine ⟨f,Set.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := M.el_onto X x
  exact u x

end Codes
end Classicism.TwoStack
