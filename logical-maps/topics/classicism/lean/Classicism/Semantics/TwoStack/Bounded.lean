import Classicism.Semantics.TwoStack.Definable

/-!
# A bound on every definable chain

Copy one coordinate of a chain member into a parameter with constant
other coordinate. A program listing recovers the member. At the constant
coordinate the listing has a strict bound independent of the member.
-/
namespace Classicism.TwoStack.Sorts.World
open Sentence
variable {G : Sorts} {W : Indices} {X : Type} [LinearOrder X] {M : G.World W}

def Thin (W : Indices) (X : Type) [LT X] : Prop :=
  ∀ f : W.O → X, ∃ b, ∀ a, f a < b

def IsChain (M : G.World W) (S : Set (Elem M X)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → M.before x y ∨ M.before y x

private theorem pinned {S : Set (Elem M X)} (h : M.IsChain S)
    {p : Bit G W} (m : M.toPoint.Middle p.val)
    {x y : Name G W X} (a : M.el x ∈ S) (b : M.el y ∈ S)
    (e : M.toPoint.AtBit p.val (fun i => x.val i = y.val i)) : M.el x = M.el y := by
  by_contra n
  rcases h _ a _ b n with l|l
  · exact (e.and ((before_iff.mp l).atBit _)).absurd m fun _ r => (ne_of_lt r.2) r.1
  · exact (e.and ((before_iff.mp l).atBit _)).absurd m fun _ r => (ne_of_gt r.2) r.1

private theorem bound_side (L : Catalogue W) (c : Covers G W.O) (d : X)
    (thin : Thin W X) (A : Family G W X) (h : M.IsChain (M.field A))
    {p : Bit G W} (m : M.toPoint.Middle p.val) :
    ∃ b : Name G W X, ∀ y : Name G W X, M.el y ∈ M.field A →
      M.toPoint.AtBit (fun i => !(p.val i)) (fun i => y.val i < b.val i) := by
  classical
  let T (f : X → Tests W) (b : Bool) (z u : X) :=
    both W (f u) (Tests.check W (b = true → u = z))
  choose bound ub using thin
  let δ := fun r : (X → Tests W) × Bool => bound (L.pick d (T r.1 r.2 d))
  refine ⟨⟨_,(A.property.pair p.property).map δ⟩,?_⟩
  intro y hy
  let Z (t : Bool × X) := if t.1 then t.2 else d
  let z : Name G W X := ⟨_,(p.property.pair y.property).map Z⟩
  let F := fun i => T (A.val i) (p.val i) (z.val i)
  have l : Local F := ((A.property.pair p.property).pair z.property).map
    (fun r => T r.1.1 r.1.2 r.2)
  have yz : M.toPoint.AtBit p.val (fun i => y.val i = z.val i) :=
    Point.Full.of_all _ fun i e => by simp [z,Z,e]
  have good : M.holds (fun i => F i (y.val i)) := (M.both_iff _ _).mpr ⟨hy,yz⟩
  obtain ⟨a,k⟩ := L.some_index c M d l y good
  let x : Name G W X := ⟨_,(l.pair a.property).map fun t => L.pick d t.1 t.2⟩
  have k' : M.el x ∈ M.field A ∧ M.toPoint.AtBit p.val (fun i => x.val i = z.val i) :=
    (M.both_iff _ _).mp k
  have e := pinned h m hy k'.1 ((yz.and k'.2).mono fun _ r => r.1.trans r.2.symm)
  refine Point.Full.mono (el_eq.mp e) fun i xy v => ?_
  change y.val i < bound (L.pick d (T (A.val i) (p.val i) d))
  rw [xy]
  change L.pick d (T (A.val i) (p.val i) (z.val i)) (a.val i) < _
  have zd : z.val i = d := by simp [z,Z,show p.val i = false by simpa using v]
  rw [zd]
  exact ub _ _

theorem bound (L : Catalogue W) (c : Covers G W.O) (d : X)
    (thin : Thin W X) (A : Family G W X) (h : M.IsChain (M.field A))
    (bits : Covers G Bool) : ∃ b, ∀ y ∈ M.field A, M.before y b := by
  obtain ⟨p,m,_⟩ := distinguished bits M
  obtain ⟨a,ha⟩ := bound_side L c d thin A h m
  obtain ⟨b,hb⟩ := bound_side (p := act Bool.not p) L c d thin A h m.flip
  let z : Name G W X := ⟨_,(a.property.pair b.property).map fun t => max t.1 t.2⟩
  refine ⟨M.el z,?_⟩
  intro y e
  obtain ⟨y,rfl⟩ := M.el_onto X y
  have u := ha y e
  have v := hb y e
  exact (Point.Full.and u v).mono fun i k => by
    change y.val i < max (a.val i) (b.val i)
    cases r : p.val i
    · exact lt_of_lt_of_le (k.1 (by simp [r])) (le_max_left _ _)
    · exact lt_of_lt_of_le (k.2 (by simp [act,r])) (le_max_right _ _)

end Classicism.TwoStack.Sorts.World
