import Classicism.Semantics.TwoStack.Least

/-!
# The ground list

Index all programs, including nonstandard programs. At each index use a
witness realized by that program when possible. This same construction
will also bound chains in the negative argument.
-/
namespace Classicism.TwoStack

structure Catalogue (W : Indices) where
  read : W.O → Prog W.O
  onto : Function.Surjective read

namespace Catalogue
open Sorts Sorts.World
variable {W : Indices} {G : Sorts} {X : Type} (L : Catalogue W)

noncomputable def pick (d : X) (f : X → Tests W) (i : W.O) : X := by
  classical
  exact if e : ∃ x, Realizes W (L.read i) (f x) then Classical.choose e else d

theorem realizes_pick (d : X) (f : X → Tests W) (i : W.O) (x : X)
    (e : Realizes W (L.read i) (f x)) : Realizes W (L.read i) (f (L.pick d f i)) := by
  unfold pick
  rw [dif_pos (show ∃ x, Realizes W (L.read i) (f x) from ⟨x,e⟩)]
  exact Classical.choose_spec (show ∃ x, Realizes W (L.read i) (f x) from ⟨x,e⟩)

private def useList {O : Type} : Prog O := .lam (.lam (.app (.var 0) (.var 1)))

theorem listing (d : X) (f : X → Tests W) (x : X) :
    Realizes W useList (Tests.imp W (f x) (Tests.imp W
      (Tests.all W fun i => Tests.imp W (f (L.pick d f i)) (Tests.absurd W))
        (Tests.absurd W))) := by
  rintro _ cl ⟨t,_,rfl,ct,a,w,π,rfl,_,r,_⟩
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed ct]
  apply Pole.app
  obtain ⟨i,rfl⟩ := L.onto t
  exact Tests.real_all.mp r i (.push _ π) ⟨ct,cl.2.2⟩
    ⟨_,_,rfl,ct,L.realizes_pick d f i x a,trivial⟩

noncomputable def candidates (d : X) (f : X → Tests W) (i : W.O) := f (L.pick d f i)

theorem some_index (c : Covers G W.O) (M : G.World W) (d : X)
    {F : G.Env W → X → Tests W} (l : Local F)
    (x : Name G W X) (e : M.holds (fun i => F i (x.val i))) :
    ∃ a, M.Member (fun i => L.candidates d (F i)) a := by
  let T := fun f a => Tests.imp W (L.candidates d f a) (Tests.absurd W)
  let A := fun i => F i (x.val i)
  let P := Sentence.all (fun i => T (F i))
  have h : M.holds (Sentence.imp A (Sentence.neg P)) :=
    M.toPoint.valid ⟨useList,by simp [useList,Prog.standard],fun i => L.listing d (F i) (x.val i)⟩
  have r := M.toPoint.neg_iff.mp ((M.toPoint.implication _ _).mp h e)
  by_contra! n
  exact r ((c.all M (l.map T)).mpr fun a => M.toPoint.neg_iff.mpr (n a))

theorem first_index (c : Covers G W.O) (o : IndexOrder W) (M : G.World W)
    (p : Bit G W) (m : M.toPoint.Middle p.val) (d : X)
    {F : G.Env W → X → Tests W} (l : Local F)
    (x : Name G W X) (e : M.holds (fun i => F i (x.val i))) :
    ∃ a : Index G W, M.holds (fun i =>
      winner W (p.val i) (L.candidates d (F i)) (a.val i)) :=
  winner_exists c o m (l.map (L.candidates d)) (L.some_index c M d l x e)

end Catalogue
end Classicism.TwoStack
