import Classicism.Semantics.TwoStack.Catalogue

/-!
# Finding an earlier class member from a box

We do not need to interpret the internal predicate for standard numbers.
The continuation receives a standard realizer. Use it directly to realize
the box at the first argument it certifies, passing identity for the two
ground comparisons. This is the part of §6 needed for §8.
-/
namespace Classicism.TwoStack

structure Ranked (W : Indices) {X : Type} (lt : X → X → Prop) (A : X → Tests W) where
  out : W.O → X
  live : W.O → Prop
  strict : ∀ {a b}, live a → live b → lt (out a) (out b) → W.lt a b
  faithful : ∀ {a b}, live a → live b → out a = out b → a = b
  covers : ∀ (t : Prog W.O), t.standard W.top → ∀ y, Realizes W t (A y) →
    ∃ a, live a ∧ Realizes W t (A (out a)) ∧ ¬lt y (out a)

namespace Ranked
open Sorts Sorts.World
variable {W : Indices} {X : Type} {lt : X → X → Prop} {A : X → Tests W}

private def offer {O : Type} : Prog O :=
  .lam (.lam (.app (.var 1)
    (.lam (.app (.app (.app (.var 1) (.lam (.app (.var 0) (.var 1))))
      Tests.ident) Tests.ident))))

def reject (r : Ranked W lt A) (y : X) (a : W.O) :=
  Tests.imp W (Tests.box W (A (r.out a))) (Tests.imp W (Tests.check W (r.live a))
    (Tests.imp W (Tests.check W (¬lt y (r.out a))) (Tests.absurd W)))

theorem offer_realizes (r : Ranked W lt A) (y : X) :
    Realizes W offer (Tests.imp W (Tests.box W (A y))
      (Tests.imp W (Tests.all W (r.reject y)) (Tests.absurd W))) := by
  rintro _ cl ⟨v,_,rfl,cv,h,w,π,rfl,cw,g,_⟩
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cv,Tests.ident]
  apply Pole.app
  let u : Prog W.O := .lam (.app (.app (.app w (.lam (.app (.var 0) (.var 1))))
    Tests.ident) Tests.ident)
  have d : u.lc 0 := by simp [u,Tests.ident,w.lc_mono cw (Nat.zero_le 1)]
  apply h (.push u π) ⟨d,cl.2.2⟩
  refine ⟨_,_,rfl,d,?_⟩
  intro t st ok ρ cρ
  obtain ⟨a,live,rt,le⟩ := r.covers t st y ok
  apply Pole.lam
  simp [Prog.sub_zero_closed cw,Tests.ident]
  apply Pole.app
  apply Pole.app
  apply Pole.app
  have ci : (Tests.ident (O := W.O)).lc 0 := by simp [Tests.ident]
  have ct : (Tests.liftBox t).lc 0 :=
    ⟨Nat.zero_lt_succ _,t.lc_mono st.2 (Nat.zero_le _)⟩
  exact Tests.real_all.mp g a
    (.push (Tests.liftBox t) (.push Tests.ident (.push Tests.ident ρ)))
    ⟨ct,ci,ci,cρ⟩ ⟨_,_,rfl,ct,Tests.nec st rt,_,_,rfl,ci,
      Tests.id_of fun _ _ f π c _ => f π c live,_,_,rfl,ci,
      Tests.id_of fun _ _ f π c _ => f π c le,trivial⟩

variable {G : Sorts} {M : G.World W}
variable {F : G.Env W → X → Tests W}

theorem earlier (c : Covers G W.O) (R : ∀ A : X → Tests W, Ranked W lt A)
    (l : Local F) (y : Name G W X) (h : M.holds (Sentence.box (fun i => F i (y.val i)))) :
    ∃ a : Index G W,
      M.holds (Sentence.box (fun i => F i ((R (F i)).out (a.val i)))) ∧
      M.toPoint.Full (fun i => (R (F i)).live (a.val i)) ∧
      M.toPoint.Full (fun i => ¬ lt (y.val i) ((R (F i)).out (a.val i))) := by
  let T := fun p : (X → Tests W) × X => (R p.1).reject p.2
  let P := Sentence.all fun i => T (F i,y.val i)
  have v : M.holds (Sentence.imp (Sentence.box (fun i => F i (y.val i))) (Sentence.neg P)) :=
    M.toPoint.valid ⟨offer,by simp [offer,Tests.ident,Prog.standard],
      fun i => (R (F i)).offer_realizes (y.val i)⟩
  have n := M.toPoint.neg_iff.mp ((M.toPoint.implication _ _).mp v h)
  by_contra! fail
  apply n
  apply (c.all M ((l.pair y.property).map T)).mpr
  intro a
  exact (M.toPoint.implication _ _).mpr fun b =>
    (M.toPoint.implication _ _).mpr fun e =>
      (M.toPoint.implication _ _).mpr fun d => (fail a b e d).elim

end Ranked
end Classicism.TwoStack
