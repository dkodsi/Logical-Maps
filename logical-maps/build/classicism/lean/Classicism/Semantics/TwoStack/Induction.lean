import Classicism.Semantics.TwoStack.Constants

/-!
# Induction along the marked indices

Self-application is part of the object machine. Its success proof in Lean
is ordinary well-founded induction on the ground order.
-/
namespace Classicism.TwoStack.Tests
variable {W : Indices}

def check (W : Indices) (p : Prop) : Tests W :=
  imp W (fun _ => p) (absurd W)

def step (W : Indices) (A : W.O → Tests W) (b : W.O) :=
  imp W (scan W fun a => imp W (check W (W.lt a b)) (A a)) (A b)

private def loop {O : Type} : Prog O :=
  .lam (.lam (.app (.var 0) (.app (.app (.var 1) (.var 1)) (.var 0))))

private def body {O : Type} : Prog O :=
  .lam (.lam (.lam (.app (.app (.var 1) (.var 0))
    (.lam (.lam (.app .cc (.lam (.app (.var 1)
      (.app (.var 0) (.app (.app (.var 5) (.var 4)) (.var 2)))))))))))

def inductionProg {O : Type} : Prog O := .app (.app loop loop) body

theorem induction_standard : Prog.standard W.top inductionProg := by
  simp [inductionProg,loop,body,Prog.standard]

private def recurse {O : Type} (h : Prog O) : Prog O :=
  .lam (.lam (.app .cc (.lam (.app (.var 1)
    (.app (.var 0) (.app (.app inductionProg h) (.var 2)))))))

private theorem unfold_prog {b : W.O} {π : Stack W.O} {h : Prog W.O} (cl : h.lc 0)
    (good : Pole W h (.push (.cst b) (.push (recurse h) π))) :
    Pole W inductionProg (.push h (.push (.cst b) π)) := by
  apply Pole.app
  apply Pole.app
  apply Pole.lam
  apply Pole.lam
  change Pole W (.app body inductionProg) _
  apply Pole.app
  apply Pole.lam
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cl,Prog.sub_zero_closed (induction_standard (W := W)).2]
  exact Pole.app (Pole.app good)

theorem induction_along (wf : WellFounded W.lt) (A : W.O → Tests W) :
    Realizes W inductionProg (imp W (scan W (step W A)) (scan W A)) := by
  rintro _ d ⟨h,π,rfl,ch,r,b,ρ,e,p⟩
  subst π
  have cl := d.2.2
  clear d
  induction b using wf.induction generalizing ρ with
  | h b ih =>
    apply unfold_prog ch
    have l : (recurse h).lc 0 := by
      simp [recurse,inductionProg,loop,body,h.lc_mono ch (Nat.zero_le 3)]
    apply r _ (show (Stack.push (.cst b) (.push (recurse h) ρ)).closed from ⟨trivial,l,cl⟩)
    refine ⟨b,_,rfl,_,_,rfl,l,?_,p⟩
    rintro _ d ⟨a,_,rfl,v,τ,rfl,cv,s,q⟩
    apply Pole.lam
    apply Pole.lam
    have cp := (induction_standard (W := W)).2
    simp only [Prog.sub,Prog.sub_zero_closed cp,Prog.sub_zero_closed ch,↓reduceIte]
    apply Pole.app
    apply Pole.cc
    apply Pole.lam
    simp [Prog.sub_zero_closed cp,Prog.sub_zero_closed ch,Prog.sub_zero_closed cv]
    apply Pole.app
    let t := Prog.app (.kont τ) (.app (.app inductionProg h) (.cst a))
    have ct : t.lc 0 := ⟨d.2.2,⟨cp,ch⟩,trivial⟩
    apply s (.push t τ) ⟨ct,d.2.2⟩
    refine ⟨_,_,rfl,ct,?_,trivial⟩
    intro _ _ lt
    exact Pole.app (Pole.kont (Pole.app (Pole.app (ih a lt τ q d.2.2))))

end Classicism.TwoStack.Tests

namespace Classicism.TwoStack.Sorts.World
variable {G : Sorts} {W : Indices} (M : G.World W)

theorem marked_induction (c : Covers G W.O) (wf : WellFounded W.lt)
    {A : G.Env W → W.O → Tests W} (l : Local A)
    (step : ∀ b : Name G W W.O, M.Mark b →
      (∀ a : Name G W W.O, M.Mark a →
        M.toPoint.Full (fun i => W.lt (a.val i) (b.val i)) →
        M.holds (fun i => A i (a.val i))) → M.holds (fun i => A i (b.val i))) :
    ∀ b : Name G W W.O, M.Mark b → M.holds (fun i => A i (b.val i)) := by
  let P : Sentence W (G.Env W) := fun i => Tests.scan W (Tests.step W (A i))
  let Q : Sentence W (G.Env W) := fun i => Tests.scan W (A i)
  have h : M.holds (Sentence.imp P Q) :=
    M.toPoint.valid ⟨_,Tests.induction_standard,fun i => Tests.induction_along wf (A i)⟩
  apply (M.scan_iff c l).mp
  apply (M.toPoint.implication P Q).mp h
  apply (M.scan_iff c (l.map (Tests.step W))).mpr
  intro b mb
  apply (M.toPoint.implication _ _).mpr
  intro k
  apply step b mb
  intro a ma e
  have l' := (l.pair b.property).map fun p x =>
    Tests.imp W (Tests.check W (W.lt x p.2)) (p.1 x)
  exact (M.toPoint.implication _ _).mp ((M.scan_iff c l').mp k a ma) e

end Classicism.TwoStack.Sorts.World
