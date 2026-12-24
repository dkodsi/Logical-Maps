import Classicism.Semantics.TwoStack.Bits

/-!
# Reading a quantified constant

The ordinary quantifier supplies no program to a realizer. A marked
quantifier supplies the program for the index as an extra argument.
The latter is definable using the predicate O from §4.
-/
namespace Classicism.TwoStack
namespace Tests
variable {W : Indices} {A : W.O → Tests W}

def marked (W : Indices) (a : W.O) : Tests W :=
  imp W (fun π => ∃ ρ, π = .push (.cst a) ρ) (absurd W)

def scan (W : Indices) (A : W.O → Tests W) : Tests W := fun π =>
  ∃ a ρ, π = .push (.cst a) ρ ∧ A a ρ

theorem mark (a : W.O) : Realizes W (liftBox (.cst a)) (marked W a) := by
  rintro _ cl ⟨k,π,rfl,_,r,_⟩
  apply Pole.lam
  exact Pole.app (r (.push (.cst a) π) ⟨trivial,cl.2⟩ ⟨π,rfl⟩)

def readArg {O : Type} : Prog O :=
  .lam (.lam (.app .cc (.lam (.app (.var 1)
    (.lam (.app (.var 1) (.app (.var 3) (.var 0))))))))

theorem read_arg : Realizes W readArg
    (imp W (scan W A) (all W fun a => imp W (marked W a) (A a))) := by
  rintro _ cl ⟨f,u,rfl,cf,hf,a,w,π,e,cw,r,p⟩
  subst u
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cf]
  apply Pole.app
  apply Pole.cc
  apply Pole.lam
  simp [Prog.sub_zero_closed cf,Prog.sub_zero_closed cw]
  apply Pole.app
  let b : Prog W.O := .lam (.app (.kont π) (.app f (.var 0)))
  have d : b.lc 0 := ⟨cl.2.2,f.lc_mono cf (Nat.zero_le 1),Nat.zero_lt_succ _⟩
  apply r (.push b π) ⟨d,cl.2.2⟩
  refine ⟨_,_,rfl,d,?_,trivial⟩
  rintro _ _ ⟨ρ,rfl⟩
  apply Pole.lam
  simp [Prog.sub_zero_closed cf]
  apply Pole.app
  apply Pole.kont
  exact Pole.app (hf (.push (.cst a) π) ⟨trivial,cl.2.2⟩ ⟨a,π,rfl,p⟩)

def writeArg {O : Type} : Prog O :=
  .lam (.lam (.app (.var 1) (.lam (.app (.var 0) (.var 1)))))

theorem write_arg : Realizes W writeArg
    (imp W (all W fun a => imp W (marked W a) (A a)) (scan W A)) := by
  rintro _ cl ⟨f,_,rfl,cf,r,a,π,rfl,p⟩
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cf]
  apply Pole.app
  have d : (liftBox (.cst a)).lc 0 := ⟨Nat.zero_lt_succ _,trivial⟩
  exact real_all.mp r a (.push _ π) ⟨d,cl.2.2⟩ ⟨_,_,rfl,d,mark a,p⟩

end Tests

namespace Sorts.World
variable {G : Sorts} {W : Indices} (M : G.World W)

def Mark (x : Name G W W.O) : Prop :=
  M.holds (fun i => Tests.marked W (x.val i))

theorem mark_top : M.Mark ⟨_,Local.const W.top⟩ :=
  M.toPoint.valid ⟨Tests.liftBox (.cst W.top),
    by simp [Tests.liftBox, Prog.standard],fun _ => Tests.mark _⟩

theorem scan_iff (c : Covers G W.O) {A : G.Env W → W.O → Tests W} (l : Local A) :
    M.holds (fun i => Tests.scan W (A i)) ↔
      ∀ x : Name G W W.O, M.Mark x → M.holds (fun i => A i (x.val i)) := by
  let f := fun i a => Tests.imp W (Tests.marked W a) (A i a)
  let p : Sentence W (G.Env W) := fun i => Tests.scan W (A i)
  have read : M.holds (Sentence.imp p (Sentence.all f)) :=
    M.toPoint.valid ⟨Tests.readArg,by simp [Tests.readArg,Prog.standard],fun _ => Tests.read_arg⟩
  have write : M.holds (Sentence.imp (Sentence.all f) p) :=
    M.toPoint.valid ⟨Tests.writeArg,by simp [Tests.writeArg,Prog.standard],fun _ => Tests.write_arg⟩
  refine Iff.trans ⟨(M.toPoint.implication _ _).mp read,(M.toPoint.implication _ _).mp write⟩ ?_
  exact (c.all M (l.map fun q a => Tests.imp W (Tests.marked W a) (q a))).trans
    (forall_congr' fun _ => M.toPoint.implication _ _)
end Sorts.World
end Classicism.TwoStack
