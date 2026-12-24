import Classicism.Semantics.TwoStack.Equivalence

/-!
# Distinguishing the two coordinates

The three machine arguments of §3. A saved stack supplies a winning
bottom. Majority excludes a third step in a strictly increasing chain.
The final two tests distinguish the complementary atoms without a
choice of parameters at a world.
-/
namespace Classicism.TwoStack

def Stack.base {O : Type} : Stack O → Bool
  | .bot i => i
  | .push _ π => π.base

theorem Stack.base_eq {O : Type} {i : Bool} (π : Stack O)
    (h : π.safe i (fun _ => True)) : π.base = i := by
  cases π with
  | bot _ => exact h
  | push _ π => exact π.base_eq h.2

namespace Tests
variable {W : Indices}

def other (W : Indices) (x : Bool) :=
  imp W (apart W x false) (imp W (apart W x true) (absurd W))

private def splitBit {O : Type} : Prog O :=
  .lam (.app .cc (.lam (.app (.app (.var 1) (.app (.var 0) (.halt false)))
    (.app (.var 0) (.halt true)))))

theorem third_value (W : Indices) :
    StandardRealizer W (imp W (all W (other W)) (absurd W)) := by
  refine ⟨splitBit,by simp [splitBit,Prog.standard],?_⟩
  rintro _ cl ⟨u,π,rfl,cu,hu,_⟩
  let win (b : Bool) : Prog W.O := .app (.kont π) (.halt b)
  have w (b : Bool) : Realizes W (win b) (apart W π.base b) := by
    intro ρ _ e
    change π.base = b at e
    apply Pole.app
    apply Pole.kont
    intro i _ hi
    rw [← e,π.base_eq hi]
    exact Win.halt
  apply Pole.lam
  apply Pole.app
  apply Pole.cc
  apply Pole.lam
  simp only [Prog.sub,Prog.sub_zero_closed cu, ↓reduceIte]
  apply Pole.app
  apply Pole.app
  have c (b : Bool) : (win b).lc 0 := ⟨cl.2,trivial⟩
  exact real_all.mp hu π.base (.push (win false) (.push (win true) π))
    ⟨c _,c _,cl.2⟩ ⟨_,_,rfl,c _,w _,_,_,rfl,c _,w _,trivial⟩

theorem short (W : Indices) (x y : Bool) :
    Realizes W .maj (imp W (apart W x false) (imp W (apart W y true)
      (imp W (apart W x y) (apart W (x && y) x)))) := by
  rintro _ cl ⟨p,_,rfl,_,a,q,_,rfl,_,b,r,π,rfl,_,c,e⟩ i _ h
  change (x && y) = x at e
  cases x <;> cases y
  · exact .maj13 (a π cl.2.2.2 rfl i h.1 h.2.2.2) (c π cl.2.2.2 rfl i h.2.2.1 h.2.2.2)
  · exact .maj12 (a π cl.2.2.2 rfl i h.1 h.2.2.2) (b π cl.2.2.2 rfl i h.2.1 h.2.2.2)
  · contradiction
  · exact .maj23 (b π cl.2.2.2 rfl i h.2.1 h.2.2.2) (c π cl.2.2.2 rfl i h.2.2.1 h.2.2.2)

def side (W : Indices) (x : Bool) : Tests W := fun π => π.safe x (fun _ => True)

private def splitSide {O : Type} : Prog O := .lam (.lam (.app (.var 1) (.app .cc (.var 0))))

theorem either_side (W : Indices) (x : Bool) :
    Realizes W splitSide (imp W (imp W (side W x) (absurd W))
      (imp W (imp W (side W (!x)) (absurd W)) (absurd W))) := by
  rintro _ cl ⟨p,_,rfl,cp,a,q,π,rfl,cq,b,_⟩
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cp]
  apply Pole.app
  apply a (.push (.app .cc q) π) ⟨⟨trivial,cq⟩,cl.2.2⟩
  refine ⟨_,_,rfl,⟨trivial,cq⟩,?_,trivial⟩
  intro ρ d e
  apply Pole.app
  apply Pole.cc
  apply b (.push (.kont ρ) ρ) ⟨d,d⟩
  refine ⟨_,_,rfl,d,?_,trivial⟩
  intro s _ t i f g
  have u := (ρ.base_eq e).symm.trans (ρ.base_eq f)
  have v := (s.base_eq t).symm.trans (s.base_eq g)
  cases x <;> simp_all


private def majority {O : Type} (p q r : Prog O) : Prog O :=
  .app (.app (.app .maj p) q) r

private def distinguish {O : Type} : Prog O :=
  .lam (.lam (.lam (.lam (majority
    (majority (.var 3) (.var 0) (.halt false))
    (majority (.var 2) (.var 1) (.halt false))
    (majority (.var 3) (.var 1) (.halt true))))))

section
variable {p q r : Prog W.O} {π : Stack W.O} {i : Bool}

private theorem first_second (a : Win W i p π) (b : Win W i q π) :
    Win W i (majority p q r) π := .app (.app (.app (.maj12 a b)))

private theorem first_third (a : Win W i p π) (c : Win W i r π) :
    Win W i (majority p q r) π := .app (.app (.app (.maj13 a c)))

private theorem second_third (b : Win W i q π) (c : Win W i r π) :
    Win W i (majority p q r) π := .app (.app (.app (.maj23 b c)))
end

theorem unique_side (W : Indices) (x : Bool) :
    Realizes W distinguish (imp W (apart W x false) (imp W (apart W x true)
      (imp W (side W x) (imp W (side W (!x)) (absurd W))))) := by
  rintro _ cl ⟨p,_,rfl,cp,a,q,_,rfl,cq,b,r,_,rfl,cr,c,s,π,rfl,_,d,_⟩
  apply Pole.lam
  apply Pole.lam
  apply Pole.lam
  apply Pole.lam
  simp [majority,Prog.sub_zero_closed cp,Prog.sub_zero_closed cq,Prog.sub_zero_closed cr]
  intro i h l
  simp only [Prog.safe] at h
  have k := cl.2.2.2.2
  have A (e : x = false) := a π k e i h.2.1.1.2 l
  have B (e : x = true) := b π k e i h.1.2.1.1.2 l
  have C (e : i = x) := c π k (e ▸ l) i h.2.1.2 l
  have D (e : i = !x) := d π k (e ▸ l) i h.1.1.2.1.2 l
  cases x <;> cases i
  · exact first_second (first_third (A rfl) .halt) (second_third (C rfl) .halt)
  · exact first_third (first_second (A rfl) (D rfl)) (first_third (A rfl) .halt)
  · exact first_second (second_third (D rfl) .halt) (first_third (B rfl) .halt)
  · exact second_third (first_second (B rfl) (C rfl)) (second_third (C rfl) .halt)


end Tests

namespace Sentence.Point
variable {W : Indices} {I : Type} (M : Point W I)

/-- Ground equality at the point. This equality is for the auxiliary
carriers, before passing to the modal quotient. -/
def Eqv {X : Type} (x y : I → X) := M.holds (fun i => Tests.equal W (x i) (y i))

theorem apart_iff {X : Type} (x y : I → X) :
    M.holds (fun i => Tests.apart W (x i) (y i)) ↔ ¬ M.Eqv x y :=
  (not_not (a := M.holds (fun i => Tests.apart W (x i) (y i)))).symm.trans
    (not_congr (M.neg_iff (p := fun i => Tests.apart W (x i) (y i))).symm)

def Middle (x : I → Bool) :=
  ¬ M.Eqv x (fun _ => false) ∧ ¬ M.Eqv x (fun _ => true)

def Side (x : I → Bool) := M.holds (fun i => Tests.side W (x i))

theorem no_chain {x y : I → Bool} (a : ¬ M.Eqv x (fun _ => false))
    (b : ¬ M.Eqv y (fun _ => true)) (c : M.Eqv (fun i => x i && y i) x) : M.Eqv x y := by
  by_contra h
  let D := fun p q : I → Bool => fun i => Tests.apart W (p i) (q i)
  have r : M.holds (imp (D x (fun _ => false)) (imp (D y (fun _ => true))
      (imp (D x y) (D (fun i => x i && y i) x)))) :=
    M.valid ⟨.maj,by simp [Prog.standard],fun i => Tests.short W (x i) (y i)⟩
  rw [M.implication,M.implication,M.implication] at r
  exact (M.apart_iff _ _).mp (r ((M.apart_iff _ _).mpr a)
    ((M.apart_iff _ _).mpr b) ((M.apart_iff _ _).mpr h)) c

theorem side_or (x : I → Bool) : M.Side x ∨ M.Side (fun i => !(x i)) := by
  let A := fun i => Tests.side W (x i)
  let B := fun i => Tests.side W (!(x i))
  have h : M.holds (imp (neg A) (neg (neg B))) :=
    M.valid ⟨Tests.splitSide,by simp [Tests.splitSide,Prog.standard],
      fun i => Tests.either_side W (x i)⟩
  rw [M.implication,Point.neg_iff,Point.neg_iff,Point.neg_iff] at h
  exact or_iff_not_imp_left.mpr fun e => Classical.byContradiction (h e)

theorem side_exclusive {x : I → Bool} (m : M.Middle x) :
    M.Side x → ¬ M.Side (fun i => !(x i)) := by
  let A := fun i => Tests.side W (x i)
  let B := fun i => Tests.side W (!(x i))
  let D (b : Bool) := fun i => Tests.apart W (x i) b
  have h : M.holds (imp (D false) (imp (D true) (imp A (neg B)))) :=
    M.valid ⟨Tests.distinguish,by simp [Tests.distinguish,Tests.majority,Prog.standard],
      fun i => Tests.unique_side W (x i)⟩
  rw [M.implication,M.implication,M.implication,Point.neg_iff] at h
  exact h ((M.apart_iff _ _).mpr m.1) ((M.apart_iff _ _).mpr m.2)

end Sentence.Point
end Classicism.TwoStack
