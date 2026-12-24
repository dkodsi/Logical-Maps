import Classicism.Semantics.TwoStack.Token

/-!
# Realizability over the two-bottom machine

The validity judgments below require one and the same standard program
at every assignment. Implication tests, in contrast, can have arbitrary
closed realizers on their stack. This distinction is also used by box.
-/
namespace Classicism.TwoStack
variable {W : Indices} {t u : Prog W.O} {π ρ : Stack W.O}

theorem Pole.app (h : Pole W t (.push u π)) : Pole W (.app t u) π :=
  fun i ht hp => .app (h i ht.1 ⟨ht.2, hp⟩)

theorem Pole.lam (h : Pole W (t.sub 0 u) π) : Pole W (.lam t) (.push u π) :=
  fun i ht hp => .lam (h i (t.sub_safe 0 ht hp.1) hp.2)

theorem Pole.cc (h : Pole W u (.push (.kont π) π)) : Pole W .cc (.push u π) :=
  fun i _ hp => .cc (h i hp.1 ⟨hp.2, hp.2⟩)

theorem Pole.kont (h : Pole W u ρ) : Pole W (.kont ρ) (.push u π) :=
  fun i ht hp => .kont (h i hp.1 ht)

theorem Prog.sub_zero_closed {O : Type} {a : Prog O} (ha : a.lc 0) (k : Nat) (b : Prog O) :
    a.sub k b = a := a.sub_closed ha b k (Nat.zero_le _)

abbrev Tests (W : Indices) := Stack W.O → Prop

namespace Tests

def absurd (W : Indices) : Tests W := fun _ => True

def imp (W : Indices) (A B : Tests W) : Tests W := fun π =>
  ∃ u ρ, π = .push u ρ ∧ u.lc 0 ∧ Realizes W u A ∧ B ρ

def all (W : Indices) {ι : Type} (A : ι → Tests W) : Tests W := fun π => ∃ i, A i π

def contra (W : Indices) (A : Tests W) (u : Prog W.O) : Prop :=
  ∀ t, t.standard W.top → Realizes W t A →
    ∀ ρ, ρ.closed → Pole W u (.push t ρ)

def box (W : Indices) (A : Tests W) : Tests W := fun π =>
  ∃ u ρ, π = .push u ρ ∧ u.lc 0 ∧ contra W A u

def Valid (W : Indices) {ι : Type} (A : ι → Tests W) : Prop :=
  ∃ t, Prog.standard W.top t ∧ ∀ i, Realizes W t (A i)

theorem real_all {ι : Type} {A : ι → Tests W} :
    Realizes W t (all W A) ↔ ∀ i, Realizes W t (A i) := by
  constructor
  · exact fun h i π cl hp => h π cl ⟨i,hp⟩
  · rintro h π cl ⟨i,hp⟩
    exact h i π cl hp

variable {A B : Tests W}

theorem mp (ht : Realizes W t (imp W A B)) (cl : u.lc 0)
    (hu : Realizes W u A) : Realizes W (.app t u) B :=
  fun π hp h => Pole.app (ht _ ⟨cl,hp⟩ ⟨u,π,rfl,cl,hu,h⟩)

theorem valid_mp {ι : Type} {P Q : ι → Tests W}
    (h : Valid W fun i => imp W (P i) (Q i)) (p : Valid W P) : Valid W Q := by
  obtain ⟨f,hf,a⟩ := h
  obtain ⟨x,hx,b⟩ := p
  exact ⟨.app f x, ⟨⟨hf.1,hx.1⟩,hf.2,hx.2⟩,fun i => mp (a i) hx.2 (b i)⟩

theorem bot_elim (h : Realizes W t (absurd W)) : Realizes W t A :=
  fun π hp _ => h π hp trivial

theorem consistent : ¬ StandardRealizer W (absurd W) := by
  rintro ⟨t,h,f⟩
  exact no_standard_falsity ⟨t,h,fun π hp => f π hp trivial⟩

def ident {O : Type} : Prog O := .lam (.var 0)

theorem identity : Realizes W ident (imp W A A) := by
  rintro _ cl ⟨u,π,rfl,_,hu,hπ⟩
  apply Pole.lam
  exact hu π cl.2 hπ

theorem peirce : Realizes W .cc (imp W (imp W (imp W A B) A) A) := by
  rintro _ cl ⟨f,π,rfl,_,hf,hπ⟩
  apply Pole.cc
  apply hf (.push (.kont π) π) ⟨cl.2,cl.2⟩
  refine ⟨.kont π,π,rfl,cl.2,?_,hπ⟩
  rintro _ _ ⟨x,ρ,rfl,_,hx,_⟩
  exact Pole.kont (hx _ cl.2 hπ)

def liftBox {O : Type} (x : Prog O) : Prog O := .lam (.app (.var 0) x)

theorem nec (ht : t.standard W.top) (h : Realizes W t A) :
    Realizes W (liftBox t) (box W A) := by
  rintro _ cl ⟨u,π,rfl,_,hu⟩
  apply Pole.lam
  simp only [Prog.sub, Prog.sub_zero_closed ht.2, ↓reduceIte]
  exact Pole.app (hu t ht h _ cl.2)

theorem valid_nec {ι : Type} {P : ι → Tests W} (h : Valid W P) :
    Valid W (fun i => box W (P i)) := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨liftBox t, ⟨⟨trivial,ht.1⟩,Nat.zero_lt_succ _,t.lc_mono ht.2 (Nat.zero_le _)⟩,
    fun i => nec ht (h i)⟩

theorem modal_t : Realizes W .cc (imp W (box W A) A) := by
  rintro _ cl ⟨v,π,rfl,_,hv,hπ⟩
  apply Pole.cc
  exact hv _ ⟨cl.2,cl.2⟩ ⟨.kont π,π,rfl,cl.2,
    fun t _ h _ _ => Pole.kont (h π cl.2 hπ)⟩

private theorem runBox (h : Realizes W t (box W A)) (hp : π.closed)
    (cl : u.lc 0) (test : contra W A u) : Pole W t (.push u π) :=
  h _ ⟨cl,hp⟩ ⟨u,π,rfl,cl,test⟩

/-- Turn any box test into a test for its consequent by passing the
composite of the two standard programs to the original continuation. -/
def dist {O : Type} : Prog O :=
  .lam (.lam (.lam (.app (.var 2)
    (.lam (.app (.var 2) (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))))))

theorem modal_k : Realizes W dist
    (imp W (box W (imp W A B)) (imp W (box W A) (box W B))) := by
  rintro _ cl ⟨v,_,rfl,cv,hv,w,_,rfl,cw,hw,u,π,rfl,cu,hu⟩
  apply Pole.lam
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cv, Prog.sub_zero_closed cw]
  apply Pole.app
  apply runBox hv cl.2.2.2
  · simp [w.lc_mono cw (show 0 ≤ 1 by decide), u.lc_mono cu (show 0 ≤ 2 by decide)]
  intro f sf hf ρ cρ
  apply Pole.lam
  simp [Prog.sub_zero_closed cw, Prog.sub_zero_closed cu]
  apply Pole.app
  apply runBox hw cρ
  · simp [u.lc_mono cu (show 0 ≤ 1 by decide), f.lc_mono sf.2 (show 0 ≤ 1 by decide)]
  intro x sx hx δ cδ
  apply Pole.lam
  simp [Prog.sub_zero_closed cu, Prog.sub_zero_closed sf.2]
  exact Pole.app (hu (.app f x) ⟨⟨sf.1,sx.1⟩,sf.2,sx.2⟩ (mp hf sx.2 hx) δ cδ)

def four {O : Type} : Prog O :=
  .lam (.lam (.app (.var 1) (.lam (.app (.var 1) (.lam (.app (.var 0) (.var 1)))))))

theorem modal_four : Realizes W four (imp W (box W A) (box W (box W A))) := by
  rintro _ cl ⟨v,_,rfl,cv,hv,u,π,rfl,cu,hu⟩
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cv]
  apply Pole.app
  apply runBox hv cl.2.2
  · simp [u.lc_mono cu (show 0 ≤ 1 by decide)]
  intro x sx hx ρ cρ
  apply Pole.lam
  simp [Prog.sub_zero_closed cu]
  exact Pole.app (hu (liftBox x) ⟨⟨trivial,sx.1⟩,Nat.zero_lt_succ _,x.lc_mono sx.2 (Nat.zero_le _)⟩
    (nec sx hx) ρ cρ)

/-- For a fixed test set, the absence of a standard realizer makes
*every* closed program a test against the box. Use the identity. -/
theorem refute_box (h : ¬ StandardRealizer W A) :
    StandardRealizer W (negTests W (box W A)) := by
  refine ⟨liftBox ident, by simp [Prog.standard,liftBox,ident], ?_⟩
  rintro _ cl ⟨x,π,rfl,_,hx⟩
  apply Pole.lam
  apply Pole.app
  apply runBox hx cl.2
  · exact Nat.zero_lt_succ _
  intro t st ht
  exact (h ⟨t,st,ht⟩).elim

/-- A standard proof of the negation cannot coexist with a standard
proof. In particular a point respecting validity cannot accept a box
on an unrealized closed test set. -/
theorem opposed {P : Tests W} (p : StandardRealizer W P)
    (q : StandardRealizer W (negTests W P)) : False := by
  obtain ⟨x,sx,hx⟩ := p
  obtain ⟨y,sy,hy⟩ := q
  exact no_standard_falsity ⟨.app y x, ⟨⟨sy.1,sx.1⟩,sy.2,sx.2⟩,fun π c =>
    Pole.app (hy _ ⟨sx.2,c⟩ ⟨x,π,rfl,sx.2,hx⟩)⟩

theorem standard_box_iff : StandardRealizer W (box W A) ↔ StandardRealizer W A := by
  constructor
  · exact fun hx => Classical.byContradiction fun h => opposed hx (refute_box h)
  · rintro ⟨t,ht,h⟩
    exact ⟨liftBox t, ⟨⟨trivial,ht.1⟩,Nat.zero_lt_succ _,t.lc_mono ht.2 (Nat.zero_le _)⟩,
      nec ht h⟩

def constK {O : Type} : Prog O := .lam (.lam (.var 1))

theorem weaken : Realizes W constK (imp W A (imp W B A)) := by
  rintro _ cl ⟨x,_,rfl,cx,hx,y,π,rfl,_,_,ha⟩
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cx]
  exact hx π cl.2.2 ha

def substS {O : Type} : Prog O :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))

theorem distribute {C : Tests W} :
    Realizes W substS (imp W (imp W A (imp W B C)) (imp W (imp W A B) (imp W A C))) := by
  rintro _ cl ⟨f,_,rfl,cf,hf,g,_,rfl,cg,hg,x,π,rfl,cx,hx,hπ⟩
  apply Pole.lam
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cf, Prog.sub_zero_closed cg]
  exact mp (u := .app g x) (mp hf cx hx) ⟨cg,cx⟩ (mp hg cx hx) π cl.2.2.2 hπ

theorem id_of (h : ∀ u : Prog W.O, u.lc 0 → Realizes W u A → Realizes W u B) :
    Realizes W ident (imp W A B) := by
  rintro _ cl ⟨u,π,rfl,cu,hu,hπ⟩
  apply Pole.lam
  exact h u cu hu π cl.2 hπ

/-- Interpret ground disequality directly by the tests for falsity
when the parameters coincide and the empty set of tests otherwise. -/
def apart (W : Indices) {X : Type} (x y : X) : Tests W := fun _ => x = y
def equal (W : Indices) {X : Type} (x y : X) : Tests W :=
  imp W (apart W x y) (absurd W)

theorem refl {X : Type} (x : X) : Realizes W ident (equal W x x) :=
  id_of fun _ _ h π hp _ => h π hp rfl

def replaceEq {O : Type} : Prog O :=
  .lam (.lam (.app .cc (.lam (.app (.var 2) (.app (.var 0) (.var 1))))))

theorem subst_eq {X : Type} (F : X → Tests W) (x y : X) :
    Realizes W replaceEq (imp W (equal W x y) (imp W (F x) (F y))) := by
  rintro _ cl ⟨d,_,rfl,cd,hd,u,π,rfl,cu,hu,hπ⟩
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cd]
  apply Pole.app
  apply Pole.cc
  apply Pole.lam
  simp [Prog.sub_zero_closed cd,Prog.sub_zero_closed cu]
  apply Pole.app
  apply hd (.push (.app (.kont π) u) π) ⟨⟨cl.2.2,cu⟩,cl.2.2⟩
  refine ⟨_,π,rfl,⟨cl.2.2,cu⟩,?_,trivial⟩
  intro ρ _ h
  apply Pole.app
  apply Pole.kont
  exact hu π cl.2.2 ((show x = y from h).symm ▸ hπ)

end Tests
end Classicism.TwoStack
