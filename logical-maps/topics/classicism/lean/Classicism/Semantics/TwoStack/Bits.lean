import Classicism.Semantics.TwoStack.Sides

/-!
# Calculus of the two coordinates

A point sees a filter on ground conditions. Restricting it to either
nontrivial bit gives an ultrafilter. We work directly with the filter
laws so the construction never has to choose representatives of bits.
-/
namespace Classicism.TwoStack.Sentence.Point
variable {W : Indices} {I X : Type} {M : Point W I}
variable {p q r : I → Prop} {x y : I → Bool}

def Full (M : Point W I) (p : I → Prop) : Prop :=
  M.holds (neg (fun i _ => p i))

theorem Full.of_all (M : Point W I) (h : ∀ i, p i) : M.Full p :=
  M.valid ⟨Tests.ident,by simp [Tests.ident,Prog.standard],
    fun i => Tests.id_of fun _ _ f π c _ => f π c (h i)⟩

theorem full_eq {a b : I → X} : M.Full (fun i => a i = b i) ↔ M.Eqv a b := Iff.rfl

theorem Full.mono (a : M.Full p) (e : ∀ i, p i → q i) : M.Full q := by
  let A : Sentence W I := fun i _ => p i
  let B : Sentence W I := fun i _ => q i
  have h : M.holds (imp B A) := M.valid ⟨Tests.ident,by simp [Tests.ident,Prog.standard],
    fun i => Tests.id_of fun _ _ b π c t => b π c (e i t)⟩
  exact (M.neg_iff (p := B)).mpr fun b =>
    (M.neg_iff (p := A)).mp a ((M.implication _ _).mp h b)

theorem Full.and (a : M.Full p) (b : M.Full q) : M.Full (fun i => p i ∧ q i) := by
  have d : M.Eqv (fun _ => True) p :=
    a.mono fun _ h => propext (iff_of_true trivial h)
  exact M.replace (x := fun _ => True) (y := p)
    (fun i u => Tests.imp W (fun _ => u ∧ q i) (Tests.absurd W)) d
    (b.mono fun _ h => ⟨trivial,h⟩)

theorem Full.absurd (a : M.Full p) (h : ∀ i, ¬p i) : False :=
  (M.neg_iff (p := fun i _ => p i)).mp a (M.valid
    ⟨Tests.ident,by simp [Tests.ident,Prog.standard],fun i _ _ e => (h i e).elim⟩)

theorem Middle.flip (a : M.Middle x) : M.Middle (fun i => !(x i)) := by
  constructor
  · exact fun e => a.2 (Full.mono e fun i h => by simpa using h)
  · exact fun e => a.1 (Full.mono e fun i h => by simpa using h)

theorem Full.side (e : M.Full (fun i => x i = y i)) (a : M.Side x) : M.Side y :=
  M.replace (fun _ => Tests.side W) e a

def AtBit (M : Point W I) (x : I → Bool) (p : I → Prop) : Prop :=
  M.Full fun i => x i = true → p i

theorem Full.atBit (a : M.Full p) (x : I → Bool) : M.AtBit x p :=
  a.mono fun _ b _ => b

theorem AtBit.and (a : M.AtBit x p) (b : M.AtBit x q) :
    M.AtBit x fun i => p i ∧ q i :=
  (Full.and a b).mono fun _ d e => ⟨d.1 e,d.2 e⟩

theorem AtBit.mono (a : M.AtBit x p) (h : ∀ i, p i → q i) : M.AtBit x q :=
  Full.mono a fun i b e => h i (b e)

theorem AtBit.join (a : M.AtBit x p) (b : M.AtBit (fun i => !(x i)) p) : M.Full p :=
  (Full.and a b).mono fun i h => by cases e : x i <;> simp_all

theorem AtBit.absurd (a : M.AtBit x p) (m : M.Middle x) (h : ∀ i, ¬p i) : False :=
  m.1 (Full.mono a fun i b => by cases e : x i; rfl; exact (h i (b e)).elim)

theorem decide_at (m : M.Middle x) (p : I → Prop) :
    M.AtBit x p ∨ M.AtBit x (fun i => ¬ p i) := by
  classical
  let b i := x i && decide (p i)
  by_cases a : M.Eqv b (fun _ => false)
  · exact Or.inr (Full.mono a fun i h e f => by simp [b,e,f] at h)
  · have k : M.Eqv b x := M.no_chain a m.2 (Full.of_all M fun i => by
      simp [b,Bool.and_comm])
    exact Or.inl (Full.mono k fun i h e => by simpa [b,e] using h)


theorem two_atoms (m : M.Middle x) (n : M.Middle y) :
    M.Full (fun i => x i = y i) ∨ M.Full (fun i => (!(x i)) = y i) := by
  rcases decide_at m (fun i => y i = true) with a|a
  · exact .inl (M.no_chain m.1 n.2
      (Full.mono a fun i h => by cases e : x i <;> simp_all))
  · have r : M.Eqv x (fun i => !(y i)) :=
      M.no_chain m.1 n.flip.2 (Full.mono a fun i h => by cases e : x i <;> simp_all)
    exact .inr (Full.mono r fun i h => by simp [h])

theorem side_unique (m : M.Middle x) (n : M.Middle y) (a : M.Side x) (b : M.Side y) :
    M.Eqv x y := by
  rcases two_atoms m n with e|e
  · exact e
  · exact (M.side_exclusive m a ((e.mono fun _ h => h.symm).side b)).elim

end Classicism.TwoStack.Sentence.Point

namespace Classicism.TwoStack.Sorts.World
open Sentence
variable {W : Indices} {G : Sorts} {X : Type}

/-- Quantification over a ground sort, including a retract of an
existing carrier. -/
def Covers (G : Sorts) (X : Type) : Prop :=
  ∃ (s : G.S) (f : G.D s → X), Function.Surjective f

theorem Covers.all {b : G.Env W → X → Tests W} (c : Covers G X)
    (M : G.World W) (l : Local b) :
    M.holds (Sentence.all b) ↔ ∀ x : Name G W X, M.holds (fun i => b i (x.val i)) := by
  refine ⟨fun h x => M.toPoint.universal h x.val,fun h => ?_⟩
  obtain ⟨s,f,onto⟩ := c
  let d : G.Env W → G.D s → Tests W := fun i a => b i (f a)
  have e : Sentence.all b = Sentence.all d := by
    funext i π
    exact propext ⟨fun ⟨x,t⟩ => by obtain ⟨a,rfl⟩ := onto x; exact ⟨a,t⟩,
      fun ⟨a,t⟩ => ⟨f a,t⟩⟩
  rw [e]
  exact (M.all_names (s := s) (l.map fun p a => p (f a))).mpr fun x => h (act f x)

theorem distinguished (c : Covers G Bool) (M : G.World W) :
    ∃ x : Name G W Bool, M.toPoint.Middle x.val ∧ M.toPoint.Side x.val := by
  have e : ∃ x : Name G W Bool, M.toPoint.Middle x.val := by
    by_contra! h
    obtain ⟨t,s,r⟩ := Tests.third_value W
    have n := (M.toPoint.neg_iff (p := fun _ => Tests.all W (Tests.other W))).mp
      (M.toPoint.valid ⟨t,s,fun _ => r⟩)
    apply n
    apply (c.all M (Local.const (Tests.other W))).mpr
    intro x
    exact (M.toPoint.implication _ _).mpr fun u =>
      (M.toPoint.implication _ _).mpr fun v =>
        (h x ⟨(M.toPoint.apart_iff _ _).mp u,(M.toPoint.apart_iff _ _).mp v⟩).elim
  obtain ⟨x,m⟩ := e
  rcases M.toPoint.side_or x.val with a|a
  · exact ⟨x,m,a⟩
  · exact ⟨act Bool.not x,m.flip,a⟩
end Classicism.TwoStack.Sorts.World
