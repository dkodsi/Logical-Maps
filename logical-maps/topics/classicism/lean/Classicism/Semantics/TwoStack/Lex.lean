import Classicism.Semantics.TwoStack.Rank

/-!
# Least representatives

Compare first at the distinguished bit. In a tie compare at its complement.
A ranked family of boxed candidates contains a least element, and its least
element is least in the whole class.
-/
namespace Classicism.TwoStack.Sorts.World
open Sentence
variable {W : Indices} {G : Sorts} {M : G.World W} {p : Bit G W}
variable {X : Type} [LinearOrder X] {x y z : Name G W X}

def LexLE (M : G.World W) (p : Bit G W) (x y : Name G W X) : Prop :=
  M.toPoint.AtBit p.val (fun i => x.val i ≤ y.val i) ∧
    (M.toPoint.AtBit p.val (fun i => x.val i = y.val i) →
      M.toPoint.AtBit (fun i => !(p.val i)) (fun i => x.val i ≤ y.val i))

theorem LexLE.antisymm (a : M.LexLE p x y) (b : M.LexLE p y x) :
    M.toPoint.Eqv x.val y.val := by
  have e := (a.1.and b.1).mono fun _ t => le_antisymm t.1 t.2
  exact e.join (((a.2 e).and (b.2 (e.mono fun _ h => h.symm))).mono fun _ t =>
    le_antisymm t.1 t.2)

theorem LexLE.below (a : M.LexLE p x y)
    (b : M.toPoint.Full (fun i => ¬ z.val i < y.val i)) : M.LexLE p x z := by
  have d := b.mono fun _ h => le_of_not_gt h
  have k := a.1.and (d.atBit p.val)
  refine ⟨k.mono fun _ t => t.1.trans t.2, fun e => ?_⟩
  have u := (k.and e).mono fun _ t => le_antisymm t.1.1 (t.1.2.trans (le_of_eq t.2.symm))
  exact ((a.2 u).and (d.atBit _)).mono fun _ t => t.1.trans t.2

def lexTest (W : Indices) (p : Bool) (x y : X) :=
  both W (Tests.check W (p = true → x ≤ y))
    (Tests.imp W (Tests.check W (p = true → x = y))
      (Tests.check W ((!p) = true → x ≤ y)))

theorem lex_iff :
    M.holds (fun i => lexTest W (p.val i) (x.val i) (y.val i)) ↔ M.LexLE p x y :=
  (M.both_iff _ _).trans (and_congr Iff.rfl (M.toPoint.implication _ _))

variable {A : G.Env W → X → Tests W}

def IsFirst (M : G.World W) (p : Bit G W) (A : G.Env W → X → Tests W) (x : Name G W X) :=
  M.holds (Sentence.box (fun i => A i (x.val i))) ∧
    ∀ y : Name G W X, M.holds (Sentence.box (fun i => A i (y.val i))) → M.LexLE p x y

def firstTest (W : Indices) (p : Bool) (A : X → Tests W) (x : X) :=
  both W (Tests.box W (A x)) (Tests.all W fun y =>
    Tests.imp W (Tests.box W (A y)) (lexTest W p x y))

theorem first_iff (c : Covers G X) (l : Local A) :
    M.holds (fun i => firstTest W (p.val i) (A i) (x.val i)) ↔ M.IsFirst p A x := by
  let T (u : (Bool × (X → Tests W)) × X) (y : X) :=
    Tests.imp W (Tests.box W (u.1.2 y)) (lexTest W u.1.1 u.2 y)
  refine (M.both_iff _ _).trans (and_congr Iff.rfl ?_)
  exact (c.all M (((p.property.pair l).pair x.property).map T)).trans
    (forall_congr' fun _ => (M.toPoint.implication _ _).trans (imp_congr_right fun _ => lex_iff))


variable (R : ∀ F : X → Tests W, Ranked W (· < ·) F)

def shortlist (F : X → Tests W) (a : W.O) :=
  both W (Tests.box W (F ((R F).out a))) (Tests.check W ((R F).live a))

def output (l : Local A) (a : Index G W) : Name G W X :=
  ⟨fun i => (R (A i)).out (a.val i), (l.pair a.property).map fun u => (R u.1).out u.2⟩

theorem short_iff (a : Index G W) :
    M.Member (fun i => shortlist R (A i)) a ↔
      M.holds (Sentence.box (fun i => A i ((R (A i)).out (a.val i)))) ∧
        M.toPoint.Full (fun i => (R (A i)).live (a.val i)) :=
  M.both_iff _ _

private theorem output_le (l : Local A) {a b : Index G W}
    (u : M.toPoint.Full (fun i => (R (A i)).live (a.val i)))
    (v : M.toPoint.Full (fun i => (R (A i)).live (b.val i)))
    (h : M.toPoint.AtBit p.val (fun i => ¬W.lt (b.val i) (a.val i))) :
    M.toPoint.AtBit p.val (fun i => (output R l a).val i ≤ (output R l b).val i) :=
  (h.and ((u.and v).atBit p.val)).mono fun i t =>
    le_of_not_gt fun e => t.1 ((R (A i)).strict t.2.2 t.2.1 e)

include R in
theorem least_box (c : Covers G W.O) (o : IndexOrder W) (m : M.toPoint.Middle p.val)
    (l : Local A) (ne : ∃ x : Name G W X, M.holds (Sentence.box (fun i => A i (x.val i)))) :
    ∃ x, M.IsFirst p A x := by
  let F := fun i => shortlist R (A i)
  have f := l.map (shortlist R)
  obtain ⟨z,hz⟩ := ne
  obtain ⟨j,t,r,_⟩ := Ranked.earlier c R l z hz
  obtain ⟨a,w⟩ := winner_exists c o m f ⟨j,(short_iff R j).mpr ⟨t,r⟩⟩
  let q := act Bool.not p
  have s := (p.property.pair f).map fun u => bestTest W u.1 u.2
  have v := (best_iff (p := q) c m.flip s a).mp w
  have best := (best_iff c m f a).mp v.1
  obtain ⟨mem,live⟩ := (short_iff R a).mp best.1
  refine ⟨output R l a,mem,?_⟩
  intro y hy
  obtain ⟨b,tb,lb,ub⟩ := Ranked.earlier c R l y hy
  have mb : M.Member F b := (short_iff R b).mpr ⟨tb,lb⟩
  have h := (no_earlier m b a).mpr (best.2 b mb)
  refine LexLE.below (y := output R l b) ⟨output_le R l live lb h,?_⟩ ub
  intro eq
  have ab := (eq.and ((live.and lb).atBit p.val)).mono fun i t =>
    (R (A i)).faithful t.2.1 t.2.2 t.1
  have bFirst : M.Best p F b := by
    refine ⟨mb,fun u e eu => best.2 u e ?_⟩
    exact (Point.AtBit.and eu ab).mono fun _ d => d.2.symm ▸ d.1
  have k := v.2 b ((best_iff c m f b).mpr bFirst)
  exact output_le (p := q) R l live lb ((no_earlier m.flip b a).mpr k)

end Classicism.TwoStack.Sorts.World
