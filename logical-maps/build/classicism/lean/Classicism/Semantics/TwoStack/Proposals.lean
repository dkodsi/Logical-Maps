import Classicism.Semantics.TwoStack.Lex
import Classicism.Semantics.TwoStack.Negative

/-!
# One uniform rule for selecting from a relation

The proposal uses three witnesses. These are the distinguished coordinate,
the least raw code for the input, and the first successful list index.
Only existence and uniqueness at each world are needed. Nothing requires
an actual choice of these witnesses that commutes with the arrows.
-/
namespace Classicism.TwoStack.Sorts.World
open Sentence
variable {G : Sorts} {W : Indices} {M : G.World W} {X : Type}

def existsTest (W : Indices) (f : X → Tests W) : Tests W :=
  Tests.imp W (Tests.all W fun x => Tests.imp W (f x) (Tests.absurd W)) (Tests.absurd W)

theorem existsTest_iff (c : Covers G X) {f : G.Env W → X → Tests W} (l : Local f) :
    M.holds (fun i => existsTest W (f i)) ↔
      ∃ x : Name G W X, M.holds (fun i => f i (x.val i)) := by
  let T := fun (u : X → Tests W) x => Tests.imp W (u x) (Tests.absurd W)
  refine (M.toPoint.neg_iff (p := Sentence.all (fun i => T (f i)))).trans ?_
  refine (not_congr (c.all M (l.map T))).trans (not_forall.trans ?_)
  exact exists_congr fun _ => (not_congr (M.toPoint.neg_iff)).trans not_not

def bitTest (W : Indices) (p : Bool) : Tests W :=
  both W (Tests.apart W p false) (both W (Tests.apart W p true) (Tests.side W p))

theorem bit_iff (p : Bit G W) :
    M.holds (fun i => bitTest W (p.val i)) ↔
      M.toPoint.Middle p.val ∧ M.toPoint.Side p.val :=
  (M.both_iff _ _).trans ((and_congr (M.toPoint.apart_iff _ _)
    ((M.both_iff _ _).trans (and_congr (M.toPoint.apart_iff _ _) Iff.rfl))).trans and_assoc.symm)

end Classicism.TwoStack.Sorts.World

namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World

structure Setup (B : Ground) where
  bits : Covers B.sorts Bool
  indices : Covers B.sorts B.W.O
  order : IndexOrder B.W
  list : Catalogue B.W

variable {B : Ground} {σ τ : Meta.Ty} {M : B.Site}

theorem covers (B : Ground) (σ : Meta.Ty) : Covers B.sorts (B.X σ) :=
  ⟨.inl σ,id,Function.surjective_id⟩

namespace Setup
variable (D : Setup B)

noncomputable def available (U : B.X (Binary σ τ)) (c : B.X σ) (y : B.X τ) :=
  both B.W ((B.space τ).same y y) (U c y)

noncomputable def testIndex (U : B.X (Binary σ τ)) (c : B.X σ)
    (p : Bool) (y : B.X τ) (a : B.W.O) :=
  let A := available U c
  let d := (B.space τ).zero
  both B.W (winner B.W p (D.list.candidates d A) a)
    ((B.space τ).same y (D.list.pick d A a))

variable [LinearOrder (B.X σ)]

noncomputable def testCode (U : B.X (Binary σ τ)) (x : B.X σ) (y : B.X τ)
    (p : Bool) (c : B.X σ) :=
  both B.W (firstTest B.W p ((B.space σ).test x) c)
    (existsTest B.W (D.testIndex U c p y))

noncomputable def testBit (U : B.X (Binary σ τ)) (x : B.X σ) (y : B.X τ) (p : Bool) :=
  both B.W (bitTest B.W p) (existsTest B.W (D.testCode U x y p))

noncomputable def select (U : B.X (Binary σ τ)) (x : B.X σ) (y : B.X τ) :=
  existsTest B.W (D.testBit U x y)

variable (U : B.TermName (Binary σ τ)) (x : B.TermName σ) (y : B.TermName τ)

def First (M : B.Site) (p : Bit B.sorts B.W) (x c : B.TermName σ) :=
  M.IsFirst p (fun i => (B.space σ).test (x.val i)) c

def Listed (M : B.Site) (U : B.TermName (Binary σ τ)) (p : Bit B.sorts B.W)
    (c : B.TermName σ) (a : Index B.sorts B.W) :=
  M.holds (fun i => winner B.W (p.val i)
    (D.list.candidates (B.space τ).zero (available (U.val i) (c.val i))) (a.val i))

noncomputable def result (U : B.TermName (Binary σ τ)) (c : B.TermName σ)
    (a : Index B.sorts B.W) : B.TermName τ :=
  ⟨fun i => D.list.pick (B.space τ).zero (available (U.val i) (c.val i)) (a.val i),
    ((U.property.pair c.property).pair a.property).map fun t =>
      D.list.pick (B.space τ).zero (available t.1.1 t.1.2) t.2⟩

def Proposal (M : B.Site) (U : B.TermName (Binary σ τ)) (x : B.TermName σ)
    (y : B.TermName τ) :=
  ∃ p : Bit B.sorts B.W, (M.toPoint.Middle p.val ∧ M.toPoint.Side p.val) ∧
    ∃ c, First M p x c ∧ ∃ a, D.Listed M U p c a ∧ Rel M y (D.result U c a)


theorem proposal_iff (M : B.Site) :
    M.holds (fun i => D.select (U.val i) (x.val i) (y.val i)) ↔ D.Proposal M U x y := by
  have e := (U.property.pair x.property).pair y.property
  let T := fun t : (B.X (Binary σ τ) × B.X σ) × B.X τ => D.testBit t.1.1 t.1.2 t.2
  refine (existsTest_iff D.bits (e.map T)).trans (exists_congr fun p => ?_)
  refine (M.both_iff _ _).trans (and_congr (bit_iff p) ?_)
  let C := fun t : ((B.X (Binary σ τ) × B.X σ) × B.X τ) × Bool =>
    D.testCode t.1.1.1 t.1.1.2 t.1.2 t.2
  refine (existsTest_iff (covers B σ) ((e.pair p.property).map C)).trans (exists_congr fun c => ?_)
  refine (M.both_iff _ _).trans (and_congr
    (first_iff (p := p) (x := c) (covers B σ) (x.property.map (B.space σ).test)) ?_)
  let I := fun t : ((B.X (Binary σ τ) × B.X σ) × Bool) × B.X τ =>
    D.testIndex t.1.1.1 t.1.1.2 t.1.2 t.2
  have w := ((U.property.pair c.property).pair p.property).pair y.property
  exact (existsTest_iff D.indices (w.map I)).trans (exists_congr fun _ => M.both_iff _ _)

end Setup
end Classicism.TwoStack.Ground
