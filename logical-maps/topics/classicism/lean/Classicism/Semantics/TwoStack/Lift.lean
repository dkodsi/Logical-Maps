import Classicism.Semantics.TwoStack.Embeddings

/-!
# Carrying a counterexample to every type

An element in the image of the code sort receives the row of its code.
Everything else receives the empty row. Equality of rows is an equivalence
relation, and on the image it is exactly the old equivalence. This avoids
choosing a distinguished class or defining an inverse on the other elements.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {M : B.Site} {σ τ : Ty}

abbrev Binary (σ τ : Ty) := σ ⇒ (τ ⇒ RTy.t)

def related (U : Dom M (Binary σ τ)) (x : Dom M σ) (y : Dom M τ) : Prop :=
  trueAt (ap (ap U x) y)

def Chooses (U : Dom M (Binary σ σ)) (F : Dom M (σ ⇒ RTy.t)) : Prop :=
  ∀ x, ∃ y, related U x y ∧ trueAt (ap F y) ∧
    ∀ z, related U x z ∧ trueAt (ap F z) → y = z

def Obstruction (M : B.Site) (σ : Ty) : Prop :=
  ∃ U : Dom M (Binary σ σ), Equivalence (related U) ∧ ∀ F, ¬ Chooses U F

namespace Copy
variable (C : B.Copy σ)

def row (U : Dom M (Binary .e .e)) (x : Dom M σ) : Set (Dom M .e) :=
  {z | ∃ u, C.toFun M u = x ∧ related U u z}

private def entry (f : B.X (Binary .e .e)) (x : B.X σ) (z : B.E) : Tests B.W :=
  B.neg (Tests.all B.W fun u =>
    Tests.imp B.W ((B.space σ).same (C.put u) x) (B.neg (f u z)))

private theorem entry_iff {f : B.TermName (Binary .e .e)} (a : Rel M f f)
    {x : B.TermName σ} (b : Rel M x x) (z : B.TermName .e) :
    M.holds (fun i => C.entry (f.val i) (x.val i) (z.val i)) ↔
      name (rel_e_refl M z) ∈ C.row (name a) (name b) := by
  let T (p : (B.X (Binary .e .e) × B.X σ) × B.E) (u : B.E) :=
    Tests.imp B.W ((B.space σ).same (C.put u) p.1.2) (B.neg (p.1.1 u p.2))
  have l := ((f.property.pair x.property).pair z.property).map T
  refine (M.toPoint.neg_iff (p := Sentence.all (fun i => T ((f.val i,x.val i),z.val i)))).trans ?_
  refine (not_congr (forall_iff (M := M) (σ := .e) l)).trans (not_forall.trans ?_)
  constructor
  · rintro ⟨u,h⟩
    let v := rel_e_refl M u
    refine ⟨name v,?_⟩
    let A := fun i => (B.space σ).same (C.put (u.val i)) (x.val i)
    let D : Sentence B.W B.Param := fun i => f.val i (u.val i) (z.val i)
    change ¬M.holds (Sentence.imp A (Sentence.neg D)) at h
    have r := Classical.not_imp.mp (fun a => h ((M.toPoint.implication A (Sentence.neg D)).mpr a))
    exact ⟨name_eq.mpr r.1, Classical.byContradiction fun e => r.2 (M.toPoint.neg_iff.mpr e)⟩
  · rintro ⟨u,h,e⟩
    obtain ⟨u,d,rfl⟩ := names u
    refine ⟨u,fun k => ?_⟩
    exact (M.toPoint.neg_iff (p := fun i => f.val i (u.val i) (z.val i))).mp
      ((M.toPoint.implication _ _).mp k (name_eq.mp h)) e


private def compareRows (f : B.X (Binary .e .e)) (x y : B.X σ) : Tests B.W :=
  Tests.all B.W fun z => B.iffTest (C.entry f x z) (C.entry f y z)

private theorem compare_iff {f : B.TermName (Binary .e .e)} (a : Rel M f f)
    {x y : B.TermName σ} (b : Rel M x x) (c : Rel M y y) :
    M.holds (fun i => C.compareRows (f.val i) (x.val i) (y.val i)) ↔
      C.row (name a) (name b) = C.row (name a) (name c) := by
  let T (p : (B.X (Binary .e .e) × B.X σ) × B.X σ) (z : B.E) :=
    B.iffTest (C.entry p.1.1 p.1.2 z) (C.entry p.1.1 p.2 z)
  refine (forall_iff (M := M) (σ := .e)
    (((f.property.pair x.property).pair y.property).map T)).trans ?_
  refine Iff.trans (b := ∀ z : B.TermName .e,
    name (rel_e_refl M z) ∈ C.row (name a) (name b) ↔
    name (rel_e_refl M z) ∈ C.row (name a) (name c)) (forall_congr' fun z => ?_) ?_
  · let p : Sentence B.W B.Param := fun i => C.entry (f.val i) (x.val i) (z.val i)
    let q : Sentence B.W B.Param := fun i => C.entry (f.val i) (y.val i) (z.val i)
    open Sentence in
      change M.holds (Sentence.neg (imp (imp p q) (Sentence.neg (imp q p)))) ↔ _
    refine Iff.trans ?_ (iff_congr (C.entry_iff a b z) (C.entry_iff a c z))
    rw [Sentence.Point.neg_iff,M.toPoint.implication,Sentence.Point.neg_iff,
      M.toPoint.implication p q,M.toPoint.implication q p]
    change (¬((M.holds p → M.holds q) → ¬(M.holds q → M.holds p))) ↔ (M.holds p ↔ M.holds q)
    tauto
  · refine ⟨fun h => Set.ext fun z => ?_, fun h _ => by rw [h]⟩
    obtain ⟨z,_,rfl⟩ := names z
    exact h z


theorem extend (U : Dom M (Binary .e .e)) :
    ∃ V : Dom M (Binary σ σ), ∀ x y, related V x y ↔ C.row U x = C.row U y := by
  obtain ⟨f,a,rfl⟩ := names U
  let v : B.TermName (Binary σ σ) := act C.compareRows f
  have h : Rel M v v := by
    apply rel_arr.mpr
    intro N g x x' b
    apply rel_arr.mpr
    intro T j y y' c
    apply rel_t.mpr
    intro L k
    have d := (a.move g).move j |>.move k
    have e := (b.move j).move k
    have r := c.move k
    have xx := (laws B σ).trans e ((laws B σ).sym e)
    have yy := (laws B σ).trans r ((laws B σ).sym r)
    have xx' := (laws B σ).trans ((laws B σ).sym e) e
    have yy' := (laws B σ).trans ((laws B σ).sym r) r
    exact (C.compare_iff d xx yy).trans ((iff_of_eq (congrArg₂
      (fun u w => C.row (name d) u = C.row (name d) w)
        (name_eq.mpr e) (name_eq.mpr r))).trans (C.compare_iff d xx' yy').symm)
  refine ⟨name h,fun x y => ?_⟩
  obtain ⟨_,b,rfl⟩ := names x
  obtain ⟨_,c,rfl⟩ := names y
  exact C.compare_iff a b c

theorem restrict (S : Dom M (σ ⇒ RTy.t)) :
    ∃ F : Dom M (Ty.e ⇒ RTy.t), ∀ u, trueAt (ap F u) ↔ trueAt (ap S (C.toFun M u)) := by
  obtain ⟨s,a,rfl⟩ := names S
  let t : B.TermName (Ty.e ⇒ RTy.t) := act (fun f u => f (C.put u)) s
  have h : Rel M t t :=
    rel_arr.mpr fun N g x y e => rel_arr.mp a N g _ _ ((C.exactRel N x y).mpr e)
  refine ⟨name h,fun u => ?_⟩
  obtain ⟨_,_,rfl⟩ := names u
  rfl


include C in
theorem obstruction (h : Obstruction M .e) : Obstruction M σ := by
  obtain ⟨U,E,bad⟩ := h
  obtain ⟨V,H⟩ := C.extend U
  have row_code (x z : Dom M .e) : z ∈ C.row U (C.toFun M x) ↔ related U x z := by
    refine ⟨?_, fun e => ⟨x,rfl,e⟩⟩
    rintro ⟨y,h,e⟩
    exact C.injective M h ▸ e
  have code (x y : Dom M .e) :
      related V (C.toFun M x) (C.toFun M y) ↔ related U x y := by
    rw [H]
    constructor
    · intro a
      apply (row_code x y).mp
      rw [a]
      exact (row_code y y).mpr (E.refl y)
    · intro e
      ext z
      rw [row_code,row_code]
      exact ⟨E.trans (E.symm e), E.trans e⟩
  refine ⟨V,⟨fun x => (H x x).mpr rfl,fun {x y} a => (H y x).mpr ((H x y).mp a).symm,
    fun {x y z} a b => (H x z).mpr (((H x y).mp a).trans ((H y z).mp b))⟩,?_⟩
  intro S chosen
  obtain ⟨F,f⟩ := C.restrict S
  apply bad F
  intro x
  obtain ⟨y,e,s,uniq⟩ := chosen (C.toFun M x)
  have mem := (row_code x x).mpr (E.refl x)
  rw [(H _ _).mp e] at mem
  obtain ⟨u,rfl,_⟩ := mem
  exact ⟨u,(code x u).mp e,(f u).mpr s,fun z a =>
    C.injective M (uniq _ ⟨(code _ _).mpr a.1,(f z).mp a.2⟩)⟩

end Copy

theorem obstruction_at_all_types (j : B.E ↪ Set B.W.O) (h : Obstruction M .e) (σ : Ty) :
    Obstruction M σ := (copy j σ).obstruction h

end Classicism.TwoStack.Ground
