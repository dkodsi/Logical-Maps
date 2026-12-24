import Classicism.Semantics.TwoStack.Fitelson

/-!
# Incompatible settlements

A current intermediate bit can become either ground bit. Each outcome
is permanent. Taking the proposition that it equals zero refutes .2.
-/
namespace Classicism.TwoStack
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {M : B.Site}

theorem settle {x : Name B.sorts B.W Bool} (m : M.toPoint.Middle x.val) (b : Bool) :
    ∃ (N : B.Site) (h : M ⟶ N), N.toPoint.Eqv (transport h x).val (fun _ => b) := by
  by_contra! no
  let P := fun i => Tests.apart B.W (x.val i) b
  have a : M.holds (Sentence.box P) :=
    (box_iff M P).mpr fun N h =>
      (N.toPoint.apart_iff (transport h x).val (fun _ => b)).mpr (no N h)
  have e : M.toPoint.Eqv x.val (fun _ => !b) := by
    refine (M.toPoint.implication (Sentence.box P)
      (fun i => Tests.equal B.W (x.val i) (!b))).mp ?_ a
    refine M.toPoint.valid ⟨Tests.ident,by simp [Tests.ident,Prog.standard],
      fun i => Tests.box_equal fun r => ?_⟩
    have ne : x.val i ≠ b := by
      intro q
      obtain ⟨t,s,h⟩ := r
      exact Tests.consistent (W := B.W) ⟨t,s,fun π c _ => h π c q⟩
    exact Bool.eq_not_iff.mpr ne
  cases b
  · exact m.2 e
  · exact m.1 e

theorem keep_bit {x : Name B.sorts B.W Bool} {b : Bool}
    (e : M.toPoint.Eqv x.val (fun _ => b)) {N : B.Site} (h : M ⟶ N) :
    N.toPoint.Eqv (transport h x).val (fun _ => b) := by
  let y : Name B.sorts B.W Bool := ⟨_, Local.const b⟩
  have r := M.toPoint.replace (x := x.val) (y := y.val)
    (fun i a => Tests.box B.W (Tests.equal B.W (x.val i) a)) e
    ((box_iff _ (fun i => Tests.equal B.W (x.val i) (x.val i))).mpr
      fun T f => T.toPoint.eq_refl (transport f x).val)
  exact (box_iff _ (fun i => Tests.equal B.W (x.val i) b)).mp r N h

theorem Ground.not_dotTwo (Sig : Signature) (R : B.Site) (c : Covers B.sorts Bool) :
    ¬ (Ground.action Sig R).HoldsAx P.DotTwo.schemaIn := by
  obtain ⟨x,m,_⟩ := distinguished c R
  obtain ⟨U,g,a⟩ := settle (B := B) (x := x) m false
  obtain ⟨V,k,d⟩ := settle (B := B) (x := x) m true
  let q : B.TermName .t :=
    ⟨_,x.property.map fun t => Tests.equal B.W t false⟩
  let p := name (M := R) (x := q) (rel_t.mpr fun _ _ => .rfl)
  intro law
  have t : (action Sig R).HoldsSentence (Term.forall' (σ := .t)
      (Term.imp (Term.dia (Term.box Term.v0)) (Term.box (Term.dia Term.v0)))) :=
    law _ ⟨P.DotTwo.quoted,rfl,rfl⟩
  have A : (action Sig R).IsModel := isModel Sig R
  rw [Premodel.HoldsSentence,Premodel.holds_forall _ A] at t
  specialize t p
  rw [Premodel.holds_imp _ A,Premodel.holds_box _ A,Premodel.holds_dia _ A] at t
  have yes : (action Sig R).Holds (𝟙 R ≫ g) (Term.box Term.v0)
      ((action Sig R).push g (.cons p .nil)) := by
    rw [Premodel.holds_box _ A]
    exact fun r => keep_bit (B := B) (x := transport g x) a r
  have v := t ⟨U,g,yes⟩ k
  rw [Premodel.holds_dia _ A] at v
  obtain ⟨T,r,eq⟩ := v
  have e := keep_bit (B := B) (x := transport k x) d r
  have f : T.toPoint.Eqv (transport r (transport k x)).val (fun _ => false) := eq
  exact Sentence.Point.Full.absurd (Sentence.Point.Full.and e f)
    fun _ h => (by decide : true ≠ false) (h.1.symm.trans h.2)

end Classicism.TwoStack
