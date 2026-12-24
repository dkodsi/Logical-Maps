import Classicism.Semantics.TwoStack.Proposals

namespace Classicism.TwoStack.Ground.Setup
open Meta CategoryTheory Sorts Sorts.World

variable {B : Ground} {M : B.Site} {σ τ : Meta.Ty} [LinearOrder (B.X σ)]
variable {U : B.TermName (Binary σ τ)} {x x' c d : B.TermName σ} {y y' : B.TermName τ}
variable {p q : Bit B.sorts B.W} {a b : Index B.sorts B.W} {D : Setup B}

theorem First.change (h : First M p x c) (r : Rel M x x') : First M p x' c :=
  ⟨(laws B σ).trans ((laws B σ).sym r) h.1,
    fun z v => h.2 z ((laws B σ).trans r v)⟩

theorem First.same_code (h : First M p x c) (k : First M q x d)
    (e : M.toPoint.Eqv p.val q.val) : M.toPoint.Eqv c.val d.val := by
  have eq := (Sentence.Point.Full.mono e fun _ f => f.symm)
  have u := (k.2 c h.1)
  have v : M.LexLE p d c := (lex_iff).mp
    (M.toPoint.replace (fun i s => lexTest B.W s (d.val i) (c.val i)) eq (lex_iff.mpr u))
  exact (h.2 d k.1).antisymm v

theorem Proposal.change (s : D.Proposal M U x y) (r : Rel M x x') (t : Rel M y y') :
    D.Proposal M U x' y' := by
  obtain ⟨p,h,c,k,a,w,v⟩ := s
  exact ⟨p,h,c,k.change r,a,w,(laws B τ).trans ((laws B τ).sym t) v⟩

omit [LinearOrder (B.X σ)] in
theorem Listed.value (m : M.toPoint.Middle p.val) (w : D.Listed M U p c a) :
    Rel M (D.result U c a) (D.result U c a) ∧
      M.holds (app (app U c) (D.result U c a)).val := by
  let A := fun t : B.X (Binary σ τ) × B.X σ => available t.1 t.2
  have l := ((U.property.pair c.property).map A).map (D.list.candidates (B.space τ).zero)
  have k := (winner_unique D.indices D.order m l a a w w).1
  exact (M.both_iff _ _).mp k

omit [LinearOrder (B.X σ)] in
theorem Listed.same_result (m : M.toPoint.Middle p.val) (w : D.Listed M U p c a)
    (v : D.Listed M U q d b) (e : M.toPoint.Eqv p.val q.val)
    (f : M.toPoint.Eqv c.val d.val) :
    M.toPoint.Eqv (D.result U c a).val (D.result U d b).val := by
  let T := fun i r s =>
    winner B.W r (D.list.candidates (B.space τ).zero (available (U.val i) s)) (b.val i)
  have v' : D.Listed M U p c b :=
    M.toPoint.replace (x := d.val) (y := c.val) (fun i => T i (p.val i))
      (Sentence.Point.Full.mono f fun _ t => t.symm)
      (M.toPoint.replace (x := q.val) (y := p.val) (fun i r => T i r (d.val i))
        (Sentence.Point.Full.mono e fun _ t => t.symm) v)
  let A := fun t : B.X (Binary σ τ) × B.X σ => available t.1 t.2
  have l := ((U.property.pair c.property).map A).map (D.list.candidates (B.space τ).zero)
  have ab := (winner_unique D.indices D.order m l a b w v').2
  exact (Sentence.Point.Full.and f ab).mono fun i k => congrArg₂
    (fun s n => D.list.pick (B.space τ).zero (available (U.val i) s) n) k.1 k.2

theorem Proposal.unique (s : D.Proposal M U x y) (t : D.Proposal M U x y') : Rel M y y' := by
  obtain ⟨p,⟨m,h⟩,c,k,a,w,r⟩ := s
  obtain ⟨q,⟨n,g⟩,d,l,b,v,u⟩ := t
  have eq := Sentence.Point.side_unique m n h g
  have f := w.same_result m v eq (k.same_code l eq)
  have z : Rel M y (D.result U d b) :=
    M.toPoint.replace (fun i => (B.space τ).same (y.val i)) f r
  exact (laws B τ).trans z ((laws B τ).sym u)

theorem Proposal.sub (s : D.Proposal M U x y) (u : Rel M U U) :
    M.holds (app (app U x) y).val := by
  obtain ⟨p,⟨m,_⟩,c,k,a,w,r⟩ := s
  exact (rel_t.mp (rel_app (rel_app u k.1) r) M (𝟙 M)).mpr (w.value m).2


theorem existence (D : Setup B)
    (rank : ∀ A : B.X σ → Tests B.W, Ranked B.W (· < ·) A)
    (u : Rel M U U) (r : Rel M x x) (v : Rel M y y)
    (g : M.holds (app (app U x) y).val) :
    ∃ z : B.TermName τ, Rel M z z ∧ D.Proposal M U x z := by
  obtain ⟨p,m,h⟩ := distinguished D.bits M
  obtain ⟨c,k⟩ := least_box rank D.indices D.order m
    (x.property.map (B.space σ).test) ⟨x,r⟩
  let A := fun t : B.X (Binary σ τ) × B.X σ => available t.1 t.2
  have e := (rel_t.mp (rel_app (rel_app u k.1) v) M (𝟙 M)).mp g
  obtain ⟨a,w⟩ := D.list.first_index D.indices D.order M p m (B.space τ).zero
    ((U.property.pair c.property).map A) y ((M.both_iff _ _).mpr ⟨v,e⟩)
  have d := (Listed.value (D := D) (U := U) (c := c) (a := a) m w).1
  exact ⟨_,d,p,⟨m,h⟩,c,k,a,w,d⟩

noncomputable def selected (D : Setup B) (U : B.TermName (Binary σ τ)) :
    B.TermName (Binary σ τ) := act D.select U

set_option maxHeartbeats 650000 in
theorem admissible (D : Setup B) (M : B.Site) (U : B.TermName (Binary σ τ)) :
    Rel M (D.selected U) (D.selected U) := by
  apply rel_arr.mpr
  intro N i x x' r
  apply rel_arr.mpr
  intro P j y y' t
  apply rel_t.mpr
  intro Q k
  have u := (r.move j).move k
  have v := t.move k
  let V := transport k (transport j (transport i U))
  exact (D.proposal_iff V (transport k (transport j x)) (transport k y) Q).trans ((Iff.intro
    (fun s => Proposal.change s u v)
    (fun s => Proposal.change s ((laws B σ).sym u) ((laws B τ).sym v))).trans
      (D.proposal_iff V (transport k (transport j x')) (transport k y') Q).symm)

def Serial (U : Dom M (Binary σ τ)) := ∀ x, ∃ y, related U x y

def Functional (U : Dom M (Binary σ τ)) :=
  ∀ x, ∃ y, related U x y ∧ ∀ z, related U x z → y = z

def Sub (S U : Dom M (Binary σ τ)) := ∀ x y, related S x y → related U x y

theorem chooses (D : Setup B) (rank : ∀ A : B.X σ → Tests B.W, Ranked B.W (· < ·) A)
    (u : Rel M U U) (e : Serial (name u)) : Functional (name (D.admissible M U)) := by
  intro x
  obtain ⟨y,h⟩ := e x
  obtain ⟨x,r,rfl⟩ := names x
  obtain ⟨y,v,rfl⟩ := names y
  obtain ⟨z,d,s⟩ := D.existence rank u r v h
  refine ⟨name d,(D.proposal_iff U x z M).mpr s,?_⟩
  intro w g
  obtain ⟨w,t,rfl⟩ := names w
  exact name_eq.mpr (s.unique ((D.proposal_iff U x w M).mp g))

theorem contained (D : Setup B) (u : Rel M U U) :
    Sub (name (D.admissible M U)) (name u) := by
  intro x y h
  obtain ⟨x,_,rfl⟩ := names x
  obtain ⟨y,_,rfl⟩ := names y
  exact ((D.proposal_iff U x y M).mp h).sub u

end Classicism.TwoStack.Ground.Setup
