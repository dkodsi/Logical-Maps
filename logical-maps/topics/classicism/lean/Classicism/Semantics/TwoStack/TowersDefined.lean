import Classicism.Semantics.TwoStack.Closure

/-!
# The union of towers is definable

Expand the tower conditions into logical operations on fields. The
well-order clause ranges over local predicate names. In particular
it does not quantify over the external powerset of the domain.
-/
namespace Classicism.TwoStack.Codes
open Sorts Sorts.World
variable {W : Indices} {G : Sorts} {X E P : Type} [LinearOrder X]
variable (C : Codes W X E) (M : G.World W)

theorem chain_def (c : Covers G X) :
    M.Defined (fun f : Family G W X => (C.system M).Chain (M.field f)) := by
  unfold Coding.Chain
  apply Defined.all_el c
  apply Defined.imp
  · exact Defined.member_var M Prod.fst Prod.snd
  apply Defined.all_el c
  apply Defined.imp
  · exact Defined.member_var M (Prod.fst ∘ Prod.fst) Prod.snd
  apply Defined.imp
  · exact (Defined.eq M (Prod.snd ∘ Prod.fst) Prod.snd).neg
  exact (Defined.lt M (Prod.snd ∘ Prod.fst) Prod.snd).or (Defined.lt M Prod.snd (Prod.snd ∘ Prod.fst))

theorem least_def (c : Covers G X) :
    M.Defined (fun f : Family G W X => ∃ x, (C.system M).Least (M.field f) x) := by
  unfold Coding.Least
  apply Defined.ex_el c
  apply Defined.and
  · exact Defined.member_var M Prod.fst Prod.snd
  apply Defined.all_el c
  apply Defined.imp
  · exact Defined.member_var M (Prod.fst ∘ Prod.fst) Prod.snd
  exact (Defined.eq M (Prod.snd ∘ Prod.fst) Prod.snd).neg.imp
    (Defined.lt M (Prod.snd ∘ Prod.fst) Prod.snd)

theorem well_def (c : Covers G X) (powers : Covers G (X → Tests W)) :
    M.Defined (fun f : Family G W X => ∀ S, (C.system M).definable S →
      S ⊆ M.field f → S.Nonempty → ∃ x, (C.system M).Least S x) := by
  suffices h : M.Defined (fun f : Family G W X => ∀ g : Family G W X,
      (∀ x, x ∈ M.field g → x ∈ M.field f) → (∃ x, x ∈ M.field g) →
        ∃ x, (C.system M).Least (M.field g) x) by
    refine h.iff fun f => ⟨?_,?_⟩
    · rintro r _ ⟨g,rfl⟩ sub e
      exact r g (fun _ h => sub h) e
    · exact fun r g k => r _ ⟨g,rfl⟩ (fun {_} => k _)
  apply Defined.all powers
  apply Defined.imp
  · apply Defined.all_el c
    exact (Defined.member_var M (Prod.snd ∘ Prod.fst) Prod.snd).imp
      (Defined.member_var M (Prod.fst ∘ Prod.fst) Prod.snd)
  apply Defined.imp
  · apply Defined.ex_el c
    exact Defined.member_var M (Prod.snd ∘ Prod.fst) Prod.snd
  exact (C.least_def M c).pull Prod.snd

theorem member_code (z : P → E) (x : P → X) :
    M.Defined (fun p : Name G W P => M.el (act x p) ∈ C.coded M (M.el (act z p))) :=
  Defined.test M (fun t => C.entry (z t) (x t))


theorem step_def (c : Covers G X) (d : Covers G E) (A : Family G W E) :
    M.Defined (fun f : Family G W X => ∀ x ∈ M.field f,
      ∃ z ∈ M.field A, C.coded M z = (C.system M).Below (M.field f) x ∧
        M.eltMap C.length z = x) := by
  apply Defined.all_el c
  apply Defined.imp
  · exact Defined.member_var M Prod.fst Prod.snd
  apply Defined.ex_el d
  apply Defined.and
  · exact Defined.member M A Prod.snd
  apply Defined.and
  · refine Defined.iff (P := fun p => ∀ y, y ∈ C.coded M (M.el (act Prod.snd p)) ↔
      y ∈ M.field (act (Prod.fst ∘ Prod.fst) p) ∧
        M.before y (M.el (act (Prod.snd ∘ Prod.fst) p))) ?_ (fun _ => Set.ext_iff.symm)
    apply Defined.all_el c
    apply Defined.equiv
    · exact C.member_code M (Prod.snd ∘ Prod.fst) Prod.snd
    exact (Defined.member_var M (Prod.fst ∘ Prod.fst ∘ Prod.fst) Prod.snd).and
      (Defined.lt M Prod.snd (Prod.snd ∘ Prod.fst ∘ Prod.fst))
  exact Defined.eq M (C.length ∘ Prod.snd) (Prod.snd ∘ Prod.fst)

theorem tower_def (c : Covers G X) (d : Covers G E) (p : Covers G (X → Tests W))
    (A : Family G W E) : M.Defined (fun f : Family G W X =>
      (C.system M).Tower (M.field A) (M.field f)) :=
  ((C.chain_def M c).and ((C.well_def M c p).and (C.step_def M c d A))).iff
    fun f => ⟨fun h => ⟨⟨f,rfl⟩,h.1,h.2.1,h.2.2⟩,fun h => ⟨h.chain,h.least,h.step⟩⟩

theorem all_def (c : Covers G X) (d : Covers G E) (p : Covers G (X → Tests W))
    (A : Family G W E) : (C.system M).definable ((C.system M).All (M.field A)) := by
  apply C.define
  refine Defined.iff (P := fun x => ∃ f : Family G W X,
    (C.system M).Tower (M.field A) (M.field f) ∧ M.el x ∈ M.field f) ?_ ?_
  · apply Defined.ex p
    exact ((C.tower_def M c d p A).pull Prod.snd).and (Defined.member_var M Prod.snd Prod.fst)
  · intro x
    refine ⟨fun ⟨f,t,h⟩ => ⟨_,t,h⟩,?_⟩
    rintro ⟨S,t,h⟩
    obtain ⟨f,rfl⟩ := t.defined
    exact ⟨f,t,h⟩

theorem omission (c : Covers G X) (d : Covers G E) (p : Covers G (X → Tests W))
    (w : Covers G W.O) (bits : Covers G Bool) (L : Catalogue W) (x : X)
    (thin : Thin W X) (A : Family G W E) :
    ¬ (C.system M).Selected (M.field A) :=
  Coding.no_selector (C.laws M c w bits L x thin) (C.all_def M c d p A)

end Classicism.TwoStack.Codes
