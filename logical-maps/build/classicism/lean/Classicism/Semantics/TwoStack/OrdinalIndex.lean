import Classicism.Semantics.TwoStack.Counting
import Classicism.Semantics.TwoStack.ModalChoice

/-!
# The concrete index order ω₁ + 1

The first uncountable ordinal suffices for every type simultaneously.
The set of minima arising from standard programs is countable even
when the ground domain is arbitrarily large.
-/
namespace Classicism.TwoStack
open Cardinal Ordinal

noncomputable section
def omegaOne : Indices where
  O := (Order.succ (ω_ 1)).ToType
  zero := Ordinal.ToType.mk ⟨0,Set.mem_Iio.mpr (Order.lt_succ_iff.mpr (show (0 : Ordinal) ≤ ω_ 1 from bot_le))⟩
  top := Ordinal.ToType.mk ⟨ω_ 1,Set.mem_Iio.mpr (Order.lt_succ _)⟩
  lt := (· < ·)
  noEarlier x := by
    obtain ⟨y,rfl⟩ := Ordinal.ToType.mk.surjective x
    rw [OrderIso.lt_iff_lt]
    exact not_lt_of_ge (show (0 : Ordinal) ≤ y.val from bot_le)
  asymm e := not_lt_of_ge (le_of_lt e)

theorem omegaOne_order : IndexOrder omegaOne := by
  unfold omegaOne
  refine ⟨IsWellFounded.wf,?_,?_,fun a b => lt_trichotomy a b,fun {_ _ _} => lt_trans⟩
  · intro a e
    obtain ⟨y,rfl⟩ := Ordinal.ToType.mk.surjective a
    exact lt_of_le_of_ne (Ordinal.ToType.mk.le_iff_le.mpr (show (0 : Ordinal) ≤ y.val from bot_le)) (Ne.symm e)
  · intro a
    obtain ⟨y,rfl⟩ := Ordinal.ToType.mk.surjective a
    exact not_lt_of_ge (Ordinal.ToType.mk.le_iff_le.mpr (show y.val ≤ ω_ 1 from Order.lt_succ_iff.mp y.property))

theorem omegaOne_size : #omegaOne.O = ℵ_ 1 := by
  change #((Order.succ (ω_ 1)).ToType) = _
  rw [mk_toType,Order.succ_eq_add_one,card_add_one,card_omega,add_one_eq aleph0_lt_aleph_one.le]

theorem small_index (X : Type) [LinearOrder X] [IsWellOrder X (· < ·)] [Countable X] :
    ∃ j : X → omegaOne.O, Function.Injective j ∧
      ∀ x y, x < y → omegaOne.lt (j x) (j y) := by
  have a : typeLT X < (ℵ_ 1).ord := by
    rw [Cardinal.lt_ord,card_type]
    exact lt_of_le_of_lt (mk_le_aleph0_iff.mpr inferInstance) aleph0_lt_aleph_one
  rw [ord_aleph] at a
  have k : typeLT X ≤ typeLT (Order.succ (ω_ 1)).ToType := by
    rw [type_toType]
    exact a.le.trans (Order.le_succ _)
  obtain ⟨f⟩ := type_le_iff.mp k
  exact ⟨f,f.injective,fun _ _ h => f.map_rel_iff.mpr h⟩

end
end Classicism.TwoStack

namespace Classicism.TwoStack
open Sorts Sorts.World Cardinal Meta
noncomputable section

theorem rank_exists {X : Type} (d : X) [LinearOrder X] [IsWellOrder X (· < ·)]
    (A : X → Tests omegaOne) : Nonempty (Ranked omegaOne (· < ·) A) := by
  classical
  let T := {t : Prog omegaOne.O // t.standard omegaOne.top}
  let : Countable T := Word.countable _
  let F (t : T) : Set X := {x | Realizes omegaOne t.val (A x)}
  have wf : WellFounded (α := X) (· < ·) := IsWellFounded.wf
  let first (t : T) := if h : (F t).Nonempty then wf.min _ h else d
  let Y := Set.range first
  have : Countable Y := Set.countable_coe_iff.mpr (Set.countable_range first)
  obtain ⟨j,inj,less⟩ := small_index Y
  let read := Function.extend j Subtype.val (fun _ => d)
  have key (x : Y) : read (j x) = x.val := inj.extend_apply _ _ _
  refine ⟨⟨read,Set.range j,?_,?_,?_⟩⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
    rw [key,key] at h
    exact less x y h
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ h
    rw [key,key] at h
    exact congrArg j (Subtype.ext h)
  · intro t st y h
    let u : T := ⟨t,st⟩
    let x : Y := ⟨first u,u,rfl⟩
    refine ⟨j x,⟨x,rfl⟩,?_⟩
    rw [key]
    have e : (F u).Nonempty := ⟨y,h⟩
    have a : x.val = wf.min _ e := dif_pos e
    rw [a]
    exact ⟨wf.min_mem (F u) e,wf.not_lt_min (F u) (show y ∈ F u from h)⟩

theorem ranks {X : Type} (d : X) : ∃ _ : LinearOrder X,
    ∀ A : X → Tests omegaOne, Nonempty (Ranked omegaOne (· < ·) A) := by
  let _ := IsWellOrder.linearOrder (WellOrderingRel (α := X))
  have : IsWellOrder X (· < ·) := inferInstanceAs (IsWellOrder X WellOrderingRel)
  exact ⟨inferInstance,fun A => rank_exists d A⟩

def catalogue : Catalogue omegaOne :=
  let h := Word.enumerated omegaOne.top
    (show ℵ₀ ≤ #omegaOne.O by rw [omegaOne_size]; exact aleph0_lt_aleph_one.le)
  ⟨h.choose,h.choose_spec⟩

end
end Classicism.TwoStack
