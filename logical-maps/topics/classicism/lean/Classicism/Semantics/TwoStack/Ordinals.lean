import Classicism.Semantics.TwoStack.Positive
import Classicism.Semantics.TwoStack.CodeEquality

/-!
# The individual carrier

An individual is a table of tests of length strictly below ω₂.
Regularity bounds the lists. Each individual fits into a subset of
the token indices, without a continuum hypothesis.
-/
namespace Classicism.TwoStack
open Cardinal Ordinal Sorts Sorts.World

noncomputable section

abbrev Height := (Order.succ (ℵ_ 1)).ord.ToType

abbrev Code := Σ b : Height, Set.Iio b → Tests omegaOne

def zeroHeight : Height :=
  Ordinal.ToType.mk ⟨0,Set.mem_Iio.mpr (by
    apply Cardinal.lt_ord.mpr
    rw [Ordinal.card_zero]
    exact lt_of_le_of_lt bot_le (Order.lt_succ _))⟩

def tables : Codes omegaOne Height Code where
  length z := z.1
  read z x := if h : x < z.1 then z.2 ⟨x,h⟩ else Tests.absurd omegaOne
  write F b := ⟨b,fun x => F x.val⟩
  size _ _ := rfl
  eval _ _ _ e := dif_pos e

def firstCode : Code := tables.write (fun _ => Tests.absurd omegaOne) zeroHeight

theorem thin : Thin omegaOne Height := by
  intro f
  by_contra! h
  have e : Order.cof Height ≤ #omegaOne.O :=
    (Order.cof_le (s := Set.range f) (fun x => by
      obtain ⟨i,a⟩ := h x
      exact ⟨f i,⟨i,rfl⟩,a⟩)).trans Cardinal.mk_range_le
  rw [← cof_type,type_toType,(isRegular_succ aleph0_lt_aleph_one.le).cof_ord,omegaOne_size] at e
  exact (not_le.mpr (Order.lt_succ _)) e

theorem stack_size : #(Stack omegaOne.O) ≤ ℵ_ 1 := by
  let decode := fun l : Word.Tape omegaOne.O =>
    match l.foldr (Word.run omegaOne.top) [] with
    | Sum.inr π :: _ => π
    | _ => Stack.bot false
  have onto : Function.Surjective decode := by
    intro π
    obtain ⟨w,e⟩ := Word.stack omegaOne.top π
    exact ⟨w,by simp [decode,e]⟩
  refine (mk_le_of_surjective onto).trans ?_
  rw [← omegaOne_size]
  exact Word.size (by rw [omegaOne_size]; exact aleph0_lt_aleph_one.le)

theorem code_size : #Code ≤ #(Set omegaOne.O) := by
  rw [mk_set,omegaOne_size,mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  have h : #Height = Order.succ (ℵ_ 1) := (mk_toType _).trans (card_ord _)
  have k : ℵ₀ ≤ (ℵ_ 1 : Cardinal.{0}) := aleph0_lt_aleph_one.le
  have : Nonempty Height := ⟨zeroHeight⟩
  rw [h]
  apply (mul_le_mul' (Order.succ_le_iff.mpr (Cardinal.cantor (ℵ_ 1))) _).trans
  · exact (mul_eq_self (k.trans (Cardinal.cantor _).le)).le
  · apply ciSup_le
    intro b
    have e := Cardinal.mk_Iio_lt b (by rw [h,type_toType])
    rw [h] at e
    have a : #(Set.Iio b) ≤ ℵ_ 1 := Order.lt_succ_iff.mp e
    change #(Set.Iio b → Set (Stack omegaOne.O)) ≤ _
    rw [← Cardinal.power_def,mk_set,← Cardinal.power_mul]
    exact power_le_power_left two_ne_zero
      ((mul_le_mul' stack_size a).trans (mul_eq_self k).le)

end
end Classicism.TwoStack
