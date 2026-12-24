import Classicism.Semantics.TwoStack.Machine
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Counting programs

A prefix word can be decoded by a right fold. The only letters carrying
an index are the three nonstandard instructions. The top constant receives
a separate numerical opcode.
-/
namespace Classicism.TwoStack
open Cardinal
variable {O : Type}

namespace Word

abbrev Tape (O : Type) := List (ℕ ⊕ O)
abbrev Store (O : Type) := List (Prog O ⊕ Stack O)

def run (top : O) : (ℕ ⊕ O) → Store O → Store O
  | .inl 0, .inl t :: .inl s :: l => .inl (.app t s) :: l
  | .inl 1, .inl t :: l => .inl (.lam t) :: l
  | .inl 2, .inr π :: l => .inl (.kont π) :: l
  | .inl 3, .inl t :: .inr π :: l => .inr (.push t π) :: l
  | .inl 4, l => .inl .cc :: l
  | .inl 5, l => .inl (.halt false) :: l
  | .inl 6, l => .inl (.halt true) :: l
  | .inl 7, l => .inl .maj :: l
  | .inl 8, l => .inl .lim :: l
  | .inl 9, l => .inl (.cst top) :: l
  | .inl 10, l => .inr (.bot false) :: l
  | .inl 11, l => .inr (.bot true) :: l
  | .inl 12, .inl (.cst a) :: l => .inl (.token a) :: l
  | .inl 13, .inl (.cst a) :: l => .inl (.tester a) :: l
  | .inl (n+14), l => .inl (.var n) :: l
  | .inr a, l => .inl (.cst a) :: l
  | _, _ => []

variable (top : O)

mutual
  theorem prog (t : Prog O) :
      ∃ w : Tape O, ∀ l, w.foldr (run top) l = .inl t :: l := by
    cases t with
    | var n => exact ⟨[.inl (n+14)],fun _ => rfl⟩
    | app t u =>
      obtain ⟨a,h⟩ := prog t
      obtain ⟨b,k⟩ := prog u
      exact ⟨.inl 0 :: (a ++ b),fun _ => by rw [List.foldr_cons,List.foldr_append,k,h];rfl⟩
    | lam t =>
      obtain ⟨a,h⟩ := prog t
      exact ⟨.inl 1 :: a,fun _ => by rw [List.foldr_cons,h];rfl⟩
    | kont π =>
      obtain ⟨a,h⟩ := stack π
      exact ⟨.inl 2 :: a,fun _ => by rw [List.foldr_cons,h];rfl⟩
    | cc => exact ⟨[.inl 4],fun _ => rfl⟩
    | halt b => cases b; exact ⟨[.inl 5],fun _ => rfl⟩; exact ⟨[.inl 6],fun _ => rfl⟩
    | maj => exact ⟨[.inl 7],fun _ => rfl⟩
    | lim => exact ⟨[.inl 8],fun _ => rfl⟩
    | cst a => exact ⟨[.inr a],fun _ => rfl⟩
    | token a => exact ⟨[.inl 12,.inr a],fun _ => rfl⟩
    | tester a => exact ⟨[.inl 13,.inr a],fun _ => rfl⟩
  theorem stack (π : Stack O) :
      ∃ w : Tape O, ∀ l, w.foldr (run top) l = .inr π :: l := by
    cases π with
    | bot b => cases b; exact ⟨[.inl 10],fun _ => rfl⟩; exact ⟨[.inl 11],fun _ => rfl⟩
    | push t π =>
      obtain ⟨a,h⟩ := prog t
      obtain ⟨b,k⟩ := stack π
      exact ⟨.inl 3 :: (a ++ b),fun _ => by rw [List.foldr_cons,List.foldr_append,k,h];rfl⟩
end

theorem ordinary (t : Prog O) (s : t.standardSyntax top) :
    ∃ w : List ℕ, ∀ l, (w.map Sum.inl).foldr (run top) l = .inl t :: l := by
  cases t with
  | var n => exact ⟨[n+14],fun _ => rfl⟩
  | app t u =>
    obtain ⟨a,h⟩ := ordinary t s.1
    obtain ⟨b,k⟩ := ordinary u s.2
    exact ⟨0 :: (a ++ b),fun _ => by
      rw [List.map_cons,List.map_append,List.foldr_cons,List.foldr_append,k,h];rfl⟩
  | lam t =>
    obtain ⟨a,h⟩ := ordinary t s
    exact ⟨1 :: a,fun _ => by rw [List.map_cons,List.foldr_cons,h];rfl⟩
  | cc => exact ⟨[4],fun _ => rfl⟩
  | halt b => cases b; exact ⟨[5],fun _ => rfl⟩; exact ⟨[6],fun _ => rfl⟩
  | maj => exact ⟨[7],fun _ => rfl⟩
  | lim => exact ⟨[8],fun _ => rfl⟩
  | cst a => cases (show a = top from s); exact ⟨[9],fun _ => rfl⟩
  | _ => contradiction


theorem size (inf : ℵ₀ ≤ #O) : #(Tape O) ≤ #O := by
  apply (mk_list_le_max _).trans
  rw [mk_sum,mk_nat,lift_id,lift_id,add_eq_max le_rfl,max_eq_right inf,max_eq_right inf]

def decode (w : Tape O) : Prog O :=
  match w.foldr (run top) [] with
  | .inl t :: _ => t
  | _ => .cc

theorem decode_onto : Function.Surjective (decode top) := by
  intro t
  obtain ⟨w,e⟩ := prog top t
  exact ⟨w,by simp [decode,e]⟩

include top in
theorem enumerated (inf : ℵ₀ ≤ #O) : ∃ d : O → Prog O, Function.Surjective d := by
  obtain ⟨i⟩ := (Cardinal.le_def _ _).mp (size inf)
  exact ⟨decode top ∘ Function.invFun i,
    (decode_onto top).comp (Function.invFun_surjective i.injective)⟩

theorem countable : Countable {t : Prog O // t.standard top} := by
  apply Set.countable_coe_iff.mpr
  apply (Set.countable_range (fun l : List ℕ => decode top (l.map Sum.inl))).mono
  intro t h
  obtain ⟨w,e⟩ := ordinary top t (show t.standard top from h).1
  exact ⟨w,by simp [decode,e]⟩

end Word
end Classicism.TwoStack
