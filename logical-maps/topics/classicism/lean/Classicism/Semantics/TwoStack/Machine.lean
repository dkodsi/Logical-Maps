import Std

/-!
# The two stack bottoms

A Lean rendering of the program and stack syntax in Fitelson's model,
§1 of the map write-up and Choice_Machine / Choice_Pole at ae95a56.
The machine's deterministic steps are separate constructors of its
inductive success relation. This lets inversion distinguish an instruction
that runs from a terminal success, including the two cases of lim.
-/
namespace Classicism.TwoStack

/-- The comparison facts used by the switching argument. The intended
index order is the ordinals through ω₁, including both endpoints. -/
structure Indices where
  O : Type
  zero : O
  top : O
  lt : O → O → Prop
  noEarlier : ∀ a, ¬ lt a zero
  asymm : ∀ {a b}, lt a b → ¬ lt b a

variable {O : Type}

mutual
  inductive Prog (O : Type) where
    | var (n : Nat)
    | app (t s : Prog O)
    | lam (t : Prog O)
    | cc
    | kont (π : Stack O)
    | halt (i : Bool)
    | maj
    | lim
    | cst (a : O)
    | token (a : O)
    | tester (a : O)
  inductive Stack (O : Type) where
    | bot (i : Bool)
    | push (t : Prog O) (π : Stack O)
end

mutual
  @[simp] def Prog.lc : Prog O → Nat → Prop
    | .var n, k => n < k
    | .app t s, k => t.lc k ∧ s.lc k
    | .lam t, k => t.lc (k + 1)
    | .kont π, _ => π.closed
    | _, _ => True
  @[simp] def Stack.closed : Stack O → Prop
    | .bot _ => True
    | .push t π => t.lc 0 ∧ π.closed
end

/-- The replacement is closed. Saved continuations have their own closed stack. -/
@[simp] def Prog.sub : Prog O → Nat → Prog O → Prog O
  | .var n, k, s => if n = k then s else if k < n then .var (n-1) else .var n
  | .app t u, k, s => .app (t.sub k s) (u.sub k s)
  | .lam t, k, s => .lam (t.sub (k+1) s)
  | t, _, _ => t

mutual
  @[simp] def Prog.flip : Prog O → Prog O
    | .app t u => .app t.flip u.flip
    | .lam t => .lam t.flip
    | .kont π => .kont π.flip
    | t => t
  @[simp] def Stack.flip : Stack O → Stack O
    | .bot i => .bot (!i)
    | .push t π => .push t.flip π.flip
end

/- Every saved bottom is i, and all tokens and testers pass a test B. -/
mutual
  @[simp] def Prog.safe (i : Bool) (B : O → Prop) : Prog O → Prop
    | .app t u => t.safe i B ∧ u.safe i B
    | .lam t => t.safe i B
    | .kont π => π.safe i B
    | .token b | .tester b => B b
    | _ => True
  @[simp] def Stack.safe (i : Bool) (B : O → Prop) : Stack O → Prop
    | .bot j => j = i
    | .push t π => t.safe i B ∧ π.safe i B
end

@[simp] def Prog.standardSyntax (top : O) : Prog O → Prop
  | .app t u => t.standardSyntax top ∧ u.standardSyntax top
  | .lam t => t.standardSyntax top
  | .kont _ | .token _ | .tester _ => False
  | .cst a => a = top
  | _ => True

def Prog.standard (top : O) (t : Prog O) := t.standardSyntax top ∧ t.lc 0

theorem Prog.sub_safe (t : Prog O) (k : Nat) {u : Prog O} {i : Bool} {B : O → Prop}
    (ht : t.safe i B) (hu : u.safe i B) : (t.sub k u).safe i B := by
  cases t with
  | var n => simp only [sub]; split; exact hu; split <;> trivial
  | app t s => exact ⟨t.sub_safe k ht.1 hu, s.sub_safe k ht.2 hu⟩
  | lam t => exact t.sub_safe (k+1) ht hu
  | _ => exact ht

theorem Prog.flip_sub (t : Prog O) (k : Nat) (s : Prog O) :
    (t.sub k s).flip = t.flip.sub k s.flip := by
  cases t with
  | var n => simp only [sub, flip]; split; rfl; split <;> rfl
  | app t u => simp only [sub, flip, t.flip_sub k s, u.flip_sub k s]
  | lam t => simp only [sub, flip, t.flip_sub (k+1) s]
  | _ => rfl

theorem Prog.std_facts {top : O} (t : Prog O) (h : t.standardSyntax top) (i : Bool) (B : O → Prop) :
    t.safe i B ∧ t.flip = t := by
  cases t with
  | app t u =>
    obtain ⟨ht, ft⟩ := t.std_facts h.1 i B
    obtain ⟨hu, fu⟩ := u.std_facts h.2 i B
    exact ⟨⟨ht,hu⟩, by rw [flip,ft,fu]⟩
  | lam t =>
    obtain ⟨ht,ft⟩ := t.std_facts h i B
    exact ⟨ht, by rw [flip,ft]⟩
  | _ => simp_all
end Classicism.TwoStack

namespace Classicism.TwoStack
variable {O : Type}

theorem Prog.lc_mono (t : Prog O) {k j : Nat} (h : t.lc k) (le : k ≤ j) : t.lc j := by
  cases t with
  | var n => exact Nat.lt_of_lt_of_le h le
  | app t u => exact ⟨t.lc_mono h.1 le, u.lc_mono h.2 le⟩
  | lam t => exact t.lc_mono h (Nat.succ_le_succ le)
  | _ => exact h

theorem Prog.lc_sub (t : Prog O) {k : Nat} {s : Prog O} (h : t.lc (k+1)) (hs : s.lc 0) :
    (t.sub k s).lc k := by
  cases t with
  | var n =>
    simp only [sub]
    change n < k+1 at h
    split
    · exact s.lc_mono hs (Nat.zero_le k)
    · split <;> simp only [lc] <;> omega
  | app t u => exact ⟨t.lc_sub h.1 hs, u.lc_sub h.2 hs⟩
  | lam t => exact t.lc_sub h hs
  | _ => exact h

theorem Prog.sub_closed (t : Prog O) {k : Nat} (h : t.lc k) (s : Prog O) (j : Nat)
    (le : k ≤ j) : t.sub j s = t := by
  cases t with
  | var n =>
    change n < k at h
    simp [show n ≠ j by omega, show ¬ j < n by omega]
  | app t u => rw [sub,t.sub_closed h.1 s j le,u.sub_closed h.2 s j le]
  | lam t => rw [sub,t.sub_closed h s _ (Nat.succ_le_succ le)]
  | _ => rfl

/-- On an unmixed process only one of these two inductive predicates
matters. We defer checking the single-bottom condition to the pole. -/
inductive Win (W : Indices) (i : Bool) : Prog W.O → Stack W.O → Prop where
  | app {t u π} : Win W i t (.push u π) → Win W i (.app t u) π
  | lam {t u π} : Win W i (t.sub 0 u) π → Win W i (.lam t) (.push u π)
  | cc {u π} : Win W i u (.push (.kont π) π) → Win W i .cc (.push u π)
  | kont {ρ u π} : Win W i u ρ → Win W i (.kont ρ) (.push u π)
  | limZero {u w π} : Win W i w π →
      Win W i .lim (.push (.cst W.zero) (.push u (.push w π)))
  | halt {π} : Win W i (.halt i) π
  | maj12 {x y z π} : Win W i x π → Win W i y π →
      Win W i .maj (.push x (.push y (.push z π)))
  | maj13 {x y z π} : Win W i x π → Win W i z π →
      Win W i .maj (.push x (.push y (.push z π)))
  | maj23 {x y z π} : Win W i y π → Win W i z π →
      Win W i .maj (.push x (.push y (.push z π)))
  | lim {l g u w π} : W.lt g l →
      (∀ a, ¬ W.lt a g → W.lt a l → Win W i u (.push (.cst a) π)) →
      Win W i .lim (.push (.cst l) (.push u (.push w π)))
  | test {a b π} : a ≠ b → Win W i (.tester b) (.push (.token a) π)

/-- Every applicable single-bottom test must pass. If the process
contains both bottoms, no single-bottom test applies. -/
def Pole (W : Indices) (t : Prog W.O) (π : Stack W.O) : Prop :=
  ∀ i, t.safe i (fun _ => True) → π.safe i (fun _ => True) → Win W i t π

variable {W : Indices} {i : Bool} {t u x y z : Prog W.O} {π : Stack W.O}

theorem Win.maj_inv (h : Win W i .maj (.push x (.push y (.push z π)))) :
    (Win W i x π ∧ Win W i y π) ∨ (Win W i x π ∧ Win W i z π) ∨
      (Win W i y π ∧ Win W i z π) := by
  cases h with
  | maj12 hx hy => exact .inl ⟨hx,hy⟩
  | maj13 hx hz => exact .inr (.inl ⟨hx,hz⟩)
  | maj23 hy hz => exact .inr (.inr ⟨hy,hz⟩)

theorem Win.lim_inv {l g : W.O} (lt : W.lt g l)
    (h : Win W i .lim (.push (.cst l) (.push u (.push t π)))) :
    ∃ d, W.lt d l ∧ ∀ a, ¬ W.lt a d → W.lt a l → Win W i u (.push (.cst a) π) := by
  cases h with
  | limZero => exact False.elim (W.noEarlier g lt)
  | lim h1 h2 => exact ⟨_,h1,h2⟩

end Classicism.TwoStack
