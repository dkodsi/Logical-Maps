import Classicism.Semantics.TwoStack.Switch

/-!
# A test set whose two sides lack standard realizers

This is the machine part of the McKinsey argument. The second
nonrealizability claim uses a *nonstandard* tester as input.
-/
namespace Classicism.TwoStack
variable {W : Indices}

/-- Only closed stacks in a test set count. -/
def Realizes (W : Indices) (t : Prog W.O) (A : Stack W.O → Prop) : Prop :=
  ∀ π, π.closed → A π → Pole W t π

def StandardRealizer (W : Indices) (A : Stack W.O → Prop) : Prop :=
  ∃ t : Prog W.O, t.standard W.top ∧ Realizes W t A

def tokenTests (W : Indices) (a : W.O) (π : Stack W.O) : Prop :=
  ∃ ρ, π = .push (.token a) ρ

def negTests (W : Indices) (A : Stack W.O → Prop) (π : Stack W.O) : Prop :=
  ∃ u ρ, π = .push u ρ ∧ u.lc 0 ∧ Realizes W u A

theorem tester_realizes {a b : W.O} (hne : a ≠ b) :
    Realizes W (.tester b) (tokenTests W a) := by
  rintro _ _ ⟨π, rfl⟩ _ _ _
  exact Win.test hne

private theorem not_both_head {t s : Prog W.O} (hs : t.standard W.top) (b : W.O)
    (safe : ∀ i, s.safe i (· = b)) (hs' : ∀ i, s.safe i (fun _ => True)) (fixed : s.flip = s)
    (h : ∀ i : Bool, Pole W t (.push s (.bot i))) : False := by
  have wins (i : Bool) := h i i (t.std_facts hs.1 i (fun _ => True)).1 ⟨hs' i, rfl⟩
  obtain ⟨ht, ft⟩ := t.std_facts hs.1 false (· = b)
  apply (wins false).switch b ht ⟨safe false, rfl⟩
  rw [ft, Stack.flip, fixed, Stack.flip]
  exact wins true

theorem token_unsettled {a b : W.O} (hne : a ≠ b) :
    ¬ StandardRealizer W (tokenTests W a) ∧
    ¬ StandardRealizer W (negTests W (tokenTests W a)) := by
  constructor
  · rintro ⟨t, hs, ht⟩
    apply not_both_head (s := .token a) hs a (fun _ => rfl) (fun _ => trivial) rfl
    exact fun i => ht (.push (.token a) (.bot i)) ⟨trivial, trivial⟩ ⟨.bot i, rfl⟩
  · rintro ⟨t, hs, ht⟩
    apply not_both_head (s := .tester b) hs b (fun _ => rfl) (fun _ => trivial) rfl
    exact fun i => ht (.push (.tester b) (.bot i)) ⟨trivial, trivial⟩ ⟨.tester b, .bot i, rfl, trivial, tester_realizes hne⟩

end Classicism.TwoStack
