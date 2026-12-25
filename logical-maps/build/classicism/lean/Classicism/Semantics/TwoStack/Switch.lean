import Classicism.Semantics.TwoStack.Machine

/-!
# Change of bottoms

The switch flips saved stack bottoms, never the halt instructions.
The same induction deals with a common token/tester index and with
the token-free case.
-/
namespace Classicism.TwoStack
variable {W : Indices} {i : Bool} {t : Prog W.O} {π : Stack W.O}

/-- In a process with only one bottom and a common index for all tokens
and testers, the winning derivation cannot survive the switch. -/
theorem Win.switch (win : Win W i t π) (b : W.O)
    (ht : t.safe i (· = b)) (hp : π.safe i (· = b)) :
    ¬ Win W (!i) t.flip π.flip := by
  induction win with
  | app _ ih =>
    intro other
    simp only [Prog.flip] at other
    cases other with
    | app w => exact ih ht.1 ⟨ht.2, hp⟩ w
  | @lam t u π _ ih =>
    intro other
    simp only [Prog.flip, Stack.flip] at other
    cases other with
    | lam w =>
      rw [← Prog.flip_sub] at w
      exact ih (t.sub_safe 0 ht hp.1) hp.2 w
  | cc _ ih =>
    intro other
    simp only [Prog.flip, Stack.flip] at other
    cases other with
    | cc w => exact ih hp.1 ⟨hp.2, hp.2⟩ w
  | kont _ ih =>
    intro other
    simp only [Prog.flip, Stack.flip] at other
    cases other with
    | kont w => exact ih hp.1 ht w
  | limZero _ ih =>
    intro other
    simp only [Prog.flip, Stack.flip] at other
    cases other with
    | limZero w => exact ih hp.2.2.1 hp.2.2.2 w
    | lim lt _ => exact W.noEarlier _ lt
  | halt =>
    intro other
    simp only [Prog.flip] at other
    cases i <;> cases other
  | maj12 _ _ ix iy =>
    intro other
    simp only [Prog.flip, Stack.flip] at other
    rcases other.maj_inv with ⟨x,_⟩ | ⟨x,_⟩ | ⟨y,_⟩
    · exact ix hp.1 hp.2.2.2 x
    · exact ix hp.1 hp.2.2.2 x
    · exact iy hp.2.1 hp.2.2.2 y
  | maj13 _ _ ix iz =>
    intro other
    simp only [Prog.flip, Stack.flip] at other
    rcases other.maj_inv with ⟨x,_⟩ | ⟨x,_⟩ | ⟨_,z⟩
    · exact ix hp.1 hp.2.2.2 x
    · exact ix hp.1 hp.2.2.2 x
    · exact iz hp.2.2.1 hp.2.2.2 z
  | maj23 _ _ iy iz =>
    intro other
    simp only [Prog.flip, Stack.flip] at other
    rcases other.maj_inv with ⟨_,y⟩ | ⟨_,z⟩ | ⟨y,_⟩
    · exact iy hp.2.1 hp.2.2.2 y
    · exact iz hp.2.2.1 hp.2.2.2 z
    · exact iy hp.2.1 hp.2.2.2 y
  | @lim l g u w π lt _ ih =>
    intro other
    simp only [Prog.flip, Stack.flip] at other
    obtain ⟨d, hd, tail⟩ := Win.lim_inv lt other
    have irr : ∀ a, ¬ W.lt a a := fun _ h => W.asymm h h
    by_cases cmp : W.lt d g
    · exact ih g (irr g) lt hp.2.1 ⟨trivial, hp.2.2.2⟩ (tail g (W.asymm cmp) lt)
    · exact ih d cmp hd hp.2.1 ⟨trivial, hp.2.2.2⟩ (tail d (irr d) hd)
  | @test a d π ne =>
    exact False.elim (ne ((show a = b from hp.1).trans (show d = b from ht).symm))

/-- A standard program cannot win on both bare stacks. -/
theorem no_both_bottoms (hs : t.standard W.top)
    (h₀ : Pole W t (.bot false)) (h₁ : Pole W t (.bot true)) : False := by
  have first := h₀ false (t.std_facts hs.1 false (fun _ => True)).1 rfl
  have second := h₁ true (t.std_facts hs.1 true (fun _ => True)).1 rfl
  obtain ⟨safe, fixed⟩ := t.std_facts hs.1 false (· = W.zero)
  apply first.switch W.zero safe rfl
  rw [fixed]
  exact second

/-- Falsity tests every closed stack. No standard program realizes it. -/
theorem no_standard_falsity :
    ¬ ∃ t : Prog W.O, t.standard W.top ∧ ∀ π : Stack W.O, π.closed → Pole W t π := by
  rintro ⟨t, hs, win⟩
  exact no_both_bottoms hs (win (.bot false) trivial) (win (.bot true) trivial)

end Classicism.TwoStack
