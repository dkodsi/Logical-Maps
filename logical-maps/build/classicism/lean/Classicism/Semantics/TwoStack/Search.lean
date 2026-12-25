import Classicism.Semantics.TwoStack.Induction

/-!
# Search below a marked bound

The limit instruction supplies a smaller marked bound. It needs only
one comparison in the ground order. There is no choice of an infinite
descending sequence at a world.
-/
namespace Classicism.TwoStack

structure IndexOrder (W : Indices) : Prop where
  wf : WellFounded W.lt
  least : ∀ {a}, a ≠ W.zero → W.lt W.zero a
  greatest : ∀ a, ¬W.lt W.top a
  total : ∀ a b, W.lt a b ∨ a = b ∨ W.lt b a
  trans : ∀ {a b c}, W.lt a b → W.lt b c → W.lt a c

namespace Tests
variable {W : Indices}

def searchProg {O : Type} : Prog O :=
  .lam (.lam (.lam (.app (.app (.app .lim (.var 2))
    (.lam (.app (.app (.var 1) (.var 0)) ident))) (.var 1))))

def seek (W : Indices) (y b : W.O) :=
  scan W fun a => imp W (check W (W.lt a b)) (fun _ => W.lt y b → ¬ W.lt a y)

theorem search (o : IndexOrder W) (y : W.O) :
    Realizes W searchProg (scan W fun b => imp W (fun _ => ¬ W.lt y b)
      (imp W (seek W y b) (absurd W))) := by
  rintro _ d ⟨b,_,rfl,v,_,rfl,cv,h,u,π,rfl,cu,g,_⟩
  apply Pole.lam
  apply Pole.lam
  apply Pole.lam
  simp [Prog.sub_zero_closed cv,ident]
  apply Pole.app
  apply Pole.app
  apply Pole.app
  intro i _ l
  have k := d.2.2.2
  by_cases e : b = W.zero
  · subst b
    exact .limZero (h π k (W.noEarlier y) i l.2.2.1 l.2.2.2)
  obtain ⟨r,lt,s⟩ : ∃ r, W.lt r b ∧ (W.lt y b → r = y) := by
    by_cases a : W.lt y b
    · exact ⟨y,a,fun _ => rfl⟩
    exact ⟨_,o.least e,fun h => (a h).elim⟩
  apply Win.lim lt
  intro a ar ab
  have t : Realizes W ident (check W (W.lt a b)) :=
    id_of fun _ _ f ρ c _ => f ρ c ab
  apply Win.lam
  simp [Prog.sub_zero_closed cu]
  apply Win.app
  apply Win.app
  have ci : (ident (O := W.O)).lc 0 := by simp [ident]
  have w := g (.push (.cst a) (.push ident π)) ⟨trivial,ci,k⟩
    ⟨a,_,rfl,_,_,rfl,ci,t,fun yb => (s yb) ▸ ar⟩
  exact w i l.2.1.1.1 ⟨trivial,⟨trivial,l.2.2.2⟩⟩

end Tests

namespace Sorts.World
variable {W : Indices} {G : Sorts} (M : G.World W)

theorem marked_search (c : Covers G W.O) (o : IndexOrder W)
    (y b : Name G W W.O) (mb : M.Mark b)
    (pos : ¬ M.toPoint.Full (fun i => ¬ W.lt (y.val i) (b.val i))) :
    ∃ a : Name G W W.O, M.Mark a ∧ M.toPoint.Full (fun i => W.lt (a.val i) (b.val i)) ∧
      M.toPoint.Full (fun i => W.lt (y.val i) (b.val i) → ¬ W.lt (a.val i) (y.val i)) := by
  let F := fun (t b : W.O) => Tests.imp W (fun _ => ¬W.lt t b)
    (Tests.imp W (Tests.seek W t b) (Tests.absurd W))
  have r : M.holds (fun i => Tests.scan W (F (y.val i))) :=
    M.toPoint.valid ⟨Tests.searchProg,by simp [Tests.searchProg,Tests.ident,Prog.standard],
      fun i => Tests.search o (y.val i)⟩
  let P : Sentence W (G.Env W) := fun i _ => ¬ W.lt (y.val i) (b.val i)
  let Q : Sentence W (G.Env W) := fun i => Tests.seek W (y.val i) (b.val i)
  have g := (M.scan_iff c (y.property.map F)).mp r b mb
  have u : M.holds P := Classical.byContradiction fun t => pos (M.toPoint.neg_iff.mpr t)
  have v := (M.toPoint.neg_iff (p := Q)).mp ((M.toPoint.implication P _).mp g u)
  by_contra! fail
  apply v
  let T (p : W.O × W.O) (a : W.O) := Tests.imp W (Tests.check W (W.lt a p.2))
    (fun _ => W.lt p.1 p.2 → ¬W.lt a p.1)
  apply (M.scan_iff c ((y.property.pair b.property).map T)).mpr
  intro a ma
  exact (M.toPoint.implication _ _).mpr fun e =>
    Classical.byContradiction fun t => fail a ma e (M.toPoint.neg_iff.mpr t)

end Sorts.World
end Classicism.TwoStack
