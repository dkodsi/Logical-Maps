import Classicism.Semantics.TwoStack.Search

/-!
# Every nonempty definable set of indices has a least element

The induction predicate is simply that there is no member below the
given bound. If there were no minimum, search would make this predicate
inductive. Apply it at the top index.
-/
namespace Classicism.TwoStack.Sorts.World
open Sentence
variable {G : Sorts} {W : Indices} {M : G.World W}

abbrev Index (G : Sorts) (W : Indices) := Name G W W.O
abbrev Bit (G : Sorts) (W : Indices) := Name G W Bool

def Earlier (M : G.World W) (p : Bit G W) (x y : Index G W) :=
  M.toPoint.AtBit p.val (fun i => W.lt (x.val i) (y.val i))

def Member (M : G.World W) (A : G.Env W → W.O → Tests W) (x : Index G W) :=
  M.holds (fun i => A i (x.val i))

def minimalTest (W : Indices) (p : Bool) (A : W.O → Tests W) (b : W.O) :=
  Tests.all W fun y => Tests.imp W (A y) (Tests.check W (p = true → ¬ W.lt y b))

variable {p : Bit G W} {A : G.Env W → W.O → Tests W}

theorem no_earlier (m : M.toPoint.Middle p.val) (x y : Index G W) :
    M.toPoint.AtBit p.val (fun i => ¬ W.lt (x.val i) (y.val i)) ↔ ¬ M.Earlier p x y := by
  refine ⟨fun a b => (a.and b).absurd m fun _ h => h.1 h.2, ?_⟩
  exact fun e => (Point.decide_at m _).resolve_left e

theorem minimal_iff (c : Covers G W.O) (m : M.toPoint.Middle p.val)
    (l : Local A) (b : Index G W) :
    M.holds (fun i => minimalTest W (p.val i) (A i) (b.val i)) ↔
      ∀ y, M.Member A y → ¬ M.Earlier p y b := by
  let T (u : (Bool × (W.O → Tests W)) × W.O) (y : W.O) :=
    Tests.imp W (u.1.2 y) (Tests.check W (u.1.1 = true → ¬ W.lt y u.2))
  refine (c.all M (((p.property.pair l).pair b.property).map T)).trans (forall_congr' fun y => ?_)
  exact (M.toPoint.implication _ _).trans (imp_congr_right fun _ => no_earlier m y b)

theorem least_at (c : Covers G W.O) (o : IndexOrder W) (m : M.toPoint.Middle p.val)
    (l : Local A) (ne : ∃ x, M.Member A x) :
    ∃ x, M.Member A x ∧ ∀ y, M.Member A y → ¬ M.Earlier p y x := by
  by_contra! lower
  have l' := (p.property.pair l).map fun u => minimalTest W u.1 u.2
  have all : ∀ b : Index G W, M.Mark b → ∀ y, M.Member A y → ¬ M.Earlier p y b := by
    suffices h : ∀ b : Index G W, M.Mark b →
        M.holds (fun i => minimalTest W (p.val i) (A i) (b.val i)) from
      fun b mb => (minimal_iff c m l b).mp (h b mb)
    apply M.marked_induction c o.wf l'
    intro b mb ih
    apply (minimal_iff c m l b).mpr
    intro y hy ey
    have pos : ¬M.toPoint.Full (fun i => ¬ W.lt (y.val i) (b.val i)) :=
      fun v => (no_earlier m y b).mp (v.atBit p.val) ey
    obtain ⟨a,ma,ab,bound⟩ := M.marked_search c o y b mb pos
    obtain ⟨z,hz,zy⟩ := lower y hy
    apply (minimal_iff c m l a).mp (ih a ma ab) z hz
    have below := (Point.AtBit.and ey (bound.atBit p.val)).mono fun _ h => h.2 h.1
    refine (Point.AtBit.and zy below).mono fun i e => ?_
    rcases o.total (y.val i) (a.val i) with u|u|u
    · exact o.trans e.1 u
    · exact u ▸ e.1
    · exact (e.2 u).elim
  obtain ⟨y,hy⟩ := ne
  obtain ⟨z,hz,zy⟩ := lower y hy
  apply all _ M.mark_top z hz
  refine Point.AtBit.mono zy fun i e => ?_
  rcases o.total (y.val i) W.top with u|u|u
  · exact o.trans e u
  · exact u ▸ e
  · exact (o.greatest _ u).elim


def Best (M : G.World W) (p : Bit G W) (A : G.Env W → W.O → Tests W) (x : Index G W) :=
  M.Member A x ∧ ∀ y, M.Member A y → ¬ M.Earlier p y x

theorem tie (o : IndexOrder W) (m : M.toPoint.Middle p.val)
    {x y : Index G W} (a : M.Best p A x) (b : M.Best p A y) :
    M.toPoint.AtBit p.val (fun i => x.val i = y.val i) := by
  have h := (no_earlier m x y).mpr (b.2 _ a.1)
  have k := (no_earlier m y x).mpr (a.2 _ b.1)
  exact (h.and k).mono fun i s => ((o.total _ _).resolve_left s.1).resolve_right s.2

def both (W : Indices) (a b : Tests W) : Tests W :=
  Tests.imp W (Tests.imp W a (Tests.imp W b (Tests.absurd W))) (Tests.absurd W)

theorem both_iff (M : G.World W) (a b : Sentence W (G.Env W)) :
    M.holds (fun i => both W (a i) (b i)) ↔ M.holds a ∧ M.holds b := by
  change M.holds (neg (imp a (neg b))) ↔ _
  rw [Point.neg_iff,M.toPoint.implication,Point.neg_iff]
  tauto

def bestTest (W : Indices) (p : Bool) (A : W.O → Tests W) (x : W.O) :=
  both W (A x) (minimalTest W p A x)

theorem best_iff (c : Covers G W.O) (m : M.toPoint.Middle p.val)
    (l : Local A) (b : Index G W) :
    M.holds (fun i => bestTest W (p.val i) (A i) (b.val i)) ↔ M.Best p A b :=
  (M.both_iff _ _).trans (and_congr_right fun _ => minimal_iff c m l b)

def winner (W : Indices) (p : Bool) (A : W.O → Tests W) :=
  bestTest W (!p) (bestTest W p A)

theorem winner_exists (c : Covers G W.O) (o : IndexOrder W) (m : M.toPoint.Middle p.val)
    (l : Local A) (ne : ∃ x, M.Member A x) :
    ∃ x : Index G W, M.holds (fun i => winner W (p.val i) (A i) (x.val i)) := by
  obtain ⟨x,h⟩ := least_at c o m l ne
  have l' := (p.property.pair l).map fun u => bestTest W u.1 u.2
  obtain ⟨z,r⟩ := least_at (p := act Bool.not p) c o m.flip l'
    ⟨x,(best_iff c m l _).mpr h⟩
  exact ⟨z,(best_iff (p := act Bool.not p) c m.flip l' _).mpr r⟩

theorem winner_unique (c : Covers G W.O) (o : IndexOrder W) (m : M.toPoint.Middle p.val)
    (l : Local A) (x y : Index G W)
    (a : M.holds (fun i => winner W (p.val i) (A i) (x.val i)))
    (b : M.holds (fun i => winner W (p.val i) (A i) (y.val i))) :
    M.Member A x ∧ M.toPoint.Eqv x.val y.val := by
  have l' := (p.property.pair l).map fun u => bestTest W u.1 u.2
  have u := (best_iff (p := act Bool.not p) c m.flip l' x).mp a
  have v := (best_iff (p := act Bool.not p) c m.flip l' y).mp b
  have r := (best_iff c m l x).mp u.1
  have s := (best_iff c m l y).mp v.1
  exact ⟨r.1,(tie o m r s).join (tie o m.flip u v)⟩

end Classicism.TwoStack.Sorts.World
