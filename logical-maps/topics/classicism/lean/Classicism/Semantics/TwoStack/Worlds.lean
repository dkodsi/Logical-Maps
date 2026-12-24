import Classicism.Semantics.TwoStack.Witnesses

/-!
# Worlds of the two-stack action

A parameter can inspect finitely many levels. Each level has a slot
for every family of tests depending on preceding levels. Give each slot
a sequence of values. Dropping the first value in *every* slot leaves
room for a new set of witnesses while retaining the entire old diagram.
-/
namespace Classicism.TwoStack
open Sentence

/-- The collection of auxiliary sorts. A default value lets us extend
a finite prefix to a full assignment without any compatibility choices. -/
structure Sorts where
  S : Type
  D : S → Type
  zero : ∀ s, D s

namespace Sorts
variable (G : Sorts) (W : Indices)

def Prefix : Nat → Type
  | 0 => Unit
  | n+1 => Prefix n × (∀ s, (Prefix n → G.D s → Tests W) → Nat → G.D s)

structure Slot where
  level : Nat
  sort : G.S
  test : G.Prefix W level → G.D sort → Tests W

abbrev Env := ∀ j : G.Slot W, Nat → G.D j.sort

variable {G W}

def prefixAt (i : G.Env W) : ∀ n, G.Prefix W n
  | 0 => ()
  | n+1 => (prefixAt i n, fun s a => i ⟨n,s,a⟩)

theorem prefix_eq {i k : G.Env W} {n : Nat} :
    prefixAt i n = prefixAt k n ↔ ∀ j, j.level < n → i j = k j := by
  induction n with
  | zero => exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ => rfl⟩
  | succ n ih =>
    change (prefixAt i n, fun s a => i ⟨n,s,a⟩) =
      (prefixAt k n, fun s a => k ⟨n,s,a⟩) ↔ _
    rw [Prod.mk.injEq,ih]
    constructor
    · rintro ⟨h,e⟩ ⟨l,s,t⟩ hl
      change l < n+1 at hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with a | rfl
      · exact h _ a
      · exact congrFun (congrFun e s) t
    · intro h
      exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),funext fun s =>
        funext fun a => h ⟨n,s,a⟩ (Nat.lt_succ_self n)⟩

noncomputable def put (j : G.Slot W) (i : G.Env W) (x : G.D j.sort) : G.Env W := by
  classical
  exact Function.update i j (Function.update (i j) 0 x)

theorem put_same (j : G.Slot W) (i : G.Env W) (x : G.D j.sort) :
    put j i x j 0 = x := by
  classical
  simp [put]

theorem put_ne {j k : G.Slot W} (ne : k ≠ j) (i : G.Env W) (x : G.D j.sort) :
    put j i x k = i k := by
  classical
  simp [put,ne]

theorem prefix_put {j : G.Slot W} {n : Nat} (h : n ≤ j.level) (i : G.Env W) (x : G.D j.sort) :
    prefixAt (put j i x) n = prefixAt i n :=
  prefix_eq.mpr fun k hk => put_ne (k := k) (j := j)
    (fun e => (Nat.not_lt_of_le h) (e ▸ hk)) i x

noncomputable def bank (G : Sorts) (W : Indices) : WitnessBank W (G.Env W) where
  Slot := G.Slot W
  level := Slot.level
  D := fun j => G.D j.sort
  tests := fun j i => j.test (prefixAt i j.level)
  read := fun j i => i j 0
  put := put
  get_put := put_same
  fresh := fun _ _ h i x => congrArg _ (prefix_put h i x)
  other := fun _ _ h i x => congrFun (put_ne h i x) 0

def shift (i : G.Env W) : G.Env W := fun j n => i j (n+1)
def extend (i : G.Env W) : G.Env W := fun j n => i j n.pred

theorem shift_extend (i : G.Env W) : shift (extend i) = i := rfl

theorem shift_put (j : G.Slot W) (i : G.Env W) (x : G.D j.sort) :
    shift (put j i x) = shift i := by
  classical
  funext k n
  by_cases h : k = j
  · subst k
    simp [shift,put]
  · exact congrFun (put_ne h i x) _

def Local {X : Type} (f : G.Env W → X) : Prop :=
  ∃ n, ∀ i k, prefixAt i n = prefixAt k n → f i = f k

theorem Local.const {X : Type} (x : X) : Local (G := G) (W := W) (fun _ => x) :=
  ⟨0,fun _ _ _ => rfl⟩

theorem Local.shifted {X : Type} {f : G.Env W → X} (h : Local f) :
    Local (f ∘ shift) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun i k e => hn _ _ (prefix_eq.mpr ?_)⟩
  intro j hj
  exact funext fun m => congrFun (prefix_eq.mp e j hj) (m+1)


theorem Local.map {X Y : Type} {f : G.Env W → X} (h : Local f) (g : X → Y) :
    Local (fun i => g (f i)) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun i k e => congrArg g (hn i k e)⟩

theorem Local.pair {X Y : Type} {f : G.Env W → X} {g : G.Env W → Y}
    (a : Local f) (b : Local g) : Local (fun i => (f i,g i)) := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  refine ⟨max m n,fun i k e => Prod.ext (hm i k ?_) (hn i k ?_)⟩
  · exact prefix_eq.mpr fun j h => prefix_eq.mp e j (lt_of_lt_of_le h (le_max_left _ _))
  · exact prefix_eq.mpr fun j h => prefix_eq.mp e j (lt_of_lt_of_le h (le_max_right _ _))

structure World (G : Sorts) (W : Indices) extends Point W (G.Env W) where
  witnesses : ∀ j, holds ((bank G W).ax j)

namespace World

theorem forall_iff (M : G.World W) {s : G.S} {b : G.Env W → G.D s → Tests W}
    (loc : Local b) :
    M.holds (all b) ↔ ∀ f : G.Env W → G.D s, Local f → M.holds (fun i => b i (f i)) := by
  refine ⟨fun h f _ => M.toPoint.universal h f,fun h => ?_⟩
  obtain ⟨n,hn⟩ := loc
  let c := Function.extend (fun i => prefixAt i n) b (fun _ _ => Tests.absurd W)
  have e : (fun i => c (prefixAt i n)) = b :=
    funext ((show Function.FactorsThrough b (fun i => prefixAt i n) from
      fun _ _ h => hn _ _ h).extend_apply _)
  let j : G.Slot W := ⟨n,s,c⟩
  have m : M.holds (imp (fun i => c (prefixAt i n) (i j 0))
      (all fun i => c (prefixAt i n))) := M.witnesses j
  change M.holds (imp (fun i => (fun k => c (prefixAt k n)) i (i j 0))
    (all fun i => c (prefixAt i n))) at m
  rw [e,M.implication] at m
  exact m (h (fun i => i j 0)
    ⟨n+1, fun _ _ a => congrFun (prefix_eq.mp a j (Nat.lt_succ_self _)) 0⟩)

theorem exists_world (G : Sorts) (W : Indices) : Nonempty (G.World W) := by
  have ok : ¬ Derives (∅ ∪ Set.range (bank G W).ax) (bot W (G.Env W)) := by
    intro h
    have e := (bank G W).conservative (fun _ a => a.elim) (fun _ _ _ => rfl) h
    obtain ⟨t,s,v⟩ := e.empty
    exact Tests.consistent ⟨t,s,v (fun j _ => G.zero j.sort)⟩
  obtain ⟨M,h,_⟩ := Point.extend ok
  exact ⟨⟨M,fun j => h _ (.inr ⟨j,rfl⟩)⟩⟩

/-- The unboxed obligations, moved one column over. -/
def obligations (M : G.World W) : Set (Sentence W (G.Env W)) :=
  {q | ∃ p, M.holds (box p) ∧ q = p ∘ shift}

private theorem reflect (M : G.World W) {q : Sentence W (G.Env W)}
    (d : Derives M.obligations q) : M.holds (box (q ∘ extend)) := by
  induction d with
  | valid a =>
    obtain ⟨t,s,h⟩ := a
    exact M.valid (Tests.valid_nec ⟨t,s,fun i => h (extend i)⟩)
  | hyp a =>
    obtain ⟨p,h,rfl⟩ := a
    exact h
  | mp _ _ i j => exact M.toPoint.boxMP i j

theorem successor (M : G.World W) {p : Sentence W (G.Env W)} (h : ¬ M.holds (box p)) :
    ∃ N : G.World W, (∀ q, M.holds (box q) → N.holds (q ∘ shift)) ∧ ¬ N.holds (p ∘ shift) := by
  have old (q : Sentence W (G.Env W)) : (bank G W).Old (q ∘ shift) :=
    fun j i x => congrArg q (shift_put j i x)
  have omits : ¬ Derives (M.obligations ∪ Set.range (bank G W).ax) (p ∘ shift) := by
    intro d
    apply h
    apply M.reflect (q := p ∘ shift)
    apply (bank G W).conservative _ (old p) d
    rintro _ ⟨q,_,rfl⟩
    exact old q
  obtain ⟨N,ext,no⟩ := Point.extend omits
  exact ⟨⟨N,fun j => ext _ (.inr ⟨j,rfl⟩)⟩,fun q a => ext _ (.inl ⟨q,a,rfl⟩),no⟩


end World
end Sorts
end Classicism.TwoStack
