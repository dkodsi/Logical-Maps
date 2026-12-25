import Classicism.Semantics.TwoStack.Points
import Mathlib.Data.Finset.Max

/-!
# Witnesses by varying one fresh coordinate

The deduction theorem lets us use ordinary classical reasoning to
eliminate the witness axioms. No new machine instructions or special
purpose witness realizer are needed.
-/
namespace Classicism.TwoStack.Sentence
variable {W : Indices} {I X : Type} {Γ : Set (Sentence W I)} {p q : Sentence W I}

namespace Derives

theorem generalize (update : I → X → I)
    (fixed : ∀ a ∈ Γ, ∀ i x, a (update i x) = a i)
    (d : Derives Γ p) : Derives Γ (all fun i x => p (update i x)) := by
  induction d with
  | valid v =>
    obtain ⟨t,s,h⟩ := v
    exact .valid ⟨t,s,fun i => Tests.real_all.mpr fun x => h (update i x)⟩
  | @hyp a m =>
    refine .mp (.valid ⟨Tests.ident,by simp [Tests.ident,Prog.standard],fun i =>
      Tests.id_of fun t _ h => Tests.real_all.mpr fun x => ?_⟩) (.hyp m)
    simpa only [fixed a m i x] using h
  | @mp a b _ _ ih jh =>
    refine .mp (.mp (.valid ⟨Tests.ident, by simp [Tests.ident,Prog.standard],
      fun i => Tests.id_of fun t _ h => ?_⟩) ih) jh
    rintro _ cl ⟨v,π,rfl,cv,hv,x,hπ⟩
    exact Tests.real_all.mp h x _ cl ⟨v,π,rfl,cv,Tests.real_all.mp hv x,hπ⟩

/-- If B is tested at a fresh coordinate, the rule
"B at this coordinate implies B everywhere" adds nothing on the
old coordinates. Otherwise assuming the old conclusion false
would force B at the coordinate and hence, by generalization, everywhere. -/
theorem remove (b : I → X → Tests W) (read : I → X) (update : I → X → I)
    (read_update : ∀ i x, read (update i x) = x)
    (fresh : ∀ i x, b (update i x) = b i)
    (fixed : ∀ a ∈ Γ, ∀ i x, a (update i x) = a i)
    (old : ∀ i x, p (update i x) = p i)
    (h : Derives (insert (imp (fun i => b i (read i)) (all b)) Γ) p) :
    Derives Γ p := by
  let P : Sentence W I := fun i => b i (read i)
  let A := all b
  let Δ := insert (neg p) Γ
  have no : Derives Δ (neg (imp P A)) := by
    apply deduction
    exact .mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (h.mono (Set.insert_subset_insert (Set.subset_insert _ _)))
  have yes : Derives Δ P := by
    apply Derives.by_contra
    apply (no.mono (Set.subset_insert _ _)).mp
    apply deduction
    exact ((Derives.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).mp
      (.hyp (Set.mem_insert _ _))).explode
  have g : Derives Δ (all b) := by
    have e : ∀ a ∈ Δ, ∀ i x, a (update i x) = a i := by
      intro a m
      rcases Set.mem_insert_iff.mp m with rfl | m
      · intro i x
        simp only [neg,imp,bot,old]
      · exact fixed a m
    simpa only [P, fresh, read_update] using yes.generalize update e
  exact Derives.by_contra (no.mp g.weaken)
end Derives


/-- Each slot tests a family of formulas using earlier slots only. -/
structure WitnessBank (W : Indices) (I : Type) where
  Slot : Type
  level : Slot → Nat
  D : Slot → Type
  tests : ∀ j, I → D j → Tests W
  read : ∀ j, I → D j
  put : ∀ j, I → D j → I
  get_put : ∀ j i x, read j (put j i x) = x
  fresh : ∀ j k, level k ≤ level j → ∀ i x, tests k (put j i x) = tests k i
  other : ∀ j k, k ≠ j → ∀ i x, read k (put j i x) = read k i

namespace WitnessBank
variable (B : WitnessBank W I)

def ax (j : B.Slot) := imp (fun i => B.tests j i (B.read j i)) (all (B.tests j))

def Old (p : Sentence W I) := ∀ j i x, p (B.put j i x) = p i

def add (s : Finset B.Slot) (Γ : Set (Sentence W I)) : Set (Sentence W I) :=
  Γ ∪ {a | ∃ j ∈ s, B.ax j = a}

private theorem finite (h : Derives (Γ ∪ Set.range B.ax) p) :
    ∃ s, Derives (B.add s Γ) p := by
  classical
  induction h with
  | valid a => exact ⟨∅,.valid a⟩
  | hyp a =>
    rcases a with a | ⟨j,rfl⟩
    · exact ⟨∅,.hyp (Or.inl a)⟩
    · exact ⟨{j},.hyp (Or.inr ⟨j,by simp,rfl⟩)⟩
  | mp _ _ i j =>
    obtain ⟨s,ds⟩ := i
    obtain ⟨t,dt⟩ := j
    refine ⟨s ∪ t,.mp (ds.mono ?_) (dt.mono ?_)⟩
    · rintro a (m | ⟨k,m,e⟩)
      · exact Or.inl m
      · exact Or.inr ⟨k,Finset.mem_union_left _ m,e⟩
    · rintro a (m | ⟨k,m,e⟩)
      · exact Or.inl m
      · exact Or.inr ⟨k,Finset.mem_union_right _ m,e⟩

theorem conservative (fixed : ∀ a ∈ Γ, B.Old a) (old : B.Old p)
    (h : Derives (Γ ∪ Set.range B.ax) p) : Derives Γ p := by
  classical
  obtain ⟨s,ds⟩ := B.finite h
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ds.mono (by simp [add])
    obtain ⟨j,mj,maxj⟩ := Finset.exists_max_image s B.level ne
    apply ih (s.erase j) (Finset.erase_ssubset mj)
    apply Derives.remove (B.tests j) (B.read j) (B.put j) (B.get_put j)
      (B.fresh j j le_rfl) _ (old j)
    · apply ds.mono
      rintro a (m | ⟨k,m,rfl⟩)
      · exact Set.mem_insert_of_mem _ (Or.inl m)
      by_cases e : k = j
      · exact Set.mem_insert_iff.mpr (.inl (congrArg B.ax e))
      · exact Set.mem_insert_of_mem _ (.inr ⟨k,Finset.mem_erase.mpr ⟨e,m⟩,rfl⟩)
    · rintro a (m | ⟨k,m,rfl⟩)
      · exact fixed a m j
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp m
      intro i x
      simp only [ax,imp,all,B.fresh j k (maxj k m),B.other j k ne]

end WitnessBank
end Classicism.TwoStack.Sentence
