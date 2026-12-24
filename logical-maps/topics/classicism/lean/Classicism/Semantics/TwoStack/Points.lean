import Classicism.Semantics.TwoStack.Realizability
import Mathlib.Order.Zorn

/-!
# Classical points of the realizability semantics

Use arbitrary families of tests as sentences. Derivation only needs
uniform validity and modus ponens. A point is a classical interpretation
of those sentences which respects uniform validity.
-/
namespace Classicism.TwoStack

abbrev Sentence (W : Indices) (I : Type) := I → Tests W

namespace Sentence
variable {W : Indices} {I : Type}

def imp (p q : Sentence W I) : Sentence W I := fun i => Tests.imp W (p i) (q i)
def box (p : Sentence W I) : Sentence W I := fun i => Tests.box W (p i)
def bot (W : Indices) (I : Type) : Sentence W I := fun _ => Tests.absurd W
def neg (p : Sentence W I) := imp p (bot W I)
def all {X : Type} (p : I → X → Tests W) : Sentence W I := fun i => Tests.all W (p i)

inductive Derives (Γ : Set (Sentence W I)) : Sentence W I → Prop where
  | valid {p} : Tests.Valid W p → Derives Γ p
  | hyp {p} : p ∈ Γ → Derives Γ p
  | mp {p q} : Derives Γ (imp p q) → Derives Γ p → Derives Γ q

variable {Γ Δ : Set (Sentence W I)} {p q : Sentence W I}
namespace Derives

theorem mono (h : Derives Γ p) (e : Γ ⊆ Δ) : Derives Δ p := by
  induction h with
  | valid a => exact .valid a
  | hyp a => exact .hyp (e a)
  | mp _ _ i j => exact .mp i j

theorem empty (h : Derives ∅ p) : Tests.Valid W p := by
  induction h with
  | valid a => exact a
  | hyp a => cases a
  | mp _ _ i j => exact Tests.valid_mp i j

theorem weaken (h : Derives Γ q) : Derives Γ (imp p q) :=
  .mp (.valid ⟨Tests.constK, by simp [Prog.standard,Tests.constK],fun _ => Tests.weaken⟩) h

theorem deduction (h : Derives (insert p Γ) q) : Derives Γ (imp p q) := by
  induction h with
  | valid a => exact (Derives.valid a).weaken
  | hyp a =>
    rcases Set.mem_insert_iff.mp a with rfl | m
    · exact .valid ⟨Tests.ident, by simp [Prog.standard,Tests.ident],fun _ => Tests.identity⟩
    · exact (Derives.hyp m).weaken
  | @mp x y _ _ i j =>
    exact .mp (.mp (.valid ⟨Tests.substS, by simp [Prog.standard,Tests.substS],
      fun _ => Tests.distribute⟩) i) j

theorem explode (h : Derives Γ (bot W I)) : Derives Γ p :=
  .mp (.valid ⟨Tests.ident, by simp [Prog.standard,Tests.ident],fun _ =>
    Tests.id_of (fun _ _ a => Tests.bot_elim a)⟩) h

theorem by_contra (h : Derives (insert (neg p) Γ) (bot W I)) : Derives Γ p :=
  .mp (.valid ⟨.cc, ⟨trivial,trivial⟩,fun _ => Tests.peirce (B := Tests.absurd W)⟩)
    (deduction h.explode)

theorem chain {c : Set (Set (Sentence W I))} (ord : IsChain (· ⊆ ·) c) (ne : c.Nonempty)
    (h : Derives (⋃₀ c) p) : ∃ s ∈ c, Derives s p := by
  induction h with
  | valid a =>
    obtain ⟨s,hs⟩ := ne
    exact ⟨s,hs,.valid a⟩
  | hyp a =>
    obtain ⟨s,hs,m⟩ := Set.mem_sUnion.mp a
    exact ⟨s,hs,.hyp m⟩
  | mp _ _ i j =>
    obtain ⟨s,hs,hs'⟩ := i
    obtain ⟨t,ht,ht'⟩ := j
    obtain ⟨u,hu,a,b⟩ := ord.directedOn s hs t ht
    exact ⟨u,hu,.mp (hs'.mono a) (ht'.mono b)⟩
end Derives

structure Point (W : Indices) (I : Type) where
  holds : Sentence W I → Prop
  valid : ∀ {p}, Tests.Valid W p → holds p
  falsehood : ¬ holds (bot W I)
  implication : ∀ p q, holds (imp p q) ↔ (holds p → holds q)

namespace Point
variable (M : Point W I)

theorem sound (a : ∀ p ∈ Γ, M.holds p) (h : Derives Γ q) : M.holds q := by
  induction h with
  | valid v => exact M.valid v
  | hyp b => exact a _ b
  | mp _ _ i j => exact (M.implication _ _).mp i j

theorem extend (h : ¬ Derives Γ p) :
    ∃ M : Point W I, (∀ q ∈ Γ, M.holds q) ∧ ¬ M.holds p := by
  let S : Set (Set (Sentence W I)) := {s | ¬ Derives s (bot W I)}
  have chains : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ u ∈ S, ∀ s ∈ c, s ⊆ u := by
    intro c sub ord ne
    refine ⟨⋃₀ c,?_,fun _ m => Set.subset_sUnion_of_mem m⟩
    intro d
    obtain ⟨s,m,ds⟩ := Derives.chain ord ne d
    exact sub m ds
  obtain ⟨s,sub,mx⟩ := zorn_subset_nonempty S chains (insert (neg p) Γ)
    (fun d => h d.by_contra)
  let H := Derives s
  have impH : ∀ a b, H (imp a b) ↔ (H a → H b) := by
    intro a b
    refine ⟨fun f x => f.mp x,fun f => ?_⟩
    by_cases ha : H a
    · exact (f ha).weaken
    apply Derives.deduction
    suffices d : Derives (insert a s) (bot W I) from d.explode
    by_contra e
    have eq := mx.eq_of_le (show insert a s ∈ S from e) (Set.subset_insert _ _)
    exact ha (.hyp (eq.symm ▸ Set.mem_insert a s))
  exact ⟨⟨H,fun v => .valid v,mx.1,impH⟩, fun q e => .hyp (sub (Set.mem_insert_of_mem _ e)),
    fun hp => mx.1 (.mp (.hyp (sub (Set.mem_insert _ _))) hp)⟩


theorem neg_iff : M.holds (neg p) ↔ ¬ M.holds p := by
  rw [neg, M.implication]
  exact ⟨fun h a => M.falsehood (h a),fun h a => (h a).elim⟩

theorem dropBox (h : M.holds (box p)) : M.holds p :=
  (M.implication _ _).mp (M.valid ⟨.cc,⟨trivial,trivial⟩,fun _ => Tests.modal_t⟩) h

theorem keepBox (h : M.holds (box p)) : M.holds (box (box p)) :=
  (M.implication _ _).mp (M.valid ⟨Tests.four,by simp [Tests.four, Prog.standard],
    fun _ => Tests.modal_four⟩) h

theorem boxMP (h : M.holds (box (imp p q))) (a : M.holds (box p)) : M.holds (box q) := by
  have b : M.holds (imp (box (imp p q)) (imp (box p) (box q))) :=
    M.valid ⟨Tests.dist,by simp [Tests.dist, Prog.standard],fun _ => Tests.modal_k⟩
  exact (M.implication _ _).mp ((M.implication _ _).mp b h) a

/-- A fixed ground box has the same truth value at every point. The
negative direction needs no enumeration of the standard programs. -/
theorem ground_box (A : Tests W) :
    M.holds (box (fun _ => A)) ↔ StandardRealizer W A := by
  constructor
  · intro h
    by_contra e
    obtain ⟨t,ht,v⟩ := Tests.refute_box e
    apply (M.neg_iff (p := box (fun _ => A))).mp _ h
    refine M.valid ⟨t,ht,fun _ => ?_⟩
    rintro _ cl ⟨u,π,rfl,cu,hu,_⟩
    exact v _ cl ⟨u,π,rfl,cu,hu⟩
  · intro h
    obtain ⟨t,ht,v⟩ := Tests.standard_box_iff.mpr h
    exact M.valid ⟨t,ht,fun _ => v⟩

theorem universal {X : Type} {A : I → X → Tests W}
    (h : M.holds (all A)) (x : I → X) : M.holds (fun i => A i (x i)) :=
  (M.implication _ _).mp (M.valid ⟨Tests.ident, by simp [Tests.ident,Prog.standard],
    fun i => Tests.id_of (fun _ _ r => Tests.real_all.mp r (x i))⟩) h

end Point
end Sentence
end Classicism.TwoStack
