import Classicism.Semantics.TwoStack.Worlds
import Mathlib.CategoryTheory.Category.Basic

/-!
# The concrete category of generic points

An arrow is a change of parameters taking boxed facts to true facts.
Composition uses positive introspection. A single shift always suffices
to witness failure of a box, even for a formula with parameters.
-/
namespace Classicism.TwoStack.Sorts.World
open CategoryTheory Sentence

variable {G : Sorts} {W : Indices}

structure Arrow (M N : G.World W) where
  pull : G.Env W → G.Env W
  finite : ∀ n, Local (fun i => prefixAt (pull i) n)
  carry : ∀ p, M.holds (box p) → N.holds (p ∘ pull)

variable {M N U : G.World W}

theorem Arrow.local_comp (h : Arrow M N) {X : Type} {f : G.Env W → X} (hf : Local f) :
    Local (f ∘ h.pull) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := h.finite n
  exact ⟨m,fun i j e => hn _ _ (hm i j e)⟩

instance : SmallCategory (G.World W) where
  Hom := Arrow
  id M := ⟨id,fun n => ⟨n,fun _ _ e => e⟩,fun _ h => M.toPoint.dropBox h⟩
  comp f g := ⟨f.pull ∘ g.pull, fun n => g.local_comp (f.finite n),
    fun p h => g.carry (p ∘ f.pull) (f.carry _ (Point.keepBox _ h))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem box_iff (M : G.World W) (p : Sentence W (G.Env W)) :
    M.holds (box p) ↔ ∀ (N : G.World W) (h : M ⟶ N), N.holds (p ∘ h.pull) := by
  refine ⟨fun a _ h => h.carry p a,fun e => ?_⟩
  by_contra hn
  obtain ⟨N,c,f⟩ := M.successor hn
  exact f (e N ⟨shift,fun n =>
    Local.shifted (f := fun i => prefixAt i n) ⟨n,fun _ _ a => a⟩,c⟩)

theorem carry_box (h : M ⟶ N) {p : Sentence W (G.Env W)} (a : M.holds (box p)) :
    N.holds (box (p ∘ h.pull)) :=
  h.carry _ (M.toPoint.keepBox a)

/-- A parameter name, before taking any quotient. -/
abbrev Name (G : Sorts) (W : Indices) (X : Type) := {f : G.Env W → X // Local f}

def transport (h : M ⟶ N) {X : Type} (x : Name G W X) : Name G W X :=
  ⟨x.val ∘ h.pull,h.local_comp x.property⟩

theorem transport_comp (h : M ⟶ N) (k : N ⟶ U) {X : Type} (x : Name G W X) :
    transport (h ≫ k) x = transport k (transport h x) := rfl

def act {X Y : Type} (f : X → Y) (x : Name G W X) : Name G W Y :=
  ⟨fun i => f (x.val i),x.property.map f⟩

theorem transport_act (h : M ⟶ N) {X Y : Type} (f : X → Y) (x : Name G W X) :
    transport h (act f x) = act f (transport h x) := rfl

theorem all_names (M : G.World W) {s : G.S} {b : G.Env W → G.D s → Tests W}
    (loc : Local b) :
    M.holds (all b) ↔ ∀ x : Name G W (G.D s), M.holds (fun i => b i (x.val i)) := by
  rw [M.forall_iff loc]
  exact ⟨fun h x => h _ x.property,fun h f g => h ⟨f,g⟩⟩

end Classicism.TwoStack.Sorts.World
