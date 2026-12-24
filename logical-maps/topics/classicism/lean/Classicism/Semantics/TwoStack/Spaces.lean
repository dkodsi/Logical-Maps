import Classicism.Semantics.TwoStack.Arrows
import Classicism.Syntax.Types

/-!
# The ground hierarchy

Package each carrier with a default and the body of its equality test.
The same outer box at every type ensures that equality is preserved
by any change of parameters. No choice of class representatives is needed.
-/
namespace Classicism.TwoStack
open Meta CategoryTheory Sorts Sorts.World Sentence

structure Ground where
  W : Indices
  E : Type
  first : E
  aux : Sorts

namespace Ground
variable (B : Ground)

structure Space where
  X : Type
  zero : X
  test : X → X → Tests B.W

def Space.same {B : Ground} (A : Space B) (x y : A.X) : Tests B.W :=
  Tests.box B.W (A.test x y)

def ind : B.Space := ⟨B.E, B.first, Tests.equal B.W⟩

def iffTest (p q : Tests B.W) : Tests B.W :=
  let a := Tests.imp B.W
  let b := Tests.absurd B.W
  a (a (a p q) (a (a q p) b)) b

def prop : B.Space :=
  ⟨Tests B.W, Tests.imp B.W (Tests.absurd B.W) (Tests.absurd B.W), B.iffTest⟩

def arrow (A C : B.Space) : B.Space where
  X := A.X → C.X
  zero := fun _ => C.zero
  test f g := Tests.all B.W fun x => Tests.all B.W fun y =>
    Tests.imp B.W (A.same x y) (C.same (f x) (g y))

noncomputable abbrev space : Ty → B.Space :=
  @Ty.rec (fun _ => B.Space) (fun _ => B.Space)
    B.ind (fun _ s => s) (fun _ => B.ind) B.prop (fun _ _ => B.arrow)

abbrev X (σ : Ty) := (B.space σ).X

noncomputable def sorts : Sorts where
  S := Ty ⊕ B.aux.S
  D := Sum.elim B.X B.aux.D
  zero := Sum.rec (fun σ => (B.space σ).zero) B.aux.zero

abbrev Site := B.sorts.World B.W
abbrev Param := B.sorts.Env B.W
abbrev TermName (σ : Ty) := Name B.sorts B.W (B.X σ)

variable {B} {σ : Ty} {ρ : RTy} {M N : B.Site}

def app (f : B.TermName (σ ⇒ ρ)) (x : B.TermName σ) : B.TermName ρ :=
  ⟨fun i => f.val i (x.val i), (f.property.pair x.property).map fun p => p.1 p.2⟩

def Rel (M : B.Site) {σ : Ty} (x y : B.TermName σ) : Prop :=
  M.holds (fun i => (B.space σ).same (x.val i) (y.val i))

theorem Rel.move {x y : B.TermName σ} (e : Rel M x y) (h : M ⟶ N) :
    Rel N (transport h x) (transport h y) :=
  carry_box (p := fun i => (B.space σ).test (x.val i) (y.val i)) h e

theorem forall_iff {f : B.Param → B.X σ → Tests B.W} (a : Local f) :
    M.holds (all f) ↔ ∀ x : B.TermName σ, M.holds (fun i => f i (x.val i)) :=
  M.all_names (s := Sum.inl σ) a

theorem rel_arr {f g : B.TermName (σ ⇒ ρ)} :
    Rel M f g ↔ ∀ (N : B.Site) (h : M ⟶ N) (x y : B.TermName σ), Rel N x y →
      Rel N (app (transport h f) x) (app (transport h g) y) := by
  unfold Rel Space.same
  change M.holds (box (fun i => (B.space (σ ⇒ ρ)).test (f.val i) (g.val i))) ↔ _
  rw [box_iff]
  refine forall_congr' fun N => forall_congr' fun h => ?_
  let u := transport h f
  let v := transport h g
  let T (p : B.X (σ ⇒ ρ) × B.X (σ ⇒ ρ)) (x y : B.X σ) :=
    Tests.imp B.W ((B.space σ).same x y) ((B.space ρ).same (p.1 x) (p.2 y))
  have l := u.property.pair v.property
  refine (forall_iff (σ := σ) (M := N) (l.map fun p x => Tests.all B.W (T p x))).trans ?_
  refine forall_congr' fun x => ?_
  refine (forall_iff (σ := σ) (M := N) ((l.pair x.property).map fun p => T p.1 p.2)).trans ?_
  exact forall_congr' fun y => N.toPoint.implication
    (fun i => (B.space σ).same (x.val i) (y.val i))
    (fun i => (B.space ρ).same (u.val i (x.val i)) (v.val i (y.val i)))

end Ground
end Classicism.TwoStack
