import Classicism.Semantics.TwoStack.Equivalence
import Classicism.Semantics.Action

/-!
# The two-stack domains and their action

At a point take just the names related to themselves, then identify
related names. All the operations descend along this quotient.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {σ : Ty} {ρ : RTy} {M N U : B.Site}

abbrev Good (M : B.Site) (σ : Ty) := {x : B.TermName σ // Rel M x x}

def same (M : B.Site) (σ : Ty) : Setoid (Good M σ) where
  r x y := Rel M x.val y.val
  iseqv := ⟨fun x => x.property, (laws B σ).sym, (laws B σ).trans⟩

abbrev Dom (M : B.Site) (σ : Ty) := Quotient (same M σ)

def name {x : B.TermName σ} (e : Rel M x x) : Dom M σ := Quotient.mk _ ⟨x,e⟩

theorem name_eq {x y : B.TermName σ} {a : Rel M x x} {b : Rel M y y} :
    name a = name b ↔ Rel M x y :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

theorem names (d : Dom M σ) : ∃ (x : B.TermName σ) (a : Rel M x x), name a = d :=
  Quotient.inductionOn d fun x => ⟨x.val,x.property,rfl⟩

noncomputable def move (h : M ⟶ N) (σ : Ty) : Dom M σ → Dom N σ :=
  Quotient.map (fun x : Good M σ => (⟨transport h x.val,x.property.move h⟩ : Good N σ))
    (fun _ _ e => Rel.move e h)

theorem move_id (x : Dom M σ) : move (𝟙 M) σ x = x := Quotient.inductionOn x fun _ => rfl

theorem move_comp (h : M ⟶ N) (k : N ⟶ U) (x : Dom M σ) :
    move (h ≫ k) σ x = move k σ (move h σ x) := Quotient.inductionOn x fun _ => rfl

theorem rel_app {f g : B.TermName (σ ⇒ ρ)} {x y : B.TermName σ}
    (e : Rel M f g) (r : Rel M x y) : Rel M (app f x) (app g y) :=
  rel_arr.mp e M (𝟙 M) x y r

def ap (f : Dom M (σ ⇒ ρ)) (x : Dom M σ) : Dom M ρ :=
  Quotient.map₂ (fun f x => (⟨app f.val x.val,rel_app f.property x.property⟩ : Good M ρ))
    (fun _ _ e _ _ r => rel_app e r) f x

def trueAt (p : Dom M .t) : Prop :=
  Quotient.lift (fun p : Good M .t => M.holds p.val.val)
    (fun _ _ e => propext (rel_t.mp e M (𝟙 M))) p

theorem move_ap (h : M ⟶ N) (f : Dom M (σ ⇒ ρ)) (x : Dom M σ) :
    move h _ (ap f x) = ap (move h _ f) (move h _ x) :=
  Quotient.inductionOn₂ f x fun _ _ => rfl

theorem ext_t {p q : Dom M .t}
    (e : ∀ (N : B.Site) (h : M ⟶ N), trueAt (move h _ p) ↔ trueAt (move h _ q)) : p = q := by
  obtain ⟨x,a,rfl⟩ := names p
  obtain ⟨y,b,rfl⟩ := names q
  exact name_eq.mpr (rel_t.mpr e)

theorem ext_arr {f g : Dom M (σ ⇒ ρ)}
    (e : ∀ (N : B.Site) (h : M ⟶ N) (x : Dom N σ),
      ap (move h _ f) x = ap (move h _ g) x) : f = g := by
  obtain ⟨f,a,rfl⟩ := names f
  obtain ⟨g,b,rfl⟩ := names g
  apply name_eq.mpr
  apply rel_arr.mpr
  intro N h x y r
  have xx := (laws B σ).trans r ((laws B σ).sym r)
  have yy := (laws B σ).trans ((laws B σ).sym r) r
  apply (name_eq (a := rel_app (a.move h) xx) (b := rel_app (b.move h) yy)).mp
  exact (e N h (name xx)).trans (congrArg (ap (move h _ (name b))) (show name xx = name yy from name_eq.mpr r))

end Classicism.TwoStack.Ground
