import Classicism.Semantics.TwoStack.NativeAction

/-!
# When does a name represent an outer value?

These two tests let us verify comprehension without a second
interpretation of the object language or a second substitution theorem.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {M N : B.Site} {σ : Ty} {ρ : RTy}

def Tracks (Sig : Signature) (R : B.Site) (M : B.Site) {σ : Ty} (x : B.TermName σ)
    (a : RawT B.inner σ M) : Prop :=
  ∃ d : Rel M x x, (action Sig R).Incl σ M (name d) = a

variable {Sig : Signature} {R : B.Site}

theorem tracks_t {x : B.TermName .t} {p : RawR B.inner .t M} :
    Tracks Sig R M x p ↔ ∀ (N : B.Site) (h : M ⟶ N),
      (N.holds (transport h x).val ↔ (⟨N,h⟩ : Σ U, M ⟶ U) ∈ p) := by
  constructor
  · rintro ⟨d,rfl⟩ N h
    exact Iff.rfl
  · intro e
    refine ⟨rel_t.mpr fun _ _ => .rfl,?_⟩
    apply Set.ext
    exact fun ⟨N,h⟩ => e N h

theorem tracks_arr {f : B.TermName (σ ⇒ ρ)} {F : RawR B.inner (σ ⇒ ρ) M} :
    Tracks Sig R M f F ↔ ∀ (N : B.Site) (h : M ⟶ N) (x : B.TermName σ)
      (a : Rel N x x), Tracks Sig R N (app (transport h f) x) (F N h (name a)) := by
  constructor
  · rintro ⟨d,rfl⟩ N h x a
    exact ⟨rel_app (d.move h) a,rfl⟩
  · intro e
    have self : Rel M f f := by
      apply rel_arr.mpr
      intro N h x y r
      have xx := (laws B σ).trans r ((laws B σ).sym r)
      have yy := (laws B σ).trans ((laws B σ).sym r) r
      obtain ⟨a,ha⟩ := e N h x xx
      obtain ⟨b,hb⟩ := e N h y yy
      rw [show name xx = name yy from name_eq.mpr r] at ha
      exact (name_eq (a := a) (b := b)).mp
        ((action Sig R).Incl_injective _ _ (ha.trans hb.symm))
    refine ⟨self,?_⟩
    funext N h z
    obtain ⟨x,a,rfl⟩ := names z
    exact (e N h x a).choose_spec

theorem tracks_app {f : B.TermName (σ ⇒ ρ)} {F : RawR B.inner (σ ⇒ ρ) M}
    {x : B.TermName σ} {X : RawT B.inner σ M}
    (p : Tracks Sig R M f F) (q : Tracks Sig R M x X) :
    Tracks Sig R M (app f x) ((action Sig R).apply F X) := by
  obtain ⟨a,rfl⟩ := q
  rw [Premodel.apply_Incl]
  exact tracks_arr.mp p M (𝟙 M) x a

end Classicism.TwoStack.Ground
