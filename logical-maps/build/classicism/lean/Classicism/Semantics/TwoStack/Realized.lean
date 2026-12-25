import Classicism.Semantics.TwoStack.Tracks
import Classicism.Semantics.TermInduction

/-!
# Uniform ground operations

Use one ground operation for the whole family of interpretations of
an open term. Evaluating it at a tuple of names commutes by definition
with every arrow. In particular we may curry the operation at a binder.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World

variable {B : Ground} {M N R : B.Site} {σ : Ty} {ρ : RTy} {Γ : Ctx} {Sig : Signature}

abbrev Params (B : Ground) (Γ : Ctx) := Name B.sorts B.W (IEnv B.X Γ)

def Fits (d : Params B Γ) (g : IEnv (Dom M) Γ) : Prop :=
  ∀ {σ} (v : Var Γ σ), ∃ a : Rel M (σ := σ) (act (IEnv.get v) d) (act (IEnv.get v) d),
    name a = g.get v

def bind (x : B.TermName σ) (d : Params B Γ) : Params B (σ :: Γ) :=
  ⟨fun i => .cons (x.val i) (d.val i),
    (x.property.pair d.property).map fun p => IEnv.cons (σ := σ) p.1 p.2⟩

theorem Fits.bind_arg {d : Params B Γ} {g : IEnv (Dom M) Γ} (f : Fits d g)
    {x : B.TermName σ} (a : Rel M x x) : Fits (bind x d) (.cons (name a) g) := by
  intro τ v
  cases v with
  | zero => exact ⟨a,rfl⟩
  | succ w => exact f w

theorem Fits.move_arg {d : Params B Γ} {g : IEnv (Dom M) Γ} (f : Fits d g) (h : M ⟶ N) :
    Fits (transport h d) (g.map (move h)) := by
  intro τ v
  obtain ⟨a,e⟩ := f v
  rw [IEnv.get_map,← e]
  exact ⟨a.move h,rfl⟩

theorem fits_exists (g : IEnv (Dom M) Γ) : ∃ d : Params B Γ, Fits d g := by
  induction g with
  | nil => exact ⟨⟨_,Local.const .nil⟩,by intro σ v; cases v⟩
  | cons x _ ih =>
    obtain ⟨w,a,rfl⟩ := names x
    obtain ⟨d,f⟩ := ih
    exact ⟨bind w d,f.bind_arg a⟩

def Realized (R : B.Site) (t : Term Sig Γ σ) : Prop :=
  ∃ F : IEnv B.X Γ → B.X σ, ∀ {M : B.Site} (h : R ⟶ M) (d : Params B Γ)
    (g : IEnv (Dom M) Γ), Fits d g → Tracks Sig R M (act F d) ((action Sig R).sem h t g)

theorem realizes_var (v : Var Γ σ) : Realized R (Sig := Sig) (.var v) := by
  refine ⟨IEnv.get v,?_⟩
  intro M h d g a
  obtain ⟨u,e⟩ := a v
  exact ⟨u,congrArg ((action Sig R).Incl σ M) e⟩

theorem realizes_const (c : Sig.Const) : Realized R (Γ := Γ) (.const c) := by
  refine ⟨fun _ => (B.space (Sig.typeOf c)).zero,?_⟩
  intro M h d g a
  exact ⟨(laws B _).default M,rfl⟩

theorem realizes_app {f : Term Sig Γ (σ ⇒ ρ)} {x : Term Sig Γ σ}
    (hf : Realized R f) (hx : Realized R x) : Realized R (.app f x) := by
  obtain ⟨F,p⟩ := hf
  obtain ⟨X,q⟩ := hx
  exact ⟨fun g => F g (X g),fun h d g a => tracks_app (p h d g a) (q h d g a)⟩

theorem realizes_lam {b : Term Sig (σ :: Γ) ρ} (hb : Realized R b) :
    Realized R (.lam b) := by
  obtain ⟨F,p⟩ := hb
  refine ⟨fun g x => F (.cons x g),?_⟩
  intro M h d g a
  exact tracks_arr.mpr fun N k x r =>
    p (h ≫ k) _ _ (Fits.bind_arg (a.move_arg k) r)

theorem realizes_delta {t u : Term Sig Γ σ} (e : Delta t u) (hu : Realized R u) :
    Realized R t := by
  obtain ⟨F,p⟩ := hu
  refine ⟨F,?_⟩
  intro M h d g a
  rw [Premodel.sem_delta _ e]
  exact p h d g a

end Classicism.TwoStack.Ground
