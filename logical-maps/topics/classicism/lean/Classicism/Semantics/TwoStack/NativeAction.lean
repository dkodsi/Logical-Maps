import Classicism.Semantics.TwoStack.Domains
import Classicism.Semantics.ActionFacts

/-!
# An action on two-stack classes

Extensionality at arrow types uses arguments at the target, which need
not come from the source. A constant can be interpreted by any inner
element. We use the ground defaults throughout.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World

noncomputable section
variable {B : Ground}

abbrev inner (B : Ground) (σ : Ty) : B.Site ⥤ Type where
  obj w := Dom w σ
  map h := TypeCat.ofHom (move h σ)
  map_id _ := by ext x; exact move_id x
  map_comp h k := by ext x; exact move_comp h k x

def incl : ∀ (ρ : RTy) (M : B.Site), Dom M ρ → RawR B.inner ρ M
  | .t, M, p => {i : Σ N, M ⟶ N | trueAt (move i.2 _ p)}
  | .arr _ ρ, _, f => fun N h x => incl ρ N (ap (move h _ f) x)

theorem incl_map : ∀ (ρ : RTy) {M N : B.Site} (h : M ⟶ N) (x : Dom M ρ),
    incl ρ N (move h _ x) = RawR.map B.inner ρ h (incl ρ M x)
  | .t, _, _, h, x => by ext ⟨u, i⟩; simp only [incl,RawR.map,Set.mem_ofPred_eq,move_comp]
  | .arr _ _, _, _, h, x => by funext u i z; simp only [incl,RawR.map,move_comp]

theorem incl_injective : ∀ (ρ : RTy) (M : B.Site), Function.Injective (incl ρ M)
  | .t, M, _, _, e => ext_t fun N h =>
    iff_of_eq (congrArg (fun S => (⟨N,h⟩ : Σ v, M ⟶ v) ∈ S) e)
  | .arr _ ρ, _, _, _, e => ext_arr fun N h x =>
    incl_injective ρ N (congrFun (congrFun (congrFun e N) h) x)

abbrev action (Sig : Signature) (M : B.Site) : Premodel Sig B.Site where
  W₀ := M
  inner := B.inner
  nonempty_e N := ⟨name ((laws B .e).default N)⟩
  incl := incl
  incl_map ρ _ _ := incl_map ρ
  incl_injective := incl_injective
  wellBehaved σ ρ w v u f h i x := by
    change RawR.map B.inner ρ i (incl ρ v (ap (move h _ f) x)) =
      incl ρ u (ap (move (h ≫ i) _ f) (move i σ x))
    rw [← incl_map,move_ap,move_comp]
  app_inner _ _ _ _ _ _ _ := ⟨_,rfl⟩
  I c := name ((laws B (Sig.typeOf c)).default M)

end
end Classicism.TwoStack.Ground
