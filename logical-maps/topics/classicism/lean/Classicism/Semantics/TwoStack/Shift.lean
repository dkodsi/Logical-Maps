import Classicism.Semantics.TwoStack.Fitelson

/-!
# An internal shift on a copy of the individuals

An embedding of the ground individuals into themselves reflects equality
at every world. For two copies C and D, the graph C(u) ↦ D(u) is a
relation in the model. We will take D to be C after a non-surjective shift.
-/
namespace Classicism.TwoStack.Ground
open Meta CategoryTheory Sorts Sorts.World
variable {B : Ground} {σ : Meta.Ty} {M : B.Site}

namespace Copy

def pre (C : B.Copy σ) (s : B.E ↪ B.E) : B.Copy σ where
  put u := C.put (s u)
  exactRel M x y := by
    refine (C.exactRel M (act s x) (act s y)).trans ?_
    rw [rel_e_iff,rel_e_iff]
    exact ⟨fun h => Sentence.Point.Full.mono h fun _ e => s.injective e,
      fun h => Sentence.Point.Full.mono h fun _ e => congrArg s e⟩

variable (C D : B.Copy σ)

private def graph (x y : B.X σ) : Tests B.W :=
  existsTest B.W fun z => both B.W
    ((B.space σ).same (C.put z) x) ((B.space σ).same (D.put z) y)

private theorem graph_iff {x y : B.TermName σ} (b : Rel M x x) (c : Rel M y y) :
    M.holds (fun i => C.graph D (x.val i) (y.val i)) ↔
      ∃ u, C.toFun M u = name b ∧ D.toFun M u = name c := by
  let T (p : B.X σ × B.X σ) (z : B.E) :=
    both B.W ((B.space σ).same (C.put z) p.1) ((B.space σ).same (D.put z) p.2)
  refine (existsTest_iff (M := M) (covers B .e) ((x.property.pair y.property).map T)).trans ?_
  constructor
  · rintro ⟨z,h⟩
    have e := (M.both_iff _ _).mp h
    exact ⟨name (rel_e_refl M z),name_eq.mpr e.1,name_eq.mpr e.2⟩
  · rintro ⟨u,h,e⟩
    obtain ⟨z,_,rfl⟩ := names u
    exact ⟨z,(M.both_iff _ _).mpr ⟨name_eq.mp h,name_eq.mp e⟩⟩

theorem linkage (M : B.Site) :
    ∃ U : Dom M (Binary σ σ), ∀ x y, related U x y ↔
      ∃ u, C.toFun M u = x ∧ D.toFun M u = y := by
  let v : B.TermName (Binary σ σ) := ⟨_,Local.const (C.graph D)⟩
  have h : Rel M v v := by
    apply rel_arr.mpr
    intro N _ x x' b
    apply rel_arr.mpr
    intro T j y y' d
    apply rel_t.mpr
    intro L k
    have e := (b.move j).move k
    have r := d.move k
    have f := laws B σ
    refine (C.graph_iff D (f.trans e (f.sym e)) (f.trans r (f.sym r))).trans ?_
    refine Iff.trans ?_ (C.graph_iff D (f.trans (f.sym e) e) (f.trans (f.sym r) r)).symm
    exact exists_congr fun _ => and_congr (iff_of_eq (congrArg _ (name_eq.mpr e)))
      (iff_of_eq (congrArg _ (name_eq.mpr r)))
  refine ⟨name h,fun x y => ?_⟩
  obtain ⟨_,b,rfl⟩ := names x
  obtain ⟨_,c,rfl⟩ := names y
  exact C.graph_iff D b c

end Copy
end Classicism.TwoStack.Ground
