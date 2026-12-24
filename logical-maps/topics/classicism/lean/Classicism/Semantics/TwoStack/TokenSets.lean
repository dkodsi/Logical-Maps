import Classicism.Semantics.TwoStack.Logical

/-!
# Distinguishing codes at every point

One ground implication suffices in place of a counting formula.
If every standard proof of a test forces an equality of ground
arguments, its box implies that equality uniformly in the arguments.
-/
namespace Classicism.TwoStack
open Meta CategoryTheory Sorts Sorts.World

variable {W : Indices}

theorem Tests.box_equal {X : Type} {x y : X} {A : Tests W}
    (h : StandardRealizer W A → x = y) :
    Realizes W ident (imp W (box W A) (equal W x y)) := by
  apply id_of
  intro u cu hu
  rintro _ cl ⟨v,π,rfl,cv,hv,_⟩
  apply hu _ cl
  refine ⟨v,π,rfl,cv,?_⟩
  intro t st ht ρ cρ
  exact hv _ ⟨st.2,cρ⟩ (h ⟨t,st,ht⟩)

def tokenSet (W : Indices) (S : Set W.O) : Tests W :=
  fun π => ∃ a ∈ S, tokenTests W a π

theorem tokenSet_subset {S T : Set W.O}
    (proof : StandardRealizer W (Tests.imp W (tokenSet W S) (tokenSet W T))) :
    T ⊆ S := by
  rintro b hb
  by_contra no
  obtain ⟨t,ht,v⟩ := proof
  have tester : Realizes W (.tester b) (tokenSet W S) := by
    rintro π c ⟨a,ha,e⟩
    exact tester_realizes (a := a) (b := b) (fun h => no (h ▸ ha)) π c e
  have wins (i : Bool) : Win W i t (.push (.tester b) (.push (.token b) (.bot i))) :=
    v (.push (.tester b) (.push (.token b) (.bot i))) ⟨trivial,trivial,trivial⟩
      ⟨.tester b,_,rfl,trivial,tester,b,hb,_,rfl⟩ i
      (t.std_facts ht.1 i (fun _ => True)).1 ⟨trivial,trivial,rfl⟩
  obtain ⟨safe,fixed⟩ := t.std_facts ht.1 false (· = b)
  apply (wins false).switch b safe ⟨rfl,rfl,rfl⟩
  rw [fixed]
  exact wins true

theorem Sentence.by_points {I : Type} {p : Sentence W I}
    (e : ∀ M : Point W I, M.holds p) : Tests.Valid W p := by
  by_contra no
  obtain ⟨M,_,m⟩ := Point.extend (Γ := ∅) (p := p) (fun d => no d.empty)
  exact m (e M)

theorem standard_of_points {p : Tests W}
    (e : ∀ M : Sentence.Point W Unit, M.holds (fun _ => p)) :
    StandardRealizer W p := by
  obtain ⟨t,s,h⟩ := Sentence.by_points (p := fun _ => p) e
  exact ⟨t,s,h ()⟩

namespace Ground
variable {B : Ground}
theorem tokenSet_injective {S T : Set B.W.O}
    (h : StandardRealizer B.W (B.iffTest (tokenSet B.W S) (tokenSet B.W T))) : S = T := by
  have both (M : Sentence.Point B.W Unit) :
      M.holds (fun _ => Tests.imp B.W (tokenSet B.W S) (tokenSet B.W T)) ∧
      M.holds (fun _ => Tests.imp B.W (tokenSet B.W T) (tokenSet B.W S)) := by
    obtain ⟨u,c,e⟩ := h
    let P : Sentence B.W Unit := fun _ => Tests.imp B.W (tokenSet B.W S) (tokenSet B.W T)
    let Q : Sentence B.W Unit := fun _ => Tests.imp B.W (tokenSet B.W T) (tokenSet B.W S)
    have t : M.holds (Sentence.neg (Sentence.imp P (Sentence.neg Q))) :=
      M.valid ⟨u,c,fun _ => e⟩
    rw [Sentence.Point.neg_iff,M.implication,Sentence.Point.neg_iff] at t
    change M.holds P ∧ M.holds Q
    tauto
  exact Set.Subset.antisymm (tokenSet_subset (standard_of_points fun M => (both M).2))
    (tokenSet_subset (standard_of_points fun M => (both M).1))

end Ground
end Classicism.TwoStack
