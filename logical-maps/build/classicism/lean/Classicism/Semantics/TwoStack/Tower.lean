import Mathlib.Data.Set.Basic

/-!
# The tower obstruction to a transversal

The order is the strict comparison at *both* atoms. A tower is required
to be well ordered only for subsets definable in the auxiliary structure.
The union used in the proof ranges over these towers alone.
-/
namespace Classicism.TwoStack

/-- Data for §§10–11. In the intended application `Obj` is the
auxiliary ordinal sort, and `Code` is the individual sort. -/
structure Coding where
  Obj : Type
  Code : Type
  lt : Obj → Obj → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  field : Code → Set Obj
  length : Code → Obj
  bound : ∀ c x, x ∈ field c → lt x (length c)
  definable : Set Obj → Prop

namespace Coding
variable (D : Coding)

def Chain (S : Set D.Obj) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.lt x y ∨ D.lt y x

def Below (S : Set D.Obj) (x : D.Obj) : Set D.Obj := {y | y ∈ S ∧ D.lt y x}

def Common (S T : Set D.Obj) : Set D.Obj :=
  {x | x ∈ S ∧ x ∈ T ∧ D.Below S x = D.Below T x}

def Least (S : Set D.Obj) (x : D.Obj) := x ∈ S ∧ ∀ y ∈ S, x ≠ y → D.lt x y

def Selected (F : Set D.Code) :=
  ∀ z, ∃ c ∈ F, D.field c = D.field z ∧ ∀ d ∈ F, D.field d = D.field z → c = d

structure Tower (F : Set D.Code) (S : Set D.Obj) : Prop where
  defined : D.definable S
  chain : D.Chain S
  least : ∀ X, D.definable X → X ⊆ S → X.Nonempty → ∃ x, D.Least X x
  step : ∀ x ∈ S, ∃ c ∈ F, D.field c = D.Below S x ∧ D.length c = x

def All (F : Set D.Code) : Set D.Obj := {x | ∃ S, D.Tower F S ∧ x ∈ S}

/-- These are closure and boundedness obligations, without any
well-foundedness of the external order. -/
structure Laws : Prop where
  inter : ∀ {S T}, D.definable S → D.definable T → D.definable (S ∩ T)
  diff : ∀ {S T}, D.definable S → D.definable T → D.definable (S \ T)
  insert : ∀ {S}, D.definable S → ∀ x, D.definable (Insert.insert x S)
  common : ∀ {S T}, D.definable S → D.definable T → D.definable (D.Common S T)
  bounded : ∀ {S}, D.definable S → D.Chain S → ∃ b, ∀ x ∈ S, D.lt x b
  code : ∀ {S}, D.definable S → ∀ b, (∀ x ∈ S, D.lt x b) → ∃ c, D.field c = S

variable {D} {F : Set D.Code} {S T : Set D.Obj}

theorem down {x y : D.Obj} (hx : x ∈ D.Common S T) (hy : y ∈ D.Below S x) :
    y ∈ D.Common S T := by
  have ht : y ∈ D.Below T x := hx.2.2 ▸ hy
  refine ⟨hy.1, ht.1, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, lt⟩
    have h : z ∈ D.Below S x := ⟨hz, D.trans lt hy.2⟩
    rw [hx.2.2] at h
    exact ⟨h.1, lt⟩
  · rintro ⟨hz, lt⟩
    have h : z ∈ D.Below T x := ⟨hz, D.trans lt ht.2⟩
    rw [← hx.2.2] at h
    exact ⟨h.1, lt⟩

theorem common_symm : D.Common S T = D.Common T S := by
  ext x
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

theorem cut {x : D.Obj} (chain : D.Chain S) (hx : D.Least (S \ D.Common S T) x) :
    D.Below S x = D.Common S T := by
  ext y
  constructor
  · intro hy
    by_contra hn
    have ne : x ≠ y := fun h => D.irrefl y (h ▸ hy.2)
    exact D.irrefl x (D.trans (hx.2 y ⟨hy.1, hn⟩ ne) hy.2)
  · intro hy
    refine ⟨hy.1, ?_⟩
    have ne : x ≠ y := fun h => hx.1.2 (h.symm ▸ hy)
    exact (chain x hx.1.1 y hy.1 ne).resolve_left (fun lt => hx.1.2 (down hy ⟨hx.1.1, lt⟩))

theorem compare (L : D.Laws) (sel : D.Selected F)
    (s : D.Tower F S) (t : D.Tower F T) :
    S ⊆ D.Common S T ∨ T ⊆ D.Common S T := by
  classical
  by_cases left : S ⊆ D.Common S T
  · exact .inl left
  right
  by_contra right
  have d := L.common s.defined t.defined
  obtain ⟨x, hx⟩ := s.least _ (L.diff s.defined d) (fun _ h => h.1) (Set.not_subset.mp left)
  obtain ⟨y, hy⟩ := t.least _ (L.diff t.defined d) (fun _ h => h.1) (Set.not_subset.mp right)
  have ax := cut s.chain hx
  have ay : D.Below T y = D.Common S T := by
    rw [common_symm]
    rw [common_symm] at hy
    exact cut t.chain hy
  obtain ⟨c, hc, ec, lc⟩ := s.step x hx.1.1
  obtain ⟨b, hb, eb, lb⟩ := t.step y hy.1.1
  obtain ⟨a, _, _, unique⟩ := sel c
  have eq : c = b := (unique _ hc rfl).symm.trans
    (unique _ hb (eb.trans (ay.trans (ec.trans ax).symm)))
  have xy := lc.symm.trans ((congrArg D.length eq).trans lb)
  subst xy
  exact hx.1.2 ⟨hx.1.1, hy.1.1, ax.trans ay.symm⟩


theorem initial (L : D.Laws) (sel : D.Selected F) (s : D.Tower F S) {x} (hx : x ∈ S) :
    D.Below (D.All F) x = D.Below S x := by
  ext y
  constructor
  · rintro ⟨⟨T,t,hy⟩, lt⟩
    rcases compare L sel s t with h | h
    · rw [(h hx).2.2]
      exact ⟨hy,lt⟩
    · exact ⟨(h hy).1, lt⟩
  · rintro ⟨hy, lt⟩
    exact ⟨⟨S, s, hy⟩, lt⟩

theorem all_tower (L : D.Laws) (sel : D.Selected F) (d : D.definable (D.All F)) :
    D.Tower F (D.All F) := by
  have chain : D.Chain (D.All F) := by
    rintro x ⟨S,s,hx⟩ y ⟨T,t,hy⟩ ne
    rcases compare L sel s t with h | h
    · exact t.chain x (h hx).2.1 y hy ne
    · exact s.chain x hx y (h hy).1 ne
  refine ⟨d, chain, ?_, ?_⟩
  · rintro X dX sub ⟨x,hx⟩
    obtain ⟨S,s,xS⟩ := sub hx
    obtain ⟨a, ha, least⟩ := s.least _ (L.inter dX s.defined)
      (fun _ h => h.2) ⟨x, hx, xS⟩
    refine ⟨a, ha.1, ?_⟩
    intro b hb ne
    apply (chain a (sub ha.1) b (sub hb) ne).resolve_right
    intro lt
    have h : b ∈ D.Below (D.All F) a := ⟨sub hb, lt⟩
    rw [initial L sel s ha.2] at h
    exact D.irrefl b (D.trans lt (least b ⟨hb, h.1⟩ ne))
  · rintro x ⟨S,s,hx⟩
    rw [initial L sel s hx]
    exact s.step x hx

theorem extend (L : D.Laws) (s : D.Tower F S) (c : D.Code) (hc : c ∈ F) (ec : D.field c = S) :
    D.Tower F (insert (D.length c) S) := by
  have lt : ∀ x ∈ S, D.lt x (D.length c) := fun x hx => D.bound c x (ec.symm ▸ hx)
  refine ⟨L.insert s.defined _, ?_, ?_, ?_⟩
  · rintro x (rfl | hx) y (rfl | hy) ne
    · exact False.elim (ne rfl)
    · exact .inr (lt y hy)
    · exact .inl (lt x hx)
    · exact s.chain x hx y hy ne
  · intro X dX sub ne
    by_cases meet : (X ∩ S).Nonempty
    · obtain ⟨a, ha, lower⟩ := s.least _ (L.inter dX s.defined) (fun _ h => h.2) meet
      refine ⟨a, ha.1, ?_⟩
      intro y hy diff
      rcases sub hy with rfl | yS
      · exact lt a ha.2
      · exact lower y ⟨hy,yS⟩ diff
    · have eq : ∀ x ∈ X, x = D.length c := by
        intro x hx
        exact (sub hx).resolve_right (fun h => meet ⟨x,hx,h⟩)
      obtain ⟨a,ha⟩ := ne
      exact ⟨a, ha, fun y hy h => False.elim (h ((eq a ha).trans (eq y hy).symm))⟩
  · rintro x (rfl | hx)
    · refine ⟨c, hc, ec.trans ?_, rfl⟩
      ext y
      exact ⟨fun h => ⟨Or.inr h, lt y h⟩,
        fun h => h.1.resolve_left (fun e => D.irrefl _ (e ▸ h.2))⟩
    · have below : D.Below (insert (D.length c) S) x = D.Below S x := by
        ext y
        constructor
        · rintro ⟨rfl | hy, h⟩
          · exact False.elim (D.irrefl x (D.trans (lt x hx) h))
          · exact ⟨hy,h⟩
        · exact fun h => ⟨Or.inr h.1,h.2⟩
      rw [below]
      exact s.step _ hx

/-- Lemma 6. Only the union for this one proposed selector needs to
be definable. In the application this follows by quantifying over
parameters for definable sets. -/
theorem no_selector (L : D.Laws) (d : D.definable (D.All F)) : ¬ D.Selected F := by
  intro sel
  have s := all_tower L sel d
  obtain ⟨b, hb⟩ := L.bounded d s.chain
  obtain ⟨z, hz⟩ := L.code d b hb
  obtain ⟨c, hc, ec, _⟩ := sel z
  have eq := ec.trans hz
  have last : D.length c ∈ D.All F := ⟨_, extend L s c hc eq, Or.inl rfl⟩
  exact D.irrefl _ (D.bound c _ (eq.symm ▸ last))

end Coding
end Classicism.TwoStack

namespace Classicism.TwoStack.Coding
variable {D : Coding}

/-- The two atom projections of the auxiliary ordinal sort. `list`
only asks for the listing of the members of a definable field matching
a supplied coordinate. Its last clause is the bound for the list at
zero, obtained in the ground by regularity. -/
structure Coordinates (D : Coding) where
  Value : Bool → Type
  coord : ∀ i, D.Obj → Value i
  less : ∀ i, Value i → Value i → Prop
  strict : ∀ i x, ¬ less i x x
  lt_iff : ∀ x y, D.lt x y ↔ ∀ i, less i (coord i x) (coord i y)
  zero : D.Obj
  paste : ∀ x y, ∃ z, coord false z = coord false x ∧ coord true z = coord true y
  Index : Type
  list : ∀ S, D.definable S → ∀ i, ∃ (g : D.Obj → Index → D.Obj) (b : D.Obj),
    (∀ x, (∃ y ∈ S, coord (!i) y = coord (!i) x) →
      ∃ n, g x n ∈ S ∧ coord (!i) (g x n) = coord (!i) x) ∧
    (∀ x y n, coord i x = coord i y → coord i (g x n) = coord i (g y n)) ∧
    ∀ n, less i (coord i (g zero n)) (coord i b)

/-- Lemma 5. Read a list indexed at one atom, with the other
coordinate forced to be zero. -/
theorem Coordinates.bounded (P : Coordinates D) {S : Set D.Obj}
    (d : D.definable S) (chain : D.Chain S) : ∃ b, ∀ x ∈ S, D.lt x b := by
  have pin (i : Bool) (x y) (hx : x ∈ S) (hy : y ∈ S)
      (eq : P.coord i x = P.coord i y) : x = y := by
    by_contra ne
    rcases chain x hx y hy ne with lt | lt
    · exact P.strict i _ (eq ▸ (P.lt_iff _ _).1 lt i)
    · exact P.strict i _ (eq ▸ (P.lt_iff _ _).1 lt i)
  have at_coord (i : Bool) : ∃ b, ∀ y ∈ S, P.less i (P.coord i y) (P.coord i b) := by
    obtain ⟨g, b, pick, respects, small⟩ := P.list S d i
    refine ⟨b, fun y hy => ?_⟩
    have : ∃ x, P.coord i x = P.coord i P.zero ∧ P.coord (!i) x = P.coord (!i) y := by
      cases i
      · exact P.paste P.zero y
      · obtain ⟨x,h,k⟩ := P.paste y P.zero
        exact ⟨x,k,h⟩
    obtain ⟨x, h0, hx⟩ := this
    obtain ⟨n, hn, e⟩ := pick x ⟨y, hy, hx.symm⟩
    have eq := pin (!i) y (g x n) hy hn (hx.symm.trans e.symm)
    rw [eq, respects x P.zero n h0]
    exact small n
  obtain ⟨a,ha⟩ := at_coord false
  obtain ⟨b,hb⟩ := at_coord true
  obtain ⟨z,u,v⟩ := P.paste a b
  refine ⟨z, fun x hx => (P.lt_iff _ _).2 ?_⟩
  intro i
  cases i
  · rw [u]; exact ha x hx
  · rw [v]; exact hb x hx

end Classicism.TwoStack.Coding
