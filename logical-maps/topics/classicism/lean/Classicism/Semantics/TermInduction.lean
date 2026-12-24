import Classicism.Syntax.Conversion

/-! Induction on syntax with one clause for the δ unfoldings of the
subscripted operators. This gives a single induction principle for the semantic clauses. -/
namespace Classicism.Meta.Term

variable {Sig : Signature}

structure LogicalInduction (P : ∀ {Γ σ}, Term Sig Γ σ → Prop) : Prop where
  var : ∀ {Γ σ} (v : Var Γ σ), P (.var v)
  const : ∀ {Γ} (c : Sig.Const), P (Γ := Γ) (.const c)
  app : ∀ {Γ σ} {ρ : RTy} {f : Term Sig Γ (σ ⇒ ρ)} {x : Term Sig Γ σ},
    P f → P x → P (.app f x)
  lam : ∀ {Γ σ} {ρ : RTy} {b : Term Sig (σ :: Γ) ρ}, P b → P (.lam b)
  and : ∀ {Γ}, P (Γ := Γ) .and
  or : ∀ {Γ}, P (Γ := Γ) .or
  not : ∀ {Γ}, P (Γ := Γ) .not
  allQ : ∀ {Γ} (σ : Ty), P (Γ := Γ) (.all σ)
  ex : ∀ {Γ} (σ : Ty), P (Γ := Γ) (.ex σ)
  eq : ∀ {Γ} (σ : Ty), P (Γ := Γ) (.eq σ)
  delta : ∀ {Γ σ} {a b : Term Sig Γ σ}, Delta a b → P b → P a

namespace LogicalInduction
variable {P : ∀ {Γ σ}, Term Sig Γ σ → Prop} (L : LogicalInduction P)
include L

theorem op_constR : ∀ (ρ : RTy) {Γ : Ctx}, P (Γ := Γ) (.constR ρ)
  | .t, _ => by
    apply L.delta
    · unfold Delta; rfl
    exact L.lam (L.var _)
  | .arr σ ρ, _ => by
    apply L.delta
    · unfold Delta; rfl
    exact L.lam (L.lam
      (L.app (op_constR ρ) (L.var _)))

theorem op_negR : ∀ (ρ : RTy) {Γ : Ctx}, P (Γ := Γ) (.negR ρ)
  | .t, _ => by
    apply L.delta
    · unfold Delta; rfl
    exact L.not
  | .arr σ ρ, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.allQ | exact op_negR ρ

theorem op_andR : ∀ (ρ : RTy) {Γ : Ctx}, P (Γ := Γ) (.andR ρ)
  | .t, _ => by
    apply L.delta
    · unfold Delta; rfl
    exact L.and
  | .arr σ ρ, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.allQ | exact op_andR ρ

theorem op_orR : ∀ (ρ : RTy) {Γ : Ctx}, P (Γ := Γ) (.orR ρ)
  | .t, _ => by
    apply L.delta
    · unfold Delta; rfl
    exact L.or
  | .arr σ ρ, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.allQ | exact op_orR ρ

theorem op_coextR : ∀ (ρ : RTy) {Γ : Ctx}, P (Γ := Γ) (.coextR ρ)
  | .t, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.not | apply L.or
      | apply L.and
  | .arr σ ρ, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.allQ | exact op_coextR ρ

theorem op_boxR : ∀ (ρ : RTy) {Γ : Ctx}, P (Γ := Γ) (.boxR ρ)
  | .t, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.not | apply L.or
      | apply L.eq | apply L.allQ
  | .arr σ ρ, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.allQ | exact op_boxR ρ

theorem op_inclR : ∀ (ρ : RTy) {Γ : Ctx}, P (Γ := Γ) (.inclR ρ)
  | .t, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.not | apply L.or
  | .arr σ ρ, _ => by
    apply L.delta
    · unfold Delta; rfl
    repeat' first
      | apply L.lam | apply L.app
      | apply L.var | apply L.allQ | exact op_inclR ρ



/-- Variables, constants, the six primitives, application, abstraction and δ suffice. -/
theorem all {Γ : Ctx} {σ : Ty} (t : Term Sig Γ σ) : P t := by
  induction t with
  | var v => exact L.var v
  | const c => exact L.const c
  | app _ _ hf hx => exact L.app hf hx
  | lam _ hb => exact L.lam hb
  | and => exact L.and
  | or => exact L.or
  | not => exact L.not
  | all σ => exact L.allQ σ
  | ex σ => exact L.ex σ
  | eq σ => exact L.eq σ
  | constR ρ => exact L.op_constR ρ
  | negR ρ => exact L.op_negR ρ
  | andR ρ => exact L.op_andR ρ
  | orR ρ => exact L.op_orR ρ
  | coextR ρ => exact L.op_coextR ρ
  | boxR ρ => exact L.op_boxR ρ
  | inclR ρ => exact L.op_inclR ρ

end LogicalInduction
end Classicism.Meta.Term
