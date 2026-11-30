import Hoare.Imp

/-!
  Hoare logic for the imperative language, and its soundness with respect to
  the big-step semantics (partial correctness).
-/

namespace Imp

open Aexp Bexp

/-- Semantic Hoare triple (partial correctness): whenever `P` holds in the
initial state and `c` terminates in `σ'`, then `Q` holds in `σ'`. -/
def Triple (P : State → Prop) (c : Com) (Q : State → Prop) : Prop :=
  ∀ σ, P σ → ∀ σ', Eval c σ σ' → Q σ'

/-- The Hoare logic as an inductive derivability relation.  This is the
*syntactic* judgment `{P} c {Q}`. -/
inductive Deriv : (State → Prop) → Com → (State → Prop) → Prop where
  | skip (P : State → Prop) : Deriv P .skip P
  | assign (P : State → Prop) (x : String) (a : Aexp) :
      Deriv (fun σ => P (σ.update x (Aexp.eval σ a))) (.assign x a) P
  | seq {P Q R : State → Prop} {c₁ c₂ : Com} :
      Deriv P c₁ Q → Deriv Q c₂ R → Deriv P (.seq c₁ c₂) R
  | ite {P Q : State → Prop} {b : Bexp} {c₁ c₂ : Com} :
      Deriv (fun σ => P σ ∧ Bexp.eval σ b) c₁ Q →
      Deriv (fun σ => P σ ∧ ¬ Bexp.eval σ b) c₂ Q →
      Deriv P (.ite b c₁ c₂) Q
  | while {P : State → Prop} {b : Bexp} {c : Com} :
      Deriv (fun σ => P σ ∧ Bexp.eval σ b) c P →
      Deriv P (.while b c) (fun σ => P σ ∧ ¬ Bexp.eval σ b)
  | consequence {P P' Q Q' : State → Prop} {c : Com} :
      (∀ σ, P σ → P' σ) → Deriv P' c Q' → (∀ σ, Q' σ → Q σ) → Deriv P c Q

/-- Notation for Hoare triples. -/
scoped notation "⦃" P "⦄ " c " ⦃" Q "⦄" => Deriv P c Q

/-- Soundness of the `while` rule: an invariant preserved by the body yields a
partial-correctness statement for the loop.  The `aux` lemma generalizes the
command index so that structural induction on the derivation is possible. -/
theorem while_sound {P : State → Prop} {b : Bexp} {c : Com}
    (hbody : Triple (fun σ => P σ ∧ Bexp.eval σ b) c P) :
    Triple P (.while b c) (fun σ => P σ ∧ ¬ Bexp.eval σ b) := by
  intro σ₀ hσ₀ σ₀' he₀
  have key : ∀ {cmd : Com} {σ σ' : State}, Eval cmd σ σ' →
      ∀ (b : Bexp) (c : Com), cmd = Com.while b c →
        Triple (fun σ => P σ ∧ Bexp.eval σ b) c P →
        P σ → P σ' ∧ ¬ Bexp.eval σ' b := by
    intro cmd σ σ' he
    induction he with
    | skip => intro b c hcmd _ _; cases hcmd
    | assign => intro b c hcmd _ _; cases hcmd
    | seq _ _ _ _ => intro b c hcmd _ _; cases hcmd
    | ite_true _ _ => intro b c hcmd _ _; cases hcmd
    | ite_false _ _ => intro b c hcmd _ _; cases hcmd
    | while_true hb hc hw ihc ihw =>
        intro b c hcmd hbody' hσ
        injection hcmd with hb' hc'
        subst_vars
        exact ihw b c rfl hbody' (hbody' _ ⟨hσ, hb⟩ _ hc)
    | while_false hb =>
        intro b c hcmd _ hσ
        injection hcmd with hb' _
        subst_vars
        exact ⟨hσ, hb⟩
  exact key he₀ b c rfl hbody hσ₀

/-- Soundness: every derivable Hoare triple is semantically valid. -/
theorem Deriv.sound {P : State → Prop} {c : Com} {Q : State → Prop}
    (h : Deriv P c Q) : Triple P c Q := by
  induction h with
  | skip => intro σ hσ σ' he; cases he; exact hσ
  | assign => intro σ hσ σ' he; cases he; exact hσ
  | seq _ _ ih1 ih2 =>
      intro σ hσ σ' he
      cases he with
      | seq he1 he2 => exact ih2 _ (ih1 _ hσ _ he1) _ he2
  | ite _ _ ih1 ih2 =>
      intro σ hσ σ' he
      cases he with
      | ite_true hb he => exact ih1 _ ⟨hσ, hb⟩ _ he
      | ite_false hb he => exact ih2 _ ⟨hσ, hb⟩ _ he
  | «while» _ ihbody => exact while_sound ihbody
  | consequence hp _ hq ih =>
      intro σ hσ σ' he; exact hq _ (ih _ (hp _ hσ) _ he)

end Imp
