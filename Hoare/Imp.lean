/-
  A minimal imperative language (IMP) with a big-step (natural) semantics.

  This file is self-contained: it only depends on Lean core / Std, not on Mathlib.
-/

namespace Imp

/-- A program state is a mapping from variable names to integers. -/
abbrev State := String → Int

namespace State

/-- `update σ x v` is the state that agrees with `σ` everywhere except that
`x` is mapped to `v`. -/
def update (σ : State) (x : String) (v : Int) : State :=
  fun y => if y = x then v else σ y

@[simp] theorem update_same (σ : State) (x : String) (v : Int) :
    σ.update x v x = v := by
  simp [update]

@[simp] theorem update_of_ne (σ : State) {x y : String} (v : Int) (h : y ≠ x) :
    σ.update x v y = σ y := by
  simp [update, h]

end State

/-- Arithmetic expressions. -/
inductive Aexp : Type where
  | num : Int → Aexp
  | var : String → Aexp
  | add : Aexp → Aexp → Aexp
  | sub : Aexp → Aexp → Aexp
  | mul : Aexp → Aexp → Aexp
  deriving Repr

/-- Boolean expressions (as propositions). -/
inductive Bexp : Type where
  | btrue : Bexp
  | bfalse : Bexp
  | lt : Aexp → Aexp → Bexp
  | le : Aexp → Aexp → Bexp
  | not : Bexp → Bexp
  | and : Bexp → Bexp → Bexp
  deriving Repr

/-- Commands of the imperative language. -/
inductive Com : Type where
  | skip : Com
  | assign : String → Aexp → Com
  | seq : Com → Com → Com
  | ite : Bexp → Com → Com → Com
  | while : Bexp → Com → Com
  deriving Repr

namespace Aexp

/-- Denotational evaluation of arithmetic expressions. -/
def eval (σ : State) : Aexp → Int
  | .num n => n
  | .var x => σ x
  | .add a b => eval σ a + eval σ b
  | .sub a b => eval σ a - eval σ b
  | .mul a b => eval σ a * eval σ b

@[simp] theorem eval_num (σ : State) (n : Int) : eval σ (.num n) = n := rfl
@[simp] theorem eval_var (σ : State) (x : String) : eval σ (.var x) = σ x := rfl
@[simp] theorem eval_add (σ : State) (a b : Aexp) :
    eval σ (.add a b) = eval σ a + eval σ b := rfl
@[simp] theorem eval_sub (σ : State) (a b : Aexp) :
    eval σ (.sub a b) = eval σ a - eval σ b := rfl
@[simp] theorem eval_mul (σ : State) (a b : Aexp) :
    eval σ (.mul a b) = eval σ a * eval σ b := rfl

end Aexp

namespace Bexp

/-- Denotational evaluation of boolean expressions, as a proposition. -/
def eval (σ : State) : Bexp → Prop
  | .btrue => True
  | .bfalse => False
  | .lt a b => Aexp.eval σ a < Aexp.eval σ b
  | .le a b => Aexp.eval σ a ≤ Aexp.eval σ b
  | .not b => ¬ eval σ b
  | .and a b => eval σ a ∧ eval σ b

@[simp] theorem eval_lt_iff (σ : State) (a b : Aexp) :
    eval σ (.lt a b) ↔ Aexp.eval σ a < Aexp.eval σ b := Iff.rfl
@[simp] theorem eval_le_iff (σ : State) (a b : Aexp) :
    eval σ (.le a b) ↔ Aexp.eval σ a ≤ Aexp.eval σ b := Iff.rfl

end Bexp

/-- Big-step (natural) semantics: `Eval c σ σ'` means that the command `c`,
started in state `σ`, terminates in state `σ'`. -/
inductive Eval : Com → State → State → Prop where
  | skip (σ : State) : Eval .skip σ σ
  | assign (σ : State) (x : String) (a : Aexp) :
      Eval (.assign x a) σ (σ.update x (Aexp.eval σ a))
  | seq {c₁ c₂ : Com} {σ σ₁ σ₂ : State} :
      Eval c₁ σ σ₁ → Eval c₂ σ₁ σ₂ → Eval (.seq c₁ c₂) σ σ₂
  | ite_true {b : Bexp} {c₁ c₂ : Com} {σ σ' : State} :
      Bexp.eval σ b → Eval c₁ σ σ' → Eval (.ite b c₁ c₂) σ σ'
  | ite_false {b : Bexp} {c₁ c₂ : Com} {σ σ' : State} :
      ¬ Bexp.eval σ b → Eval c₂ σ σ' → Eval (.ite b c₁ c₂) σ σ'
  | while_true {b : Bexp} {c : Com} {σ σ₁ σ₂ : State} :
      Bexp.eval σ b → Eval c σ σ₁ → Eval (.while b c) σ₁ σ₂ →
      Eval (.while b c) σ σ₂
  | while_false {b : Bexp} {c : Com} {σ : State} :
      ¬ Bexp.eval σ b → Eval (.while b c) σ σ

end Imp
