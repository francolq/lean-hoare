import Hoare.Soundness

/-!
  Case study: the imperative program that computes `0 + 1 + ⋯ + n`.

      s := 0;
      i := 0;
      while i < n do
        i := i + 1;
        s := s + i

  We prove its partial correctness with the Hoare logic above: after the loop,
  `2 * s = n * (n + 1)`, i.e. `s = n(n+1)/2`.
-/

namespace Imp

open Aexp Bexp

/-- The variable names used by the program. -/
abbrev vn : String := "n"
abbrev vs : String := "s"
abbrev vi : String := "i"

/-- Loop invariant: `2·s = i·(i+1)` (i.e. `s = i(i+1)/2`) and `i ≤ n`. -/
def LoopInv (σ : State) : Prop :=
  2 * σ vs = σ vi * (σ vi + 1) ∧ σ vi ≤ σ vn

/-- The loop condition `i < n`. -/
def cond : Bexp := .lt (.var vi) (.var vn)

/-- The loop body: `i := i + 1; s := s + i`. -/
def body : Com :=
  .seq (.assign vi (.add (.var vi) (.num 1)))
       (.assign vs (.add (.var vs) (.var vi)))

/-- The complete program. -/
def sumProg : Com :=
  .seq (.assign vs (.num 0))
       (.seq (.assign vi (.num 0))
             (.while cond body))

-- The string literals below are pairwise distinct; `decide` discharges the
-- side conditions of `State.update_of_ne`.
@[simp] theorem vs_ne_vi : vs ≠ vi := by decide
@[simp] theorem vi_ne_vs : vi ≠ vs := by decide
@[simp] theorem vn_ne_vs : vn ≠ vs := by decide
@[simp] theorem vn_ne_vi : vn ≠ vi := by decide

/-- A little arithmetic fact, proved with core `omega` and distributivity
(no Mathlib `ring`/`linarith` available in a standalone project). -/
theorem two_mul_succ (s i : Int) (h : 2 * s = i * (i + 1)) :
    2 * (s + (i + 1)) = (i + 1) * ((i + 1) + 1) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_comm] at h ⊢
  omega

/-- The body preserves the invariant (when the guard holds). -/
theorem body_deriv :
    Deriv (fun σ => LoopInv σ ∧ Bexp.eval σ cond) body LoopInv := by
  have hq : Deriv (fun σ => LoopInv (σ.update vs (Aexp.eval σ (.add (.var vs) (.var vi)))))
      (.assign vs (.add (.var vs) (.var vi))) LoopInv :=
    Deriv.assign LoopInv vs (.add (.var vs) (.var vi))
  have hi : Deriv (fun σ => LoopInv σ ∧ Bexp.eval σ cond)
      (.assign vi (.add (.var vi) (.num 1)))
      (fun σ => LoopInv (σ.update vs (Aexp.eval σ (.add (.var vs) (.var vi))))) := by
    refine Deriv.consequence (fun σ h => ?_)
      (Deriv.assign (fun σ => LoopInv (σ.update vs (Aexp.eval σ (.add (.var vs) (.var vi)))))
        vi (.add (.var vi) (.num 1)))
      (fun σ h => h)
    simp only [LoopInv] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h3' : σ vi < σ vn := h3
    simp [LoopInv]
    exact ⟨two_mul_succ (σ vs) (σ vi) h1, by omega⟩
  simpa only [body] using Deriv.seq hi hq

/-- The loop, starting from the invariant, establishes the closed form. -/
theorem loop_deriv :
    Deriv LoopInv (.while cond body)
      (fun σ => 2 * σ vs = σ vn * (σ vn + 1)) := by
  refine Deriv.consequence (fun σ h => h) (Deriv.while body_deriv) (fun σ h => ?_)
  simp only [LoopInv] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3' : ¬ (σ vi < σ vn) := h3
  have h4 : σ vi = σ vn := by omega
  rw [h4] at h1
  exact h1

/-- Correctness of the whole program.  Assuming the input `n` is non-negative,
if the program terminates then the result satisfies `2·s = n·(n+1)`. -/
theorem sumProg_correct :
    Deriv (fun σ => 0 ≤ σ vn) sumProg
      (fun σ => 2 * σ vs = σ vn * (σ vn + 1)) := by
  have hvi : Deriv (fun σ => LoopInv (σ.update vi 0)) (.assign vi (.num 0)) LoopInv :=
    Deriv.assign LoopInv vi (.num 0)
  have hvs : Deriv (fun σ => LoopInv ((σ.update vs 0).update vi 0))
      (.assign vs (.num 0)) (fun σ => LoopInv (σ.update vi 0)) :=
    Deriv.assign (fun σ => LoopInv (σ.update vi 0)) vs (.num 0)
  have hmain : Deriv (fun σ => LoopInv ((σ.update vs 0).update vi 0))
      sumProg (fun σ => 2 * σ vs = σ vn * (σ vn + 1)) :=
    Deriv.seq hvs (Deriv.seq hvi loop_deriv)
  refine Deriv.consequence (fun σ h => ?_) hmain (fun σ h => h)
  simpa [LoopInv] using h

/-- The corresponding *semantic* partial-correctness statement, obtained from
the Hoare derivation through soundness.  It says: if the program starts in any
state with `0 ≤ n` and terminates in `σ'`, then `2·σ'.s = σ'.n·(σ'.n + 1)`. -/
theorem sumProg_triple :
    Triple (fun σ => 0 ≤ σ vn) sumProg
      (fun σ => 2 * σ vs = σ vn * (σ vn + 1)) :=
  Deriv.sound sumProg_correct

end Imp
