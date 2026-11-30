# Hoare logic in Lean

A small, self-contained development that proves the correctness of an
imperative program using **Hoare logic**, formalised in Lean 4. It depends only
on Lean core / `Std` — **no Mathlib**.

The verified program computes `0 + 1 + ⋯ + n`:

```
s := 0;
i := 0;
while i < n do
  i := i + 1;
  s := s + i
```

The end result is `2 * s = n * (n + 1)`, i.e. `s = n(n+1)/2`.

## Building

Requires [elan](https://github.com/leanprover/elan) (the toolchain
`leanprover/lean4:v4.36.0` is pinned in `lean-toolchain`).

```sh
lake build
```

`lake build` compiles the library and type-checks every proof. There are no
`sorry`s and no warnings.

## Contents

```
.
├── lakefile.toml        -- Lake project configuration
├── lean-toolchain       -- pinned Lean version
├── Hoare.lean           -- root module
└── Hoare/
    ├── Imp.lean         -- language syntax + big-step semantics
    ├── Soundness.lean   -- Hoare logic + soundness proof
    └── Sum.lean         -- the verified algorithm
```

### `Hoare/Imp.lean` — the language

An `IMP` language with a conventional big-step (natural) semantics.

* `State := String → Int` — a program state, with `State.update`.
* `Aexp` — arithmetic expressions (`num`, `var`, `add`, `sub`, `mul`).
* `Bexp` — boolean expressions (`btrue`, `bfalse`, `lt`, `le`, `not`, `and`),
  evaluated as a `Prop`.
* `Com` — commands (`skip`, `assign`, `seq`, `ite`, `while`).
* `Eval c σ σ'` — `c`, started in `σ`, terminates in `σ'`.

### `Hoare/Soundness.lean` — the logic

* `Triple P c Q` — the semantic (partial-correctness) meaning of a triple:
  if `P` holds in the start state and `c` terminates in `σ'`, then `Q σ'`.
* `Deriv P c Q` — the *syntactic* Hoare judgment, with the rules
  `skip`, `assign`, `seq`, `ite`, `while`, `consequence`.
* `while_sound` — the invariant `P` of `while b c` yields
  `P ∧ ¬b` afterwards.
* `Deriv.sound` — **soundness**: `Deriv P c Q → Triple P c Q`.

### `Hoare/Sum.lean` — the case study

* `LoopInv` — the invariant `2·s = i·(i+1) ∧ i ≤ n`.
* `body_deriv` — the loop body preserves `LoopInv`.
* `loop_deriv` — the `while` loop establishes `2·s = n·(n+1)`.
* `sumProg_correct` — the full syntactic derivation
  `Deriv (0 ≤ n) sumProg (2·s = n·(n+1))`.
* `sumProg_triple` — the corresponding semantic statement, obtained from the
  derivation via soundness:

  ```lean
  theorem sumProg_triple :
      Triple (fun σ => 0 ≤ σ vn) sumProg
        (fun σ => 2 * σ vs = σ vn * (σ vn + 1)) :=
    Deriv.sound sumProg_correct
  ```

## Proof strategy

1. **Semantics first.** Define the language and its big-step evaluation.
2. **State the logic.** Define the derivability relation `Deriv` and prove it
   sound with respect to `Eval` by induction on the derivation.
3. **Verify the program.** Apply the rules of the logic (mostly in a
   weakest-precondition style) to show the triple for the concrete program,
   discharging the arithmetic side conditions with `omega` and a small
   distributivity lemma.

## Notes for readers extending this

* **Core-only arithmetic.** A standalone Lean has only the `omega` tactic for
  arithmetic — no `ring`, `linarith`, or `norm_num`. The quadratic invariant
  step is therefore discharged by `two_mul_succ`, proved with
  `simp only [Int.mul_add, Int.add_mul, …]` followed by `omega`.
* **Induction on `Eval` for loops.** `induction` directly on an
  `Eval (.while b c) σ σ'` hypothesis fails, because the command index
  `.while b c` is not a variable. `while_sound` works around this by proving a
  more general statement whose motive carries the equation
  `cmd = Com.while b c` and the body-invariant hypothesis; `subst_vars`
  finishes the bookkeeping in the constructor cases.
* **`while` is a keyword.** The `while` case of an `induction … with` block must
  be written `` | «while» … `` to avoid a parser clash.
* **The non-negative precondition.** The precondition is `0 ≤ n`; the closed
  form `n(n+1)/2` is not correct for negative `n`, even though the loop simply
  does nothing there.
