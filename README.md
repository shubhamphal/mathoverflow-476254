# Asymptotically Almost All Finite Semigroups Have a Zero (MathOverflow 476254)

This repository contains a complete, self-contained, unconditional Lean 4 formalization and
companion AMS LaTeX paper resolving [MathOverflow question 476254](https://mathoverflow.net/questions/476254)
(*"Do most semigroups have a zero?"*, asked by Dennis Sweeney on August 2, 2024).

## Main Results

Let `classes n` (OEIS [A027851](https://oeis.org/A027851)) be the number of isomorphism classes of
semigroups of order `n`, and let `classesWithZero n` and `classesNoZero n` be the numbers of
isomorphism classes with and without a two-sided zero element (`∃ z, ∀ a, op a z = z ∧ op z a = z`).
Writing `F0 N = max_{1 ≤ m < N} m ^ ((N - m) ^ 2)` and `allSemigroups N` for the finite set of
associative binary operations on `Fin N` (OEIS [A023814](https://oeis.org/A023814)), we prove:

1. **`Mathoverflow476254.mathoverflow_476254`** (`Mathoverflow476254.lean`, Question (1)):
   `Tendsto (fun n => (classesWithZero n : ℝ) / (classes n : ℝ)) atTop (nhds 1)`.
2. **`Mathoverflow476254.eventually_classesNoZero_div_le`** (`Mathoverflow476254.lean`):
   for all sufficiently large `n`,
   `(classesNoZero n : ℝ) / (classesWithZero n : ℝ) ≤ Real.exp (-(1 / 2) * (n : ℝ) * Real.log n)`.
3. **`Mathoverflow476254.classesWithLeftOrRightZero_tendsto_one`** (`Mathoverflow476254.lean`,
   Question (2)):
   `Tendsto (fun n => (classesWithLeftOrRightZero n : ℝ) / (classes n : ℝ)) atTop (nhds 1)`.
4. **`Mathoverflow476254.equivClassesWithZero_tendsto_one`** (`Mathoverflow476254.lean`,
   OEIS [A001423](https://oeis.org/A001423)):
   the proportion `equivClassesWithZero n / equivClasses n` of equivalence classes up to
   isomorphism and anti-isomorphism containing a two-sided zero element tends to `1` as `n → ∞`.
5. **`Mathoverflow476254.labelled_semigroups_upper`** (`Mathoverflow476254/LabelledUpper.lean`):
   for all sufficiently large `N`,
   `((allSemigroups N).card : ℝ) ≤ (N : ℝ) ^ ((N : ℝ) / 3) * (F0 N : ℝ)`, proved completely from
   first principles without invoking Kleitman–Rothschild–Spencer (1976).

Every theorem is proved with zero `sorry`, zero `decide` or `native_decide`, zero `maxHeartbeats`
overrides, and strictly the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Repository Layout

- `Mathoverflow476254/LabelledUpper.lean` — combinatorial palette and digraph independent-set
  lemmas, sharp concavity and off-peak estimates for `F0 N`, large-`m` iterated left-multiplication
  digraph compression, small-`m` equivalence-class frame and 14-term maximum-independent-set swap
  inequality, and `Mathoverflow476254.labelled_semigroups_upper` (8,670 lines).
- `Mathoverflow476254.lean` — minimal two-sided ideals, Green's local-identity action compression,
  Rees-frame simple semigroup enumeration, labelled Rees-quotient reconstruction, and all four
  isomorphism-class and equivalence-class main theorems (2,268 lines).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — pure-Mathlib statement specification and
  `lake comparator` verification harness covering all five exported theorems.
- `paper/mathoverflow_476254.tex`, `paper/mathoverflow_476254.pdf` — self-contained AMS LaTeX
  manuscript aligned declaration-by-declaration with the Lean formalization.
- `formalization.yaml` — Palomar schema `v0.4` metadata.

## Building and Verification

Using Lean `leanprover/lean4:v4.35.0-rc2` (specified in `lean-toolchain`):

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
./scripts/verify-comparator.sh
ruby scripts/validate-formalization.rb
```

## Authors and License

- **Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
- **License:** Apache-2.0 (see `LICENSE`)
