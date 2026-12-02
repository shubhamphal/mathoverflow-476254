module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Mathoverflow476254

/-- An associative binary operation on `Fin n`. -/
def Assoc {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ a b c, op (op a b) c = op a (op b c)

/-- The `3`-nilpotent main factor `F₀(N) := max_{1 ≤ m < N} m ^ ((N - m) ^ 2)`. -/
def F0 (N : ℕ) : ℕ :=
  (Finset.Ico 1 N).sup fun m => m ^ ((N - m) ^ 2)

/-- The finite set of all labelled semigroups (associative binary operations) on `Fin N`. -/
noncomputable def allSemigroups (N : ℕ) : Finset (Fin N → Fin N → Fin N) :=
  letI := Classical.decPred (@Assoc N)
  Finset.univ.filter Assoc

/-- Self-contained upper bound on the number of labelled finite semigroups on `Fin N`. -/
theorem labelled_semigroups_upper : ∀ᶠ N : ℕ in Filter.atTop,
    ((allSemigroups N).card : ℝ) ≤ (N : ℝ) ^ ((N : ℝ) / 3) * (F0 N : ℝ) :=
  sorry

/-- The operation has a (two-sided) zero element. -/
def HasZero {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∃ z, ∀ a, op a z = z ∧ op z a = z

/-- Two operations on `Fin n` are isomorphic. -/
def Iso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (op a b) = op' (σ a) (σ b)

/-- The number of isomorphism classes of semigroups of order `n`. -/
noncomputable def classes (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => Iso s.1 t.1)

/-- The number of isomorphism classes of semigroups of order `n` with a zero element. -/
noncomputable def classesWithZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} => Iso s.1 t.1)

/-- The number of isomorphism classes of semigroups of order `n` with no zero element. -/
noncomputable def classesNoZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op} => Iso s.1 t.1)

/-- Super-exponential decay of the ratio of zero-free to with-zero isomorphism classes. -/
theorem eventually_classesNoZero_div_le : ∀ᶠ n : ℕ in Filter.atTop,
    (classesNoZero n : ℝ) / (classesWithZero n : ℝ) ≤ Real.exp (-(1 / 2) * (n : ℝ) *
      Real.log n) :=
  sorry

/-- **MathOverflow 476254, Question (1)**: the proportion of isomorphism classes of finite
semigroups of order `n` that contain a two-sided zero element tends to `1` as `n → ∞`. -/
theorem mathoverflow_476254 :
    Filter.Tendsto (fun n => (classesWithZero n : ℝ) / (classes n : ℝ)) Filter.atTop (nhds 1) :=
  sorry

/-- The operation has a left zero or a right zero element (MathOverflow 476254, Question (2)). -/
def HasLeftOrRightZero {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  (∃ z, ∀ a, op z a = z) ∨ (∃ z, ∀ a, op a z = z)

/-- The number of isomorphism classes of semigroups of order `n` with a left or right zero. -/
noncomputable def classesWithLeftOrRightZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasLeftOrRightZero op} =>
    Iso s.1 t.1)

/-- **MathOverflow 476254, Question (2)**: the proportion of isomorphism classes of finite
semigroups of order `n` having a left zero or a right zero tends to `1` as `n → ∞`. -/
theorem classesWithLeftOrRightZero_tendsto_one :
    Filter.Tendsto (fun n => (classesWithLeftOrRightZero n : ℝ) / (classes n : ℝ)) Filter.atTop
      (nhds 1) :=
  sorry

/-- Two operations on `Fin n` are equivalent up to isomorphism or anti-isomorphism. -/
def IsoOrAntiIso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  Iso op op' ∨ Iso op (fun a b => op' b a)

/-- The number of equivalence classes (up to isomorphism and anti-isomorphism) of semigroups of
order `n`. -/
noncomputable def equivClasses (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => IsoOrAntiIso s.1 t.1)

/-- The number of equivalence classes (up to isomorphism and anti-isomorphism) of semigroups of
order `n` with a zero element. -/
noncomputable def equivClassesWithZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} =>
    IsoOrAntiIso s.1 t.1)

/-- The proportion of equivalence classes (up to isomorphism and anti-isomorphism) of finite
semigroups of order `n` containing a two-sided zero element tends to `1` as `n → ∞`. -/
theorem equivClassesWithZero_tendsto_one :
    Filter.Tendsto (fun n => (equivClassesWithZero n : ℝ) / (equivClasses n : ℝ)) Filter.atTop
      (nhds 1) :=
  sorry

end Mathoverflow476254

end
