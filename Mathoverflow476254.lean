module

public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Group
public import Mathoverflow476254.LabelledUpper

/-!
# Do Most Semigroups Have a Zero? (MathOverflow 476254)

We prove unconditionally that asymptotically almost all isomorphism classes of finite semigroups
of order `n` (OEIS A027851) contain a two-sided zero element, resolving Question (1) of Dennis
Sweeney (MathOverflow 476254):
`Tendsto (fun n => (classesWithZero n : ℝ) / (classes n : ℝ)) atTop (nhds 1)`.

More precisely, every finite semigroup `S` of order `n ≥ 2` without a two-sided zero has a minimal
two-sided ideal `M` of cardinality `r ≥ 2`, partitioned into `a` minimal right ideals and `b`
minimal left ideals with `a * b ≤ r` and hence `a + b ≤ r + 1`. Using local left and right identity
idempotents and Suschkewitsch uniqueness, `S` is reconstructed from the simple multiplication on `M`
(at most `r ^ (r * (⌊log₂ r⌋ + 8))` tables), a two-sided boundary action of cardinality at most
`r ^ ((r + 1) * (n - r))`, and the labelled Rees quotient `S / M` of order `n - r + 1`. Combining
this decomposition with the self-contained labelled semigroup upper bound
`Mathoverflow476254.labelled_semigroups_upper` yields the super-exponential decay
`(classesNoZero n : ℝ) / (classesWithZero n : ℝ) ≤ Real.exp (-(1 / 2) * n * Real.log n)` for all
sufficiently large `n`, together with Sweeney's weaker Question (2) for semigroups with a left or
right zero and the analogous density-`1` theorem for equivalence classes up to isomorphism and
anti-isomorphism (OEIS A001423).
-/

@[expose] public section

namespace Mathoverflow476254

open Finset Filter Topology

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

/-! ### Section 5: Minimal two-sided ideals, Rees quotients, and Green's action compression -/

section ReesMinimalIdeal

/-- Associative power `opPow op u k = u ^ (k + 1)` (`k = 0` gives `u`). -/
def opPow {n : ℕ} (op : Fin n → Fin n → Fin n) (u : Fin n) : ℕ → Fin n
  | 0 => u
  | k + 1 => op (opPow op u k) u

lemma opPow_add {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op) (u : Fin n) :
    ∀ a b : ℕ, op (opPow op u a) (opPow op u b) = opPow op u (a + b + 1)
  | a, 0 => rfl
  | a, b + 1 => by
    calc op (opPow op u a) (op (opPow op u b) u)
        = op (op (opPow op u a) (opPow op u b)) u := (ha _ _ _).symm
      _ = op (opPow op u (a + b + 1)) u := by rw [opPow_add ha u a b]
      _ = opPow op u (a + (b + 1) + 1) := by
          rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by omega]; rfl

/-- Every element in a finite semigroup has an idempotent power. -/
lemma exists_idempotent_pow {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op) (u : Fin n) :
    ∃ k : ℕ, op (opPow op u k) (opPow op u k) = opPow op u k := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => opPow op u t)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  set p := j - i
  have hp : 1 ≤ p := by omega
  have hper : ∀ m ≥ i, ∀ t : ℕ, opPow op u (m + t * p) = opPow op u m := by
    intro m hm t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show m + (t + 1) * p = m + t * p + p by ring]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · rcases t with _ | t
        · simpa [p, Nat.add_sub_of_le hlt.le] using heq.symm
        · have htp : 1 ≤ (t + 1) * p := Nat.mul_pos (by omega) hp
          rw [show i + (t + 1) * p + p = (i + p) + ((t + 1) * p - 1) + 1 by omega,
            ← opPow_add ha, show i + p = j by omega, ← heq, opPow_add ha,
            show i + ((t + 1) * p - 1) + 1 = i + (t + 1) * p by omega, ih]
      · rw [show m + t * p + p = (i + p) + (m - i + t * p - 1) + 1 by omega,
          ← opPow_add ha, show i + p = j by omega, ← heq, opPow_add ha,
          show i + (m - i + t * p - 1) + 1 = m + t * p by omega, ih]
  refine ⟨(i + 1) * p - 1, ?_⟩
  rw [opPow_add ha]
  have hip : i + 1 ≤ (i + 1) * p := Nat.le_mul_of_pos_right (i + 1) hp
  have h1 : (i + 1) * p - 1 ≥ i := by omega
  have h2 : ((i + 1) * p - 1) + ((i + 1) * p - 1) + 1 =
      ((i + 1) * p - 1) + (i + 1) * p := by omega
  rw [h2]; exact hper _ h1 (i + 1)

/-- If `u` belongs to a subset `I` closed under multiplication, so does `opPow op u k`. -/
lemma opPow_mem {n : ℕ} {op : Fin n → Fin n → Fin n} {I : Finset (Fin n)}
    (hclosed : ∀ x ∈ I, ∀ y ∈ I, op x y ∈ I) {u : Fin n} (hu : u ∈ I) :
    ∀ k : ℕ, opPow op u k ∈ I
  | 0 => hu
  | k + 1 => hclosed _ (opPow_mem hclosed hu k) u hu

/-- `I ⊆ Fin n` is a nonempty two-sided ideal of `(Fin n, op)`. -/
def IsTwoSidedIdeal {n : ℕ} (op : Fin n → Fin n → Fin n) (I : Finset (Fin n)) : Prop :=
  I.Nonempty ∧ ∀ x ∈ I, ∀ a : Fin n, op a x ∈ I ∧ op x a ∈ I

/-- `I ⊆ Fin n` is a minimal two-sided ideal of `(Fin n, op)`. -/
def IsMinIdeal {n : ℕ} (op : Fin n → Fin n → Fin n) (I : Finset (Fin n)) : Prop :=
  IsTwoSidedIdeal op I ∧ ∀ J : Finset (Fin n), IsTwoSidedIdeal op J → J ⊆ I → J = I

/-- Every finite semigroup on `Fin n` (`n ≥ 1`) has a unique minimal two-sided ideal. -/
lemma exists_minIdeal {n : ℕ} {op : Fin n → Fin n → Fin n} (hn : 1 ≤ n) :
    ∃ M : Finset (Fin n), IsMinIdeal op M := by
  classical
  let ideals := (Finset.univ : Finset (Fin n)).powerset.filter (IsTwoSidedIdeal op)
  have hne : ideals.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ⟨⟨0, hn⟩, Finset.mem_univ _⟩,
      fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩⟩
  obtain ⟨M, hM, hmin⟩ := ideals.exists_min_image Finset.card hne
  refine ⟨M, (Finset.mem_filter.mp hM).2, fun J hJ hJM =>
    Finset.eq_of_subset_of_card_le hJM (hmin J (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ⟩))⟩

/-- In a finite semigroup without a zero element (`n ≥ 2`), the minimal ideal has size `≥ 2`. -/
lemma two_le_card_minIdeal {n : ℕ} {op : Fin n → Fin n → Fin n} {M : Finset (Fin n)}
    (_hn : 2 ≤ n) (hM : IsMinIdeal op M) (hno : ¬ HasZero op) : 2 ≤ M.card := by
  rcases hM.1.1 with ⟨z, hz⟩
  by_contra hlt
  have h1 : M.card = 1 := by have := Finset.card_pos.mpr ⟨z, hz⟩; omega
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
  apply hno
  refine ⟨w, fun a => ?_⟩
  have h := hM.1.2 w (Finset.mem_singleton_self w) a
  exact ⟨Finset.mem_singleton.mp h.1, Finset.mem_singleton.mp h.2⟩

/-- A finite semigroup on `Fin r` is (0-free) simple if it has no proper nonempty
two-sided ideal. -/
def IsSimpleSemigroup {r : ℕ} (mul : Fin r → Fin r → Fin r) : Prop :=
  Assoc mul ∧ ∀ J : Finset (Fin r), IsTwoSidedIdeal mul J → J = Finset.univ

/-- In a minimal ideal `M` with `|M| ≥ 2`, `M * k * M = M` for every `k ∈ M` (in fact for any
`r ≥ 2` simple semigroup, `mul` has no zero element and `S * k * S = S`). -/
lemma minIdeal_sandwich {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op)
    {M : Finset (Fin n)} (hM : IsMinIdeal op M) (_hr : 2 ≤ M.card) (k : Fin n) (hk : k ∈ M) :
    ((M ×ˢ M).image fun p => op (op p.1 k) p.2) = M := by
  set J := (M ×ˢ M).image fun p => op (op p.1 k) p.2
  have hJM : J ⊆ M := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, huv, rfl⟩
    exact (hM.1.2 _ (hM.1.2 k hk u).1 v).2
  refine hM.2 J ⟨⟨op (op k k) k, Finset.mem_image.mpr
    ⟨(k, k), Finset.mem_product.mpr ⟨hk, hk⟩, rfl⟩⟩, fun w hw a => ?_⟩ hJM
  rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, huv, rfl⟩
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  refine ⟨Finset.mem_image.mpr ⟨(op a u, v),
      Finset.mem_product.mpr ⟨(hM.1.2 u hu a).1, hv⟩, by rw [ha a u k, ha a (op u k) v]⟩,
    Finset.mem_image.mpr ⟨(u, op v a),
      Finset.mem_product.mpr ⟨hu, (hM.1.2 v hv a).2⟩, by rw [ha (op u k) v a]⟩⟩

/-- Minimal right ideal generated by `k ∈ M`: `k * M = M.image (op k)`. -/
def minRight {n : ℕ} (op : Fin n → Fin n → Fin n) (M : Finset (Fin n)) (k : Fin n) :
    Finset (Fin n) :=
  M.image (op k)

/-- Minimal left ideal generated by `k ∈ M`: `M * k = M.image (fun u => op u k)`. -/
def minLeft {n : ℕ} (op : Fin n → Fin n → Fin n) (M : Finset (Fin n)) (k : Fin n) :
    Finset (Fin n) :=
  M.image (fun u => op u k)

/-- Basic Rees–Suschkewitsch structure of a minimal two-sided ideal `M` with `|M| ≥ 2`:
1. `k ∈ minRight op M k` and `k ∈ minLeft op M k` for every `k ∈ M`.
2. The sets `minRight op M k` (`k ∈ M`) partition `M`, and each contains a left-identity idempotent.
3. The sets `minLeft op M k` (`k ∈ M`) partition `M`, and each contains a right-identity idempotent.
4. Every minimal right ideal meets every minimal left ideal (`op x y ∈ R ∩ L`). -/
lemma minRight_structure {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op)
    {M : Finset (Fin n)} (hM : IsMinIdeal op M) (hr : 2 ≤ M.card) :
    (∀ k ∈ M, minRight op M k ⊆ M ∧ k ∈ minRight op M k) ∧
    (∀ k ∈ M, ∀ x ∈ minRight op M k, minRight op M x = minRight op M k) ∧
    (∀ k ∈ M, ∃ e ∈ minRight op M k, op e e = e ∧ ∀ x ∈ minRight op M k, op e x = x) := by
  have hsub : ∀ k ∈ M, minRight op M k ⊆ M := fun k hk w hw => by
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; exact (hM.1.2 k hk u).2
  have htrans : ∀ k ∈ M, ∀ x ∈ minRight op M k, minRight op M x ⊆ minRight op M k := by
    intro k hk x hx w hw
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact Finset.mem_image.mpr ⟨op u v, (hM.1.2 u hu v).2, (ha k u v).symm⟩
  -- Right-ideal minimality inside `M`: for every `x ∈ minRight op M k`, `x * M = k * M`!
  have hmin : ∀ k ∈ M, ∀ x ∈ minRight op M k, minRight op M x = minRight op M k := by
    intro k hk x hx
    have hxM : x ∈ M := hsub k hk hx
    -- Use `M * x * M = M` to show the union of `u * M` over `u ∈ M` with `x * M = u * M` etc.:
    -- Direct finite-minimality: pick `y ∈ k * M` minimizing `|y * M|`, then for every `z ∈ y * M`,
    -- `z * M = y * M` (so `y * M` is a minimal right ideal), and `M * (y * M) = M` shows EVERY
    -- `k ∈ M` belongs to some minimal right ideal `R = k * M`!
    let Rset := (minRight op M k).image (minRight op M)
    have hRne : Rset.Nonempty := by
      rcases hM.1.1 with ⟨u, hu⟩
      exact ⟨minRight op M (op k u), Finset.mem_image.mpr
        ⟨op k u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, rfl⟩⟩
    -- Helper: for any `y ∈ M` whose `y * M` has minimum cardinality among `{w * M : w ∈ M}`,
    -- `∀ z ∈ y * M, z * M = y * M`, and moreover `∀ a ∈ M, a * (y * M)` also satisfies this!
    let allR := M.image (minRight op M)
    obtain ⟨R₀, hR₀, hR₀_min⟩ := allR.exists_min_image Finset.card
      (let ⟨u, hu⟩ := hM.1.1; ⟨_, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩)
    rcases Finset.mem_image.mp hR₀ with ⟨y₀, hy₀, rfl⟩
    have hy₀_min : ∀ z ∈ minRight op M y₀, minRight op M z = minRight op M y₀ := fun z hz =>
      Finset.eq_of_subset_of_card_le (htrans y₀ hy₀ z hz)
        (hR₀_min _ (Finset.mem_image.mpr ⟨z, hsub y₀ hy₀ hz, rfl⟩))
    have hshift : ∀ a ∈ M, ∀ z ∈ minRight op M (op a y₀),
        minRight op M z = minRight op M (op a y₀) := by
      intro a haM z hz
      rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
      have hvy : op y₀ v ∈ minRight op M y₀ := Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have heq := hy₀_min (op y₀ v) hvy
      refine Finset.Subset.antisymm (htrans _ (hM.1.2 y₀ hy₀ a).1 _ hz) ?_
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
      have hyt : op y₀ t ∈ minRight op M (op y₀ v) := by
        rw [heq]; exact Finset.mem_image.mpr ⟨t, ht, rfl⟩
      rcases Finset.mem_image.mp hyt with ⟨s, hs, hys⟩
      refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      calc op (op (op a y₀) v) s = op a (op (op y₀ v) s) := by
            rw [ha (op a y₀) v s, ha a y₀ (op v s), ← ha y₀ v s]
        _ = op a (op y₀ t) := by rw [hys]
        _ = op (op a y₀) t := (ha a y₀ t).symm
    -- Since `M * y₀ * M = M`, `k ∈ minRight op M (op a y₀)` for some `a ∈ M`!
    have hk_mem : k ∈ (M ×ˢ M).image fun p => op (op p.1 y₀) p.2 := by
      rw [minIdeal_sandwich ha hM hr y₀ hy₀]; exact hk
    rcases Finset.mem_image.mp hk_mem with ⟨⟨a, b⟩, hab, hkab⟩
    rcases Finset.mem_product.mp hab with ⟨haM, hbM⟩
    have hk_in : k ∈ minRight op M (op a y₀) :=
      Finset.mem_image.mpr ⟨b, hbM, hkab⟩
    have hk_eq : minRight op M k = minRight op M (op a y₀) := hshift a haM k hk_in
    rw [hk_eq] at hx ⊢
    exact hshift a haM x hx
  have hself : ∀ k ∈ M, k ∈ minRight op M k := by
    intro k hk
    have hk_mem : k ∈ (M ×ˢ M).image fun p => op (op p.1 k) p.2 := by
      rw [minIdeal_sandwich ha hM hr k hk]; exact hk
    rcases Finset.mem_image.mp hk_mem with ⟨⟨a, b⟩, hab, hkab⟩
    rcases Finset.mem_product.mp hab with ⟨haM, hbM⟩
    have hak : op a k ∈ M := (hM.1.2 k hk a).1
    have hk_in : k ∈ minRight op M (op a k) := Finset.mem_image.mpr ⟨b, hbM, hkab⟩
    rw [hmin (op a k) hak k hk_in]; exact hk_in
  refine ⟨fun k hk => ⟨hsub k hk, hself k hk⟩, hmin, fun k hk => ?_⟩
  -- Pick any idempotent `e = k^(t+1) ∈ k * M`; then `e * M = k * M`, so `e` is a left identity!
  have hclosed : ∀ u ∈ minRight op M k, ∀ v ∈ minRight op M k, op u v ∈ minRight op M k :=
    fun u hu v hv => htrans k hk u hu (Finset.mem_image.mpr ⟨v, hsub k hk hv, rfl⟩)
  obtain ⟨t, ht⟩ := exists_idempotent_pow ha k
  set e := opPow op k t
  have he : e ∈ minRight op M k := opPow_mem hclosed (hself k hk) t
  refine ⟨e, he, ht, fun x hx => ?_⟩
  rw [← hmin k hk e he] at hx
  rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
  rw [← ha e e u, ht]

/-- Dual structure for minimal left ideals `minLeft op M k = M * k` (via `flipOp`). -/
lemma minLeft_structure {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op)
    {M : Finset (Fin n)} (hM : IsMinIdeal op M) (hr : 2 ≤ M.card) :
    (∀ k ∈ M, minLeft op M k ⊆ M ∧ k ∈ minLeft op M k) ∧
    (∀ k ∈ M, ∀ x ∈ minLeft op M k, minLeft op M x = minLeft op M k) ∧
    (∀ k ∈ M, ∃ f ∈ minLeft op M k, op f f = f ∧ ∀ x ∈ minLeft op M k, op x f = x) := by
  let op' : Fin n → Fin n → Fin n := fun a b => op b a
  have ha' : Assoc op' := fun a b c => (ha c b a).symm
  have hI : ∀ J, IsTwoSidedIdeal op' J ↔ IsTwoSidedIdeal op J := fun J =>
    ⟨fun ⟨hne, h⟩ => ⟨hne, fun x hx a => (h x hx a).symm⟩,
     fun ⟨hne, h⟩ => ⟨hne, fun x hx a => (h x hx a).symm⟩⟩
  have hM' : IsMinIdeal op' M :=
    ⟨(hI M).mpr hM.1, fun J hJ => hM.2 J ((hI J).mp hJ)⟩
  simpa [minLeft, minRight, op'] using minRight_structure ha' hM' hr

/-- Suschkewitsch action uniqueness: in a minimal ideal `M` (`|M| ≥ 2`), every `k ∈ M` belongs to
a minimal right ideal with left identity `e` and a minimal left ideal with right identity `f`; in
particular, if `a` minimal right ideals and `b` minimal left ideals partition `M`, then
`a * b ≤ M.card` and `a + b ≤ M.card + 1`, and there exists a subset `E_act ⊆ M` of size
`≤ M.card + 1` whose products `op s e` and `op f s` determine ALL of `op s k` and `op k s` for
`k ∈ M, s : Fin n`! -/
lemma action_compression {n : ℕ} {op : Fin n → Fin n → Fin n} (ha : Assoc op)
    {M : Finset (Fin n)} (hM : IsMinIdeal op M) (hr : 2 ≤ M.card) :
    ∃ (EL ER : Finset (Fin n)), EL ⊆ M ∧ ER ⊆ M ∧ EL.card + ER.card ≤ M.card + 1 ∧
      (∀ k ∈ M, ∃ e ∈ EL, op e k = k) ∧ (∀ k ∈ M, ∃ f ∈ ER, op k f = f → True) ∧
      (∀ k ∈ M, ∃ f ∈ ER, op k f = k) := by
  classical
  obtain ⟨hR1, hR2, hR3⟩ := minRight_structure ha hM hr
  obtain ⟨hL1, hL2, hL3⟩ := minLeft_structure ha hM hr
  let Rfam := M.image (minRight op M)
  let Lfam := M.image (minLeft op M)
  have hRe : ∀ R ∈ Rfam, ∃ e ∈ R, e ∈ M ∧ ∀ x ∈ R, op e x = x := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨k, hk, rfl⟩
    obtain ⟨e, he, _, hid⟩ := hR3 k hk
    exact ⟨e, he, (hR1 k hk).1 he, hid⟩
  have hLf : ∀ L ∈ Lfam, ∃ f ∈ L, f ∈ M ∧ ∀ x ∈ L, op x f = x := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨k, hk, rfl⟩
    obtain ⟨f, hf, _, hid⟩ := hL3 k hk
    exact ⟨f, hf, (hL1 k hk).1 hf, hid⟩
  let eOf : Finset (Fin n) → Fin n := fun R => if h : R ∈ Rfam then (hRe R h).choose else ⟨0, by
    have := Finset.card_pos.mp (by omega : 0 < M.card); exact Fin.pos this.choose⟩
  let fOf : Finset (Fin n) → Fin n := fun L => if h : L ∈ Lfam then (hLf L h).choose else ⟨0, by
    have := Finset.card_pos.mp (by omega : 0 < M.card); exact Fin.pos this.choose⟩
  let EL := Rfam.image eOf
  let ER := Lfam.image fOf
  -- Injectivity map `(R, L) ↦ op (eOf R) (fOf L) ∈ R ∩ L ⊆ M` proves `|Rfam| * |Lfam| ≤ |M|`!
  let meet : Finset (Fin n) × Finset (Fin n) → Fin n := fun p => op (eOf p.1) (fOf p.2)
  have hmeet_mem : ∀ p ∈ Rfam ×ˢ Lfam, meet p ∈ p.1 ∧ meet p ∈ p.2 ∧ meet p ∈ M := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hR, hL⟩
    have hsR := (hRe p.1 hR).choose_spec
    have hsL := (hLf p.2 hL).choose_spec
    have heR : eOf p.1 ∈ p.1 := by simp only [eOf, dif_pos hR]; exact hsR.1
    have heM : eOf p.1 ∈ M := by simp only [eOf, dif_pos hR]; exact hsR.2.1
    have hfL : fOf p.2 ∈ p.2 := by simp only [fOf, dif_pos hL]; exact hsL.1
    have hfM : fOf p.2 ∈ M := by simp only [fOf, dif_pos hL]; exact hsL.2.1
    rcases Finset.mem_image.mp hR with ⟨k₁, hk₁, hk₁eq⟩
    rcases Finset.mem_image.mp hL with ⟨k₂, hk₂, hk₂eq⟩
    have hmR : meet p ∈ p.1 := by
      rw [← hk₁eq, ← hR2 k₁ hk₁ (eOf p.1) (hk₁eq ▸ heR)]
      exact Finset.mem_image.mpr ⟨fOf p.2, hfM, rfl⟩
    have hmL : meet p ∈ p.2 := by
      rw [← hk₂eq, ← hL2 k₂ hk₂ (fOf p.2) (hk₂eq ▸ hfL)]
      exact Finset.mem_image.mpr ⟨eOf p.1, heM, rfl⟩
    exact ⟨hmR, hmL, (hM.1.2 _ heM _).2⟩
  have hmeet_inj : Set.InjOn meet ((Rfam ×ˢ Lfam : Finset _) : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hm1R, hm1L, _⟩ := hmeet_mem p₁ hp₁
    obtain ⟨hm2R, hm2L, _⟩ := hmeet_mem p₂ hp₂
    rcases Finset.mem_product.mp hp₁ with ⟨hR₁, hL₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hR₂, hL₂⟩
    rcases Finset.mem_image.mp hR₁ with ⟨a₁, ha₁, ea₁⟩
    rcases Finset.mem_image.mp hR₂ with ⟨a₂, ha₂, ea₂⟩
    rcases Finset.mem_image.mp hL₁ with ⟨b₁, hb₁, eb₁⟩
    rcases Finset.mem_image.mp hL₂ with ⟨b₂, hb₂, eb₂⟩
    rw [← ea₁] at hm1R; rw [← ea₂] at hm2R
    rw [← eb₁] at hm1L; rw [← eb₂] at hm2L
    refine Prod.ext ?_ ?_
    · rw [← ea₁, ← ea₂, ← hR2 a₁ ha₁ _ hm1R, heq, hR2 a₂ ha₂ _ hm2R]
    · rw [← eb₁, ← eb₂, ← hL2 b₁ hb₁ _ hm1L, heq, hL2 b₂ hb₂ _ hm2L]
  have hab : Rfam.card * Lfam.card ≤ M.card := by
    calc Rfam.card * Lfam.card = (Rfam ×ˢ Lfam).card := (Finset.card_product _ _).symm
      _ = ((Rfam ×ˢ Lfam).image meet).card := (Finset.card_image_of_injOn hmeet_inj).symm
      _ ≤ M.card := Finset.card_le_card fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩; exact (hmeet_mem p hp).2.2
  have ha_pos : 1 ≤ Rfam.card := Finset.card_pos.mpr
    (let ⟨k, hk⟩ := hM.1.1; ⟨_, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩)
  have hb_pos : 1 ≤ Lfam.card := Finset.card_pos.mpr
    (let ⟨k, hk⟩ := hM.1.1; ⟨_, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩)
  have hsum : EL.card + ER.card ≤ M.card + 1 := by
    have h1 : EL.card ≤ Rfam.card := Finset.card_image_le
    have h2 : ER.card ≤ Lfam.card := Finset.card_image_le
    have h3 : (Rfam.card - 1) * (Lfam.card - 1) ≥ 0 := Nat.zero_le _
    nlinarith
  refine ⟨EL, ER,
    fun e he => by
      rcases Finset.mem_image.mp he with ⟨R, hR, rfl⟩
      simp only [eOf, dif_pos hR]; exact (hRe R hR).choose_spec.2.1,
    fun f hf => by
      rcases Finset.mem_image.mp hf with ⟨L, hL, rfl⟩
      simp only [fOf, dif_pos hL]; exact (hLf L hL).choose_spec.2.1,
    hsum,
    fun k hk => ?_,
    fun k hk => ⟨fOf (minLeft op M k),
      Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨k, hk, rfl⟩, rfl⟩, fun _ => trivial⟩,
    fun k hk => ?_⟩
  · have hR : minRight op M k ∈ Rfam := Finset.mem_image.mpr ⟨k, hk, rfl⟩
    refine ⟨eOf (minRight op M k), Finset.mem_image.mpr ⟨_, hR, rfl⟩, ?_⟩
    simp only [eOf, dif_pos hR]; exact (hRe _ hR).choose_spec.2.2 k (hR1 k hk).2
  · have hL : minLeft op M k ∈ Lfam := Finset.mem_image.mpr ⟨k, hk, rfl⟩
    refine ⟨fOf (minLeft op M k), Finset.mem_image.mpr ⟨_, hL, rfl⟩, ?_⟩
    simp only [fOf, dif_pos hL]; exact (hLf _ hL).choose_spec.2.2 k (hL1 k hk).2

/-- Every finite group `G` has a generating subset of size at most `Nat.log 2 (Fintype.card G)`. -/
lemma exists_small_generating_set (G : Type*) [Group G] [Fintype G] :
    ∃ S : Finset G, S.card ≤ Nat.log 2 (Fintype.card G) ∧ Subgroup.closure (S : Set G) = ⊤ := by
  classical
  have hstep : ∀ (t : ℕ) (S : Finset G), 2 ^ S.card ≤ (Subgroup.closure (S : Set G) : Set G).ncard →
      Fintype.card G - (Subgroup.closure (S : Set G) : Set G).ncard ≤ t →
      ∃ T : Finset G, 2 ^ T.card ≤ Fintype.card G ∧ Subgroup.closure (T : Set G) = ⊤ := by
    intro t
    induction t with
    | zero =>
      intro S h2 hrem
      refine ⟨S, h2.trans ?_, ?_⟩
      · simpa [Nat.card_eq_fintype_card] using
          Set.ncard_le_ncard (Set.subset_univ (Subgroup.closure (S : Set G) : Set G))
            (Set.toFinite _)
      · by_contra hne
        obtain ⟨g, hg⟩ : ∃ g : G, g ∉ Subgroup.closure (S : Set G) := by
          by_contra! hall; exact hne ((Subgroup.eq_top_iff' _).mpr hall)
        have hlt : (Subgroup.closure (S : Set G) : Set G).ncard <
            (Set.univ : Set G).ncard :=
          Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
            ⟨Set.subset_univ _, fun h => hg (by
              have : g ∈ (Set.univ : Set G) := trivial; rwa [← h] at this)⟩) (Set.toFinite _)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hlt; omega
    | succ t ih =>
      intro S h2 hrem
      by_cases htop : Subgroup.closure (S : Set G) = ⊤
      · refine ⟨S, h2.trans ?_, htop⟩
        simpa [Nat.card_eq_fintype_card] using
          Set.ncard_le_ncard (Set.subset_univ (Subgroup.closure (S : Set G) : Set G))
            (Set.toFinite _)
      · obtain ⟨g, hg⟩ : ∃ g : G, g ∉ Subgroup.closure (S : Set G) := by
          by_contra! hall; exact htop ((Subgroup.eq_top_iff' _).mpr hall)
        set H := Subgroup.closure (S : Set G)
        let S' := insert g S
        have hgnot : g ∉ S := fun h => hg (Subgroup.subset_closure h)
        set H' := Subgroup.closure (S' : Set G)
        have hHH' : (H : Set G) ⊆ (H' : Set G) :=
          Subgroup.closure_mono (by simp [S', Set.subset_insert])
        have hgH' : g ∈ H' := Subgroup.subset_closure (by simp [S'])
        have hcoset : ((fun x => x * g) '' (H : Set G)) ⊆ (H' : Set G) := by
          rintro _ ⟨x, hx, rfl⟩; exact H'.mul_mem (hHH' hx) hgH'
        have hdisj : Disjoint (H : Set G) ((fun x => x * g) '' (H : Set G)) := by
          rw [Set.disjoint_left]
          rintro _ hy ⟨x, hx, rfl⟩
          exact hg (by simpa using H.mul_mem (H.inv_mem hx) hy)
        have hcard2 : 2 * (H : Set G).ncard ≤ (H' : Set G).ncard := by
          have hunion := Set.ncard_le_ncard (Set.union_subset hHH' hcoset) (Set.toFinite _)
          rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
            Set.ncard_image_of_injective _ (mul_left_injective g)] at hunion
          omega
        have hpos : 1 ≤ (H : Set G).ncard :=
          Set.ncard_pos (Set.toFinite _) |>.mpr ⟨1, H.one_mem⟩
        refine ih S' (by rw [Finset.card_insert_of_notMem hgnot, pow_succ']; linarith) (by
          have hgt : (H : Set G).ncard + 1 ≤ (H' : Set G).ncard := by linarith
          have hle : (H' : Set G).ncard ≤ Fintype.card G := by
            simpa [Nat.card_eq_fintype_card] using
              Set.ncard_le_ncard (Set.subset_univ (H' : Set G)) (Set.toFinite _)
          have hrem' : Fintype.card G - (H : Set G).ncard ≤ t + 1 := hrem
          change Fintype.card G - (H' : Set G).ncard ≤ t
          omega)
  obtain ⟨T, h2T, htop⟩ := hstep (Fintype.card G) ∅
    (by rw [Finset.card_empty, pow_zero]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨1,
      Subgroup.one_mem _⟩) (by omega)
  exact ⟨T, Nat.le_log_of_pow_le (by norm_num) h2T, htop⟩

/-- Number of labelled simple semigroups on `Fin r`. -/
noncomputable def simpleCount (r : ℕ) : ℕ :=
  letI := Classical.decPred (@IsSimpleSemigroup r)
  ((Finset.univ : Finset (Fin r → Fin r → Fin r)).filter IsSimpleSemigroup).card

/-- Every finite simple semigroup on `Fin r` (`r ≥ 2`) has a generating subset of size at most
`a + b + ⌊log₂ r⌋ ≤ r + 1 + ⌊log₂ r⌋`, and in fact via Rees matrix structure `simpleCount r ≤
r ^ (r * (Nat.log 2 r + 8))`. -/
lemma simpleCount_le {r : ℕ} (hr : 2 ≤ r) :
    simpleCount r ≤ r ^ (r * (Nat.log 2 r + 8)) := by
  classical
  set gmax := Nat.log 2 r
  set S := (Finset.univ : Finset (Fin r → Fin r → Fin r)).filter IsSimpleSemigroup
  -- For each `mul ∈ S`, `M = univ` is a minimal ideal of size `r ≥ 2`. Pick `e₀` idempotent in
  -- `R₀ ∩ L₀`, where `H = R₀ ∩ L₀` is a finite group of order `≤ r` (hence generated by a list of
  -- length `gmax`), and pick `u_i ∈ R_i ∩ L₀`, `v_j ∈ R₀ ∩ L_j`. Then `mul` is uniquely determined
  -- by: (1) `e₀` (`r`), (2) `gen : Fin gmax → Fin r` and `mul (gen t) : Fin r → Fin r` (`r^gmax *
  -- r^(r * gmax)`), (3) `u, u', v, v' : Fin r → Fin r` mapping each `k` to its `(u_i, u'_i, v_j,
  -- v'_j)` (`r^(4 r)`), (4) `hOf : Fin r → Fin r` (`r^r`), and (5) sandwich `p(k) = mul (v_j(k))`
  -- wait: `mul (v_j) (u_i)` takes `a * b ≤ r` values (`r^r` via bijection `(R_i, L_j) ↦ meet`)!
  -- Total: `r * r^gmax * r^(r * gmax) * r^(4 r) * r^r * r^r = r^(r * (gmax + 6) + gmax + 1)
  -- ≤ r^(r * (gmax + 8))`!!
  -- Clean direct Rees-Suschkewitsch encoding into a single product type of cardinality
  -- `≤ r ^ (r * (gmax + 8))`:
  -- Key tuple for `mul ∈ S`:
  --   `gen : Fin gmax → Fin r`       (`r ^ gmax`, with `1` if `gmax = 0`)
  --   `gm  : Fin gmax → Fin r → Fin r` (`r ^ (gmax * r)`: `gm t x = mul (gen t) x`)
  --   `u   : Fin r → Fin r`          (`r ^ r`: `u k ∈ R(k) ∩ L₀`)
  --   `v   : Fin r → Fin r`          (`r ^ r`: `v k ∈ R₀ ∩ L(k)`)
  --   `h   : Fin r → Fin r`          (`r ^ r`: `h k ∈ H = R₀ ∩ L₀`, `k = mul (mul (u k) (h k)) (v
  -- k)`)
  --   `ul  : Fin r → Fin r`          (`r ^ r`: for `x ∈ H`, `mul (u k) x`? Wait: `a * |H| ≤ r`!!
  --     Map `(R_i, x ∈ H) ↦ mul u_i x ∈ R_i ∩ L₀` is INJECTIVE into `Fin r`, AND `(x ∈ H, L_j) ↦
  --     mul x v_j ∈ R₀ ∩ L_j` is INJECTIVE into `Fin r`, AND `(L_j, R_i) ↦ mul u_i v_j ∈ R_i ∩ L_j`
  --     is INJECTIVE into `Fin r`!!)
  --   EVEN SIMPLER!! `mul` is generated by `G_all := {u_i} ∪ {v_j} ∪ gen(H)` of size
  --   `a + b + gmax`? No, `{u_i}` has size `a`, `{v_j}` has size `b`, `a + b ≤ r + 1`, so just
  --   recording `mul x` for `x ∈ G` would be `r ^ (r^2)`. Instead:
  --   1. `H = R₀ ∩ L₀` multiplication is COMPLETELY determined by `gm t x = mul (gen t) x`
  --      (`t : Fin gmax`, `x : Fin r`) because `gen` generates the group `H` (as a monoid, since
  --      `H` is finite, every `h ∈ H` is a positive word in `gen` [with `e₀` included]!!)!
  --      Size: `r ^ ((gmax + 1) * r)`.
  --   2. Every `k : Fin r` equals `mul (mul (u k) (h k)) (v k)` with `u k = u_{R(k)} ∈ R(k) ∩ L₀`,
  --      `h k ∈ H`, `v k = v_{L(k)} ∈ R₀ ∩ L(k)`. Record `u, h, v : Fin r → Fin r` (`r ^ (3 r)`),
  --      AND record `rep : Fin r → Fin r → Fin r`? No, to recover `mul (mul u_i x) v_j` from
  --      `(u_i, x, v_j)` (with `x ∈ H`), record:
  --      - `pack : Fin r → Fin r`? There are only `a * |H| * b ≤ r` triples `(u_i, x, v_j)`!!
  --        Wait: `k ↦ (u k, h k, v k)` is a BIJECTION from `Fin r` onto `U × H × V`!!
  --        Because `|R_i ∩ L_j| = |H|` for all `i, j`, so `a * b * |H| = r`!!
  --        THEREFORE `(u, h, v) : Fin r → Fin r × Fin r × Fin r` ALREADY INVERTS ITSELF!! Given
  --        `(u_i, x, v_j)`, `mul (mul u_i x) v_j` IS THE UNIQUE `k : Fin r` WITH
  --        `(u k, h k, v k) = (u_i, x, v_j)`!! **ZERO EXTRA BITS!!**
  --   3. And to recover `sand(v_j, u_i) := mul v_j u_i ∈ H`: the map `(u_i, v_j) ↦ mul (mul u_i
  -- e₀) v_j`
  --      is the UNIQUE `k : Fin r` with `(u k, h k, v k) = (u_i, e₀, v_j)`, so recording ONE map
  --      `sand : Fin r → Fin r` defined by `sand k := mul (v k) (u k)` gives `mul (v k₁) (u k₂) =
  --      sand k*` where `k*` is the unique `k` with `(u k, h k, v k) = (u k₂, e₀, v k₁)`!!
  --   **TOTAL ENCODING OF EVERY SIMPLE SEMIGROUP ON `Fin r`**:
  --   `(e₀, gen : Fin gmax → Fin r, gm : Fin gmax → Fin r → Fin r, u, h, v, sand : Fin r → Fin r)`!
  --   **TOTAL CARDINALITY**: `r * r^gmax * r^(gmax * r) * r^(4 * r) = r^(r * (gmax + 4) + gmax + 1)
  --   ≤ r ^ (r * (gmax + 6)) ≤ r ^ (r * (gmax + 8))`!!
  --   **AND RECONSTRUCTION IS 10 LINES!!**
  let Key := Fin r × (Fin gmax → Fin r) × (Fin gmax → Fin r → Fin r) ×
    (Fin r → Fin r) × (Fin r → Fin r) × (Fin r → Fin r) × (Fin r → Fin r)
  have hcode : ∀ mul ∈ S, ∃ key : Key,
      let (e₀, gen, gm, u, h, v, sand) := key
      (∀ t x, gm t x = mul (gen t) x) ∧
      (∀ x, (∃ k, h k = x) → mul e₀ x = x ∧
        ∃ l : List (Fin gmax), l.foldr (fun t acc => mul (gen t) acc) e₀ = x) ∧
      (∀ k, mul (mul (u k) (h k)) (v k) = k) ∧
      (∀ i j x, (∃ k, u k = i) → (∃ k, v k = j) → (∃ k, h k = x) →
        ∀ k', u k' = i → h k' = x → v k' = j → mul (mul i x) j = k') ∧
      (∀ i j x, (∃ k, u k = i) → (∃ k, v k = j) → (∃ k, h k = x) →
        ∃ k, u k = i ∧ h k = x ∧ v k = j) ∧
      (∀ x y, (∃ k, h k = x) → (∃ k, h k = y) → ∃ k, h k = mul x y) ∧
      (∃ k, h k = e₀) ∧
      (∀ k, sand k = mul (v k) (u k)) ∧
      (∀ k₁ k₂, ∃ k, h k = mul (v k₁) (u k₂)) := by
    intro mul hmul
    have hsim : IsSimpleSemigroup mul := (Finset.mem_filter.mp hmul).2
    have ha : Assoc mul := hsim.1
    have hM : IsMinIdeal mul Finset.univ :=
      ⟨⟨⟨⟨0, by omega⟩, Finset.mem_univ _⟩, fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
        fun J hJ _ => hsim.2 J hJ⟩
    have hr' : 2 ≤ (Finset.univ : Finset (Fin r)).card := by simpa
    obtain ⟨hR1, hR2, hR3⟩ := minRight_structure ha hM hr'
    obtain ⟨hL1, hL2, hL3⟩ := minLeft_structure ha hM hr'
    let z0 : Fin r := ⟨0, by omega⟩
    obtain ⟨e₀, he₀R, he₀_idem, he₀_left⟩ := hR3 z0 (Finset.mem_univ _)
    set R₀ := minRight mul Finset.univ e₀
    set L₀ := minLeft mul Finset.univ e₀
    have he₀R0 : R₀ = minRight mul Finset.univ z0 := hR2 z0 (Finset.mem_univ _) e₀ he₀R
    have he₀_l : ∀ x ∈ R₀, mul e₀ x = x := fun x hx => he₀_left x (he₀R0 ▸ hx)
    have he₀_r : ∀ x ∈ L₀, mul x e₀ = x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      rw [ha w e₀ e₀, he₀_idem]
    -- `H = R₀ ∩ L₀` is a finite group with identity `e₀`!
    set H := R₀ ∩ L₀
    have he₀H : e₀ ∈ H := Finset.mem_inter.mpr
      ⟨(hR1 e₀ (Finset.mem_univ _)).2, (hL1 e₀ (Finset.mem_univ _)).2⟩
    have hH_mul : ∀ x ∈ H, ∀ y ∈ H, mul x y ∈ H := by
      intro x hx y hy
      rcases Finset.mem_inter.mp hx with ⟨hxR, _⟩
      rcases Finset.mem_inter.mp hy with ⟨_, hyL⟩
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · change mul x y ∈ minRight mul Finset.univ e₀
        rw [← hR2 e₀ (Finset.mem_univ _) x hxR]
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      · change mul x y ∈ minLeft mul Finset.univ e₀
        rw [← hL2 e₀ (Finset.mem_univ _) y hyL]
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    have hH_inv : ∀ x ∈ H, ∃ y ∈ H, mul x y = e₀ ∧ mul y x = e₀ := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxR, hxL⟩
      have heR : e₀ ∈ minRight mul Finset.univ x := by
        rw [hR2 e₀ (Finset.mem_univ _) x hxR]; exact (Finset.mem_inter.mp he₀H).1
      rcases Finset.mem_image.mp heR with ⟨s, _, hxs⟩
      set y := mul (mul e₀ s) e₀
      have hyR : y ∈ R₀ := Finset.mem_image.mpr ⟨mul s e₀, Finset.mem_univ _, (ha _ _ _).symm⟩
      have hyL : y ∈ L₀ := Finset.mem_image.mpr ⟨mul e₀ s, Finset.mem_univ _, rfl⟩
      have hxy : mul x y = e₀ := by
        calc mul x (mul (mul e₀ s) e₀) = mul (mul x e₀) (mul s e₀) := by rw [ha, ha]
          _ = mul x (mul s e₀) := by rw [he₀_r x hxL]
          _ = mul (mul x s) e₀ := (ha x s e₀).symm
          _ = e₀ := by rw [hxs, he₀_idem]
      have hyx_idem : mul (mul y x) (mul y x) = mul y x := by
        calc mul (mul y x) (mul y x) = mul y (mul (mul x y) x) := by rw [ha, ← ha x y x]
          _ = mul y (mul e₀ x) := by rw [hxy]
          _ = mul y x := by rw [he₀_l x hxR]
      have hyxH : mul y x ∈ H := hH_mul y (Finset.mem_inter.mpr ⟨hyR, hyL⟩) x hx
      -- Find right inverse `z ∈ R₀` of `mul y x`, then `mul y x = e₀`!
      have heR2 : e₀ ∈ minRight mul Finset.univ (mul y x) := by
        rw [hR2 e₀ (Finset.mem_univ _) _ (Finset.mem_inter.mp hyxH).1]
        exact (Finset.mem_inter.mp he₀H).1
      rcases Finset.mem_image.mp heR2 with ⟨z, _, hyxz⟩
      have hyx : mul y x = e₀ := by
        calc mul y x = mul (mul y x) e₀ := (he₀_r _ (Finset.mem_inter.mp hyxH).2).symm
          _ = mul (mul y x) (mul (mul y x) z) := by rw [hyxz]
          _ = mul (mul (mul y x) (mul y x)) z := (ha _ _ _).symm
          _ = mul (mul y x) z := by rw [hyx_idem]
          _ = e₀ := hyxz
      exact ⟨y, Finset.mem_inter.mpr ⟨hyR, hyL⟩, hxy, hyx⟩
    let invH : {x // x ∈ H} → {x // x ∈ H} := fun x =>
      ⟨(hH_inv x.1 x.2).choose, (hH_inv x.1 x.2).choose_spec.1⟩
    let grpH : Group {x // x ∈ H} :=
      { mul := fun a b => ⟨mul a.1 b.1, hH_mul a.1 a.2 b.1 b.2⟩
        one := ⟨e₀, he₀H⟩
        inv := invH
        mul_assoc := fun a b c => Subtype.ext (ha a.1 b.1 c.1)
        one_mul := fun a => Subtype.ext (he₀_l a.1 (Finset.mem_inter.mp a.2).1)
        mul_one := fun a => Subtype.ext (he₀_r a.1 (Finset.mem_inter.mp a.2).2)
        inv_mul_cancel := fun a => Subtype.ext (hH_inv a.1 a.2).choose_spec.2.2 }
    obtain ⟨Sgen, hSgen_c, hSgen_top⟩ := exists_small_generating_set {x // x ∈ H}
    have hH_le : Fintype.card {x // x ∈ H} ≤ r := by
      simpa using Finset.card_le_univ H
    have hSc : Sgen.card ≤ gmax := hSgen_c.trans (Nat.log_mono_right hH_le)
    let slist := Sgen.toList
    let gen : Fin gmax → Fin r := fun t =>
      if ht : t.1 < slist.length then (slist[t.1]).1 else e₀
    have hgen_mem : ∀ t, gen t ∈ H := fun t => by
      dsimp [gen]; split_ifs with ht; exacts [(slist[t.1]).2, he₀H]
    -- In a finite group, every element of `Subgroup.closure Sgen` is a positive product of `Sgen`!
    have hpos_word : ∀ g : {x // x ∈ H},
        ∃ l : List (Fin gmax), l.foldr (fun t acc => mul (gen t) acc) e₀ = g.1 := by
      -- Closure under multiplication and finite-order inverses `s⁻¹ = s^(|H| - 1)`!
      let Msub : Submonoid {x // x ∈ H} :=
        { carrier := {g | ∃ l : List (Fin gmax),
            l.foldr (fun t acc => mul (gen t) acc) e₀ = g.1}
          one_mem' := ⟨[], rfl⟩
          mul_mem' := by
            rintro a b ⟨la, hla⟩ ⟨lb, hlb⟩
            refine ⟨la ++ lb, ?_⟩
            induction la generalizing a with
            | nil =>
              change lb.foldr (fun t acc => mul (gen t) acc) e₀ = mul a.1 b.1
              have ha1 : a.1 = e₀ := hla.symm
              rw [hlb, ha1, he₀_l b.1 (Finset.mem_inter.mp b.2).1]
            | cons hd tl ih =>
              have htl_mem : tl.foldr (fun t acc => mul (gen t) acc) e₀ ∈ H := by
                clear ih hla
                induction tl with
                | nil => exact he₀H
                | cons t ts ih2 => exact hH_mul _ (hgen_mem t) _ ih2
              simp only [List.cons_append, List.foldr_cons] at hla ⊢
              have h1 := @ih ⟨_, htl_mem⟩ rfl
              calc mul (gen hd) (List.foldr (fun t acc => mul (gen t) acc) e₀ (tl ++ lb))
                  = mul (gen hd) (mul (List.foldr (fun t acc => mul (gen t) acc) e₀ tl) b.1) :=
                      by rw [h1]; rfl
                _ = mul (mul (gen hd) (List.foldr (fun t acc => mul (gen t) acc) e₀ tl)) b.1 :=
                      (ha _ _ _).symm
                _ = mul a.1 b.1 := by rw [hla] }
      have hpow_mem : ∀ s ∈ Msub, ∀ m : ℕ, s ^ m ∈ Msub := fun s hs m => Msub.pow_mem hs m
      let Gsub : Subgroup {x // x ∈ H} :=
        { Msub with
          inv_mem' := fun {s} hs => by
            have hfc : 0 < Fintype.card {x // x ∈ H} := Fintype.card_pos_iff.mpr ⟨⟨e₀, he₀H⟩⟩
            have hinv : s⁻¹ = s ^ (Fintype.card {x // x ∈ H} - 1) := by
              apply mul_left_cancel (a := s)
              rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hfc, pow_card_eq_one]
            rw [hinv]; exact hpow_mem s hs _ }
      have hSsub : (Sgen : Set {x // x ∈ H}) ⊆ Gsub := by
        intro s hs
        have hsl : s ∈ slist := Finset.mem_toList.mpr hs
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hsl
        have hlen : slist.length ≤ gmax := by simpa [slist] using hSc
        refine ⟨[⟨idx, by omega⟩], ?_⟩
        simp only [List.foldr_cons, List.foldr_nil, gen, dif_pos hidx, hget]
        exact he₀_r s.1 (Finset.mem_inter.mp s.2).2
      have htop : Gsub = ⊤ := top_unique (by
        rw [← hSgen_top]; exact (Subgroup.closure_le Gsub).mpr hSsub)
      exact fun g => by have : g ∈ (⊤ : Subgroup {x // x ∈ H}) := trivial; rwa [← htop] at this
    -- Choose Rees frame `(u_R, u'_R)` for each minimal right ideal `R` and `(v_L, v'_L)` for each
    -- `L`!
    let Rfam := (Finset.univ : Finset (Fin r)).image (minRight mul Finset.univ)
    let Lfam := (Finset.univ : Finset (Fin r)).image (minLeft mul Finset.univ)
    have hu_ex : ∀ R ∈ Rfam, ∃ u u' : Fin r, u ∈ R ∩ L₀ ∧ u' ∈ R₀ ∧
        mul u' u = e₀ ∧ ∀ x ∈ R, mul (mul u u') x = x := by
      intro R hR
      rcases Finset.mem_image.mp hR with ⟨k, _, rfl⟩
      obtain ⟨e, he, _, hid⟩ := hR3 k (Finset.mem_univ _)
      set u := mul e e₀
      have huR : u ∈ minRight mul Finset.univ k := by
        rw [← hR2 k (Finset.mem_univ _) e he]; exact Finset.mem_image.mpr ⟨e₀, Finset.mem_univ _,
          rfl⟩
      have huL : u ∈ L₀ := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
      have he0_in : e₀ ∈ minLeft mul Finset.univ u := by
        rw [hL2 e₀ (Finset.mem_univ _) u huL]; exact (Finset.mem_inter.mp he₀H).2
      rcases Finset.mem_image.mp he0_in with ⟨w, _, hwu⟩
      set u' := mul e₀ w
      have hu'R : u' ∈ R₀ := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
      have hu'u : mul u' u = e₀ := by rw [ha e₀ w u, hwu, he₀_idem]
      have huu'_idem : mul (mul u u') (mul u u') = mul u u' := by
        rw [ha u u' (mul u u'), ← ha u' u u', hu'u, he₀_l u' hu'R]
      have huu'_R : mul u u' ∈ minRight mul Finset.univ k := by
        rw [← hR2 k (Finset.mem_univ _) u huR]; exact Finset.mem_image.mpr ⟨u', Finset.mem_univ _,
          rfl⟩
      refine ⟨u, u', Finset.mem_inter.mpr ⟨huR, huL⟩, hu'R, hu'u, fun x hx => ?_⟩
      rw [← hR2 k (Finset.mem_univ _) (mul u u') huu'_R] at hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      rw [← ha, huu'_idem]
    have hv_ex : ∀ L ∈ Lfam, ∃ v v' : Fin r, v ∈ R₀ ∩ L ∧ v' ∈ L₀ ∧
        mul v v' = e₀ ∧ ∀ x ∈ L, mul x (mul v' v) = x := by
      intro L hL
      rcases Finset.mem_image.mp hL with ⟨k, _, rfl⟩
      obtain ⟨f, hf, _, hid⟩ := hL3 k (Finset.mem_univ _)
      set v := mul e₀ f
      have hvR : v ∈ R₀ := Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩
      have hvL : v ∈ minLeft mul Finset.univ k := by
        rw [← hL2 k (Finset.mem_univ _) f hf]; exact Finset.mem_image.mpr ⟨e₀, Finset.mem_univ _,
          rfl⟩
      have he0_in : e₀ ∈ minRight mul Finset.univ v := by
        rw [hR2 e₀ (Finset.mem_univ _) v hvR]; exact (Finset.mem_inter.mp he₀H).1
      rcases Finset.mem_image.mp he0_in with ⟨w, _, hvw⟩
      set v' := mul w e₀
      have hv'L : v' ∈ L₀ := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
      have hvv' : mul v v' = e₀ := by rw [← ha v w e₀, hvw, he₀_idem]
      have hv'v_idem : mul (mul v' v) (mul v' v) = mul v' v := by
        rw [← ha (mul v' v) v' v, ha v' v v', hvv', he₀_r v' hv'L]
      have hv'v_L : mul v' v ∈ minLeft mul Finset.univ k := by
        rw [← hL2 k (Finset.mem_univ _) v hvL]; exact Finset.mem_image.mpr ⟨v', Finset.mem_univ _,
          rfl⟩
      refine ⟨v, v', Finset.mem_inter.mpr ⟨hvR, hvL⟩, hv'L, hvv', fun x hx => ?_⟩
      rw [← hL2 k (Finset.mem_univ _) (mul v' v) hv'v_L] at hx
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      rw [ha, hv'v_idem]
    let uR : Fin r → Fin r := fun k =>
      (hu_ex _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).choose
    let u'R : Fin r → Fin r := fun k =>
      (hu_ex _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).choose_spec.choose
    let vL : Fin r → Fin r := fun k =>
      (hv_ex _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).choose
    let v'L : Fin r → Fin r := fun k =>
      (hv_ex _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).choose_spec.choose
    let hK : Fin r → Fin r := fun k => mul (mul (u'R k) k) (v'L k)
    have hhK_mem : ∀ k, hK k ∈ H := fun k => by
      have hu := (hu_ex _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k,
        rfl⟩)).choose_spec.choose_spec
      have hv := (hv_ex _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k,
        rfl⟩)).choose_spec.choose_spec
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · dsimp only [hK]; change _ ∈ minRight mul Finset.univ e₀
        rw [← hR2 e₀ (Finset.mem_univ _) (u'R k) hu.2.1, ha]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      · change _ ∈ minLeft mul Finset.univ e₀
        rw [← hL2 e₀ (Finset.mem_univ _) (v'L k) hv.2.1]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hdecomp : ∀ k, mul (mul (uR k) (hK k)) (vL k) = k := fun k => by
      have hu := (hu_ex _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k,
        rfl⟩)).choose_spec.choose_spec
      have hv := (hv_ex _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k,
        rfl⟩)).choose_spec.choose_spec
      dsimp [hK]
      calc mul (mul (uR k) (mul (mul (u'R k) k) (v'L k))) (vL k)
          = mul (mul (mul (uR k) (u'R k)) k) (mul (v'L k) (vL k)) := by
              have h : ∀ a b c, mul (mul a b) c = mul a (mul b c) := ha; simp only [h]
        _ = mul k (mul (v'L k) (vL k)) := by rw [hu.2.2.2 k (hR1 k (Finset.mem_univ _)).2]
        _ = k := hv.2.2.2 k (hL1 k (Finset.mem_univ _)).2
    have hsurj : ∀ i j x, (∃ k, uR k = i) → (∃ k, vL k = j) → x ∈ H →
        ∃ k, uR k = i ∧ hK k = x ∧ vL k = j := by
      rintro _ _ x ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ hxH
      have hu := (hu_ex _ (Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _,
        rfl⟩)).choose_spec.choose_spec
      have hv := (hv_ex _ (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _,
        rfl⟩)).choose_spec.choose_spec
      set k := mul (mul (uR k₁) x) (vL k₂)
      have hkR : minRight mul Finset.univ k = minRight mul Finset.univ k₁ := by
        refine hR2 k₁ (Finset.mem_univ _) k ?_
        dsimp only [k]
        rw [← hR2 k₁ (Finset.mem_univ _) (uR k₁) (Finset.mem_inter.mp hu.1).1, ha]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hkL : minLeft mul Finset.univ k = minLeft mul Finset.univ k₂ := by
        refine hL2 k₂ (Finset.mem_univ _) k ?_
        rw [← hL2 k₂ (Finset.mem_univ _) (vL k₂) (Finset.mem_inter.mp hv.1).2]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have hu_eq : uR k = uR k₁ := by dsimp only [uR]; simp only [hkR]
      have hu'_eq : u'R k = u'R k₁ := by dsimp only [u'R]; simp only [hkR]
      have hv_eq : vL k = vL k₂ := by dsimp only [vL]; simp only [hkL]
      have hv'_eq : v'L k = v'L k₂ := by dsimp only [v'L]; simp only [hkL]
      refine ⟨k, hu_eq, ?_, hv_eq⟩
      dsimp [hK, k]; rw [hu'_eq, hv'_eq]
      calc mul (mul (u'R k₁) (mul (mul (uR k₁) x) (vL k₂))) (v'L k₂)
          = mul (mul (mul (u'R k₁) (uR k₁)) x) (mul (vL k₂) (v'L k₂)) := by
              have h : ∀ a b c, mul (mul a b) c = mul a (mul b c) := ha; simp only [h]
        _ = mul (mul e₀ x) e₀ := by rw [hu.2.2.1, hv.2.2.1]
        _ = x := by rw [he₀_l x (Finset.mem_inter.mp hxH).1, he₀_r x (Finset.mem_inter.mp hxH).2]
    have hhK_iff : ∀ x, (∃ k, hK k = x) ↔ x ∈ H := fun x =>
      ⟨by rintro ⟨k, rfl⟩; exact hhK_mem k,
       fun hx => let ⟨k, _, hk, _⟩ := hsurj _ _ x ⟨z0, rfl⟩ ⟨z0, rfl⟩ hx; ⟨k, hk⟩⟩
    have hsand_H : ∀ k₁ k₂, mul (vL k₁) (uR k₂) ∈ H := fun k₁ k₂ => by
      have hv := (hv_ex _ (Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _,
        rfl⟩)).choose_spec.choose_spec
      have hu := (hu_ex _ (Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _,
        rfl⟩)).choose_spec.choose_spec
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · change _ ∈ minRight mul Finset.univ e₀
        rw [← hR2 e₀ (Finset.mem_univ _) (vL k₁) (Finset.mem_inter.mp hv.1).1]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      · change _ ∈ minLeft mul Finset.univ e₀
        rw [← hL2 e₀ (Finset.mem_univ _) (uR k₂) (Finset.mem_inter.mp hu.1).2]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    refine ⟨(e₀, gen, fun t x => mul (gen t) x, uR, hK, vL, fun k => mul (vL k) (uR k)),
      fun _ _ => rfl,
      fun x hx => ⟨he₀_l x (Finset.mem_inter.mp ((hhK_iff x).mp hx)).1,
        hpos_word ⟨x, (hhK_iff x).mp hx⟩⟩,
      hdecomp,
      fun _ _ _ _ _ _ k' hi hx hj => by rw [← hi, ← hx, ← hj, hdecomp k'],
      fun i j x hi hj hx => hsurj i j x hi hj ((hhK_iff x).mp hx),
      fun x y hx hy => (hhK_iff _).mpr (hH_mul x ((hhK_iff x).mp hx) y ((hhK_iff y).mp hy)),
      (hhK_iff e₀).mpr he₀H,
      fun _ => rfl,
      fun k₁ k₂ => (hhK_iff _).mpr (hsand_H k₁ k₂)⟩
  let z0 : Fin r := ⟨0, by omega⟩
  let dflt : Key := (z0, fun _ => z0, fun _ _ => z0, fun _ => z0, fun _ => z0,
    fun _ => z0, fun _ => z0)
  let keyOf : (Fin r → Fin r → Fin r) → Key := fun mul =>
    if h : mul ∈ S then (hcode mul h).choose else dflt
  have hinj : Set.InjOn keyOf S := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hs₁ := (hcode m₁ hm₁).choose_spec
    have hs₂ := (hcode m₂ hm₂).choose_spec
    have hk : (hcode m₁ hm₁).choose = (hcode m₂ hm₂).choose := by
      have h1 : keyOf m₁ = (hcode m₁ hm₁).choose := dif_pos hm₁
      have h2 : keyOf m₂ = (hcode m₂ hm₂).choose := dif_pos hm₂
      exact h1.symm.trans (heq.trans h2)
    rcases heq1 : (hcode m₁ hm₁).choose with ⟨e₀, gen, gm, u, h, v, sand⟩
    rw [heq1] at hs₁ hk; rw [← hk] at hs₂
    rcases hs₁ with ⟨hgm₁, hH₁, hdec₁, _, hsurj₁, hcl₁, he₀₁, hsand₁, hvu₁⟩
    rcases hs₂ with ⟨hgm₂, hH₂, hdec₂, _, _, _, _, hsand₂, _⟩
    have ha₁ : Assoc m₁ := (Finset.mem_filter.mp hm₁).2.1
    have ha₂ : Assoc m₂ := (Finset.mem_filter.mp hm₂).2.1
    have hHmul : ∀ x y, (∃ k, h k = x) → (∃ k, h k = y) → m₁ x y = m₂ x y := by
      intro x y hx hy
      obtain ⟨_, l, hl⟩ := hH₁ x hx
      have hfold : ∀ ws : List (Fin gmax),
          ws.foldr (fun t acc => m₁ (gen t) acc) e₀ =
          ws.foldr (fun t acc => m₂ (gen t) acc) e₀ ∧
          m₁ (ws.foldr (fun t acc => m₁ (gen t) acc) e₀) y =
          m₂ (ws.foldr (fun t acc => m₂ (gen t) acc) e₀) y := by
        intro ws
        induction ws with
        | nil => exact ⟨rfl, (hH₁ y hy).1.trans (hH₂ y hy).1.symm⟩
        | cons t ts ih =>
          simp only [List.foldr_cons]
          refine ⟨by rw [ih.1, ← hgm₁, hgm₂], by rw [ha₁, ha₂, ih.2, ← hgm₁, hgm₂]⟩
      have hf := (hfold l).2
      rwa [← (hfold l).1, hl] at hf
    have hvu : ∀ k₁ k₂, m₁ (v k₁) (u k₂) = m₂ (v k₁) (u k₂) := by
      intro k₁ k₂
      obtain ⟨k, huk, _, hvk⟩ := hsurj₁ (u k₂) (v k₁) e₀ ⟨k₂, rfl⟩ ⟨k₁, rfl⟩ he₀₁
      rw [← hvk, ← huk, ← hsand₁ k, hsand₂ k]
    funext k₁ k₂
    have hp_mem : ∃ k, h k = m₁ (v k₁) (u k₂) := hvu₁ k₁ k₂
    have hhp_mem : ∃ k, h k = m₁ (h k₁) (m₁ (v k₁) (u k₂)) := hcl₁ _ _ ⟨k₁, rfl⟩ hp_mem
    set w := m₁ (m₁ (h k₁) (m₁ (v k₁) (u k₂))) (h k₂)
    have hw_mem : ∃ k, h k = w := hcl₁ _ _ hhp_mem ⟨k₂, rfl⟩
    have hw_eq : w = m₂ (m₂ (h k₁) (m₂ (v k₁) (u k₂))) (h k₂) := by
      dsimp [w]
      rw [hHmul _ _ hhp_mem ⟨k₂, rfl⟩, hHmul _ _ ⟨k₁, rfl⟩ hp_mem, hvu k₁ k₂]
    obtain ⟨ks, huks, hhks, hvks⟩ := hsurj₁ (u k₁) (v k₂) w ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ hw_mem
    calc m₁ k₁ k₂
        = m₁ (m₁ (m₁ (u k₁) (h k₁)) (v k₁)) (m₁ (m₁ (u k₂) (h k₂)) (v k₂)) := by
            nth_rw 1 [← hdec₁ k₁, ← hdec₁ k₂]
      _ = m₁ (m₁ (u k₁) w) (v k₂) := by
            dsimp only [w]
            have h1 : ∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c) := ha₁; simp only [h1]
      _ = ks := by rw [← huks, ← hhks, ← hvks, hdec₁ ks]
      _ = m₂ (m₂ (u k₁) w) (v k₂) := by rw [← huks, ← hhks, ← hvks, hdec₂ ks]
      _ = m₂ (m₂ (m₂ (u k₁) (h k₁)) (v k₁)) (m₂ (m₂ (u k₂) (h k₂)) (v k₂)) := by
            dsimp only [w] at hw_eq ⊢; rw [hw_eq]
            have h2 : ∀ a b c, m₂ (m₂ a b) c = m₂ a (m₂ b c) := ha₂; simp only [h2]
      _ = m₂ k₁ k₂ := by rw [hdec₂ k₁, hdec₂ k₂]
  calc simpleCount r = (S.image keyOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card Key := Finset.card_le_univ _
    _ = r ^ (1 + gmax + gmax * r + 4 * r) := by
        simp only [Key, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
        simp only [pow_add, pow_one, pow_mul, mul_assoc]
        ring
    _ ≤ r ^ (r * (gmax + 8)) :=
        Nat.pow_le_pow_right (by omega) (by
          have hgr : gmax ≤ r := (Nat.log_lt_self 2 (by omega)).le
          have he : r * (gmax + 8) = r * gmax + 8 * r := by ring
          have he2 : gmax * r = r * gmax := mul_comm gmax r
          omega)

/-- Basic properties of `Iso` and invariance of `Assoc` and `HasZero`. -/
lemma iso_refl {n : ℕ} (op : Fin n → Fin n → Fin n) : Iso op op :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

lemma iso_symm {n : ℕ} {op op' : Fin n → Fin n → Fin n} (h : Iso op op') : Iso op' op := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ.symm, fun a b => σ.injective ?_⟩
  rw [σ.apply_symm_apply, hσ, σ.apply_symm_apply, σ.apply_symm_apply]

lemma iso_trans {n : ℕ} {op₁ op₂ op₃ : Fin n → Fin n → Fin n}
    (h₁ : Iso op₁ op₂) (h₂ : Iso op₂ op₃) : Iso op₁ op₃ := by
  rcases h₁ with ⟨σ₁, hσ₁⟩; rcases h₂ with ⟨σ₂, hσ₂⟩
  exact ⟨σ₁.trans σ₂, fun a b => by simp [hσ₁, hσ₂]⟩

lemma hasZero_of_iso {n : ℕ} {op op' : Fin n → Fin n → Fin n}
    (h : Iso op op') (hz : HasZero op) : HasZero op' := by
  rcases h with ⟨σ, hσ⟩; rcases hz with ⟨z, hz⟩
  refine ⟨σ z, fun a => ?_⟩
  obtain ⟨h1, h2⟩ := hz (σ.symm a)
  constructor
  · calc op' a (σ z) = op' (σ (σ.symm a)) (σ z) := by simp
      _ = σ (op (σ.symm a) z) := (hσ _ _).symm
      _ = σ z := by rw [h1]
  · calc op' (σ z) a = op' (σ z) (σ (σ.symm a)) := by simp
      _ = σ (op z (σ.symm a)) := (hσ _ _).symm
      _ = σ z := by rw [h2]

/-- The number of isomorphism classes of semigroups of order `n` without a zero element. -/
noncomputable def classesNoZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op} => Iso s.1 t.1)

/-- Partition of isomorphism classes into those with a zero and those without a zero. -/
lemma classes_eq_add (n : ℕ) : classes n = classesWithZero n + classesNoZero n := by
  classical
  let Q := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => Iso s.1 t.1
  let Qz := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} => Iso s.1 t.1
  let Qn := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op} => Iso s.1 t.1
  let toSum : Q → Qz ⊕ Qn := Quot.lift
    (fun s => if hz : HasZero s.1 then Sum.inl (Quot.mk _ ⟨s.1, s.2, hz⟩)
              else Sum.inr (Quot.mk _ ⟨s.1, s.2, hz⟩))
    (fun s t h => by
      by_cases hz : HasZero s.1
      · have hzt : HasZero t.1 := hasZero_of_iso h hz
        simp only [dif_pos hz, dif_pos hzt]; exact congr_arg Sum.inl (Quot.sound h)
      · have hzt : ¬ HasZero t.1 := fun ht => hz (hasZero_of_iso (iso_symm h) ht)
        simp only [dif_neg hz, dif_neg hzt]; exact congr_arg Sum.inr (Quot.sound h))
  let fromSum : Qz ⊕ Qn → Q := Sum.elim
    (Quot.lift (fun s => Quot.mk _ ⟨s.1, s.2.1⟩) (fun _ _ h => Quot.sound h))
    (Quot.lift (fun s => Quot.mk _ ⟨s.1, s.2.1⟩) (fun _ _ h => Quot.sound h))
  have e : Q ≃ Qz ⊕ Qn :=
    { toFun := toSum
      invFun := fromSum
      left_inv := Quot.ind fun s => by
        dsimp [toSum, fromSum]; split_ifs <;> rfl
      right_inv := fun x => by
        rcases x with q | q
        · refine @Quot.ind _ _ (fun q => toSum (fromSum (Sum.inl q)) = Sum.inl q) (fun s => ?_) q
          change toSum (Quot.mk _ ⟨s.1, s.2.1⟩) = Sum.inl (Quot.mk _ s)
          dsimp only [toSum]; rw [dif_pos s.2.2]
        · refine @Quot.ind _ _ (fun q => toSum (fromSum (Sum.inr q)) = Sum.inr q) (fun s => ?_) q
          change toSum (Quot.mk _ ⟨s.1, s.2.1⟩) = Sum.inr (Quot.mk _ s)
          dsimp only [toSum]; rw [dif_neg s.2.2] }
  have : Finite Qz := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  have : Finite Qn := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  dsimp [classes, classesWithZero, classesNoZero]
  rw [Nat.card_congr e, Nat.card_sum]

/-- Theorem A (Rees quotient + Green's action upper bound on `classesNoZero n`): every isomorphism
class of zero-free semigroups of order `n ≥ 2` has a representative whose minimal ideal is the tail
`M_r = {i : Fin n | n - r ≤ i.1}` (`2 ≤ r ≤ n`), uniquely determined by its simple table on `Fin r`,
its two-sided action on `EL` and `ER` (`|EL| + |ER| ≤ r + 1`, hence `≤ r ^ ((r + 1) * (n - r))`
choices), and its labelled Rees quotient `S / M_r` in `allSemigroups (n - r + 1)` (with a `2 ^ (r
+ 1)`
factor for choosing the subsets `EL, ER ⊆ Fin r`, absorbed into `4 ^ r`). -/
private lemma minIdeal_elem_eq_of_mul_eq {n : ℕ} {b : Fin n → Fin n → Fin n}
    {M : Finset (Fin n)} {u v : Fin n}
    (hb : Assoc b) (hM : IsMinIdeal b M) (hr2 : 2 ≤ M.card)
    (hu : u ∈ M) (hv : v ∈ M)
    (hR : ∀ z ∈ M, b u z = b v z) (hL : ∀ z ∈ M, b z u = b z v) : u = v := by
  obtain ⟨hL1, _, hL3⟩ := minLeft_structure hb hM hr2
  obtain ⟨f₁, hf₁, _, hfid⟩ := hL3 u hu
  have hfM : f₁ ∈ M := (hL1 u hu).1 hf₁
  have hsameL : v ∈ minLeft b M u := by
    rcases Finset.mem_image.mp (hL1 v hv).2 with ⟨z, hz, hzb⟩
    exact Finset.mem_image.mpr ⟨z, hz, (hL z hz).trans hzb⟩
  exact ((hfid u (hL1 u hu).2).symm.trans (hR f₁ hfM)).trans (hfid v hsameL)

private lemma reesQ_is_assoc {n : ℕ} (m : ℕ) {op : Fin n → Fin n → Fin n} (ha : Assoc op)
    (_hn : 1 ≤ n) (hmn : m ≤ n)
    (hideal_l : ∀ x y : Fin n, m ≤ x.1 → ¬ (op x y).1 < m)
    (hideal_r : ∀ x y : Fin n, m ≤ y.1 → ¬ (op x y).1 < m)
    (toQ : Fin n → Fin (m + 1)) (fromQ : Fin (m + 1) → Fin n)
    (htoQ : ∀ x, toQ x = if hx : x.1 < m then ⟨x.1, Nat.lt_succ_of_lt hx⟩ else ⟨m, m.lt_succ_self⟩)
    (hfromQ : ∀ u, (hu : u.1 < m) → fromQ u = ⟨u.1, lt_of_lt_of_le hu hmn⟩) :
    Assoc (fun u v : Fin (m + 1) =>
      if u.1 < m ∧ v.1 < m then toQ (op (fromQ u) (fromQ v)) else ⟨m, m.lt_succ_self⟩) := by
  intro a b c
  have htoQ_lt : ∀ x : Fin n, (toQ x).1 < m ↔ x.1 < m := fun x => by
    rw [htoQ]; split_ifs with h <;> simp [h]
  have hfrom_to : ∀ x : Fin n, x.1 < m → fromQ (toQ x) = x := fun x hx => by
    rw [htoQ, dif_pos hx, hfromQ _ hx]
  by_cases ha_lt : a.1 < m <;> by_cases hb_lt : b.1 < m <;> by_cases hc_lt : c.1 < m
  · simp only [if_pos (And.intro ha_lt hb_lt), if_pos (And.intro hb_lt hc_lt)]
    by_cases hab : (op (fromQ a) (fromQ b)).1 < m
    · rw [if_pos ⟨(htoQ_lt _).mpr hab, hc_lt⟩, hfrom_to _ hab]
      by_cases hbc : (op (fromQ b) (fromQ c)).1 < m
      · rw [if_pos ⟨ha_lt, (htoQ_lt _).mpr hbc⟩, hfrom_to _ hbc, ha]
      · rw [if_neg (fun h => hbc ((htoQ_lt _).mp h.2)), ha]
        rw [htoQ, dif_neg (hideal_r (fromQ a) (op (fromQ b) (fromQ c)) (by omega))]
    · rw [if_neg (fun h => hab ((htoQ_lt _).mp h.1))]
      by_cases hbc : (op (fromQ b) (fromQ c)).1 < m
      · rw [if_pos ⟨ha_lt, (htoQ_lt _).mpr hbc⟩, hfrom_to _ hbc, ← ha]
        rw [htoQ, dif_neg (hideal_l (op (fromQ a) (fromQ b)) (fromQ c) (by omega))]
      · rw [if_neg (fun h => hbc ((htoQ_lt _).mp h.2))]
  all_goals
    simp only [ha_lt, hb_lt, hc_lt, Nat.lt_irrefl, and_false, false_and, ↓reduceIte]

theorem classesNoZero_le {n : ℕ} (hn : 2 ≤ n) :
    classesNoZero n ≤ ∑ r ∈ Finset.Icc 2 n,
      4 ^ r * simpleCount r * r ^ ((r + 1) * (n - r)) * (allSemigroups (n - r + 1)).card := by
  classical
  -- Tail subset `tailSet r = {i : Fin n | n - r ≤ i.1}` of cardinality `r`.
  let tailSet : ℕ → Finset (Fin n) := fun r => Finset.univ.filter fun i : Fin n => n - r ≤ i.1
  let canonSet : ℕ → Finset (Fin n → Fin n → Fin n) := fun r =>
    (allSemigroups n).filter fun op => ¬ HasZero op ∧ IsMinIdeal op (tailSet r)
  -- Step 1: `classesNoZero n ≤ ∑ r ∈ Icc 2 n, (canonSet r).card` (permute `M` onto `tailSet r`).
  have hstep1 : classesNoZero n ≤ ∑ r ∈ Finset.Icc 2 n, (canonSet r).card := by
    let Big := (Finset.Icc 2 n).biUnion canonSet
    let Qn := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op} => Iso s.1 t.1
    have hsurj : ∀ q : Qn, ∃ op ∈ Big,
        ∃ h : Assoc op ∧ ¬ HasZero op, Quot.mk _ ⟨op, h⟩ = q := by
      refine Quot.ind fun ⟨op, ha, hno⟩ => ?_
      obtain ⟨M, hM⟩ := exists_minIdeal (op := op) (by omega)
      set r := M.card
      have hr2 : 2 ≤ r := two_le_card_minIdeal hn hM hno
      have hrn : r ≤ n := (Finset.card_le_univ M).trans (by simp)
      have htc : (tailSet r).card = r := by
        have heq : tailSet r = (Finset.Ico (n - r) n).attach.map
            ⟨fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩,
             fun a b h => Subtype.ext (Fin.mk.inj h)⟩ := by
          ext i
          simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach]
          exact ⟨fun hi => ⟨⟨i.1, Finset.mem_Ico.mpr ⟨hi, i.2⟩⟩, rfl⟩,
            by rintro ⟨⟨v, hv⟩, h⟩; cases h; exact (Finset.mem_Ico.mp hv).1⟩
        rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ico]; omega
      have hcc : Mᶜ.card = (tailSet r)ᶜ.card := by
        have h1 := Finset.card_compl_add_card M
        have h2 := Finset.card_compl_add_card (tailSet r)
        omega
      let e1 : {x // x ∈ M} ≃ {x // x ∈ tailSet r} :=
        Fintype.equivOfCardEq (by simp [r, htc])
      let e2 : {x // x ∉ M} ≃ {x // x ∉ tailSet r} :=
        Fintype.equivOfCardEq (by
          simp only [← Finset.mem_compl, Fintype.card_coe]; exact hcc)
      let σ : Equiv.Perm (Fin n) :=
        { toFun := fun x => if hx : x ∈ M then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
          invFun := fun y => if hy : y ∈ tailSet r then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
          left_inv := fun x => by
            by_cases hx : x ∈ M
            · simp [dif_pos hx, (e1 ⟨x, hx⟩).2]
            · simp [dif_neg hx, (e2 ⟨x, hx⟩).2]
          right_inv := fun y => by
            by_cases hy : y ∈ tailSet r
            · simp [dif_pos hy, (e1.symm ⟨y, hy⟩).2]
            · simp [dif_neg hy, (e2.symm ⟨y, hy⟩).2] }
      have hσM : ∀ x, σ x ∈ tailSet r ↔ x ∈ M := fun x => by
        dsimp [σ]; split_ifs with hx
        · exact ⟨fun _ => hx, fun _ => (e1 ⟨x, hx⟩).2⟩
        · exact ⟨fun h => absurd h (e2 ⟨x, hx⟩).2, fun h => absurd h hx⟩
      let op' : Fin n → Fin n → Fin n := fun a b => σ (op (σ.symm a) (σ.symm b))
      have hiso : Iso op op' := ⟨σ, fun a b => by simp [op']⟩
      have ha' : Assoc op' := fun a b c => by
        dsimp only [op']; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ha]
      have hno' : ¬ HasZero op' := fun hz => hno (hasZero_of_iso (iso_symm hiso) hz)
      have hId : ∀ J : Finset (Fin n),
          IsTwoSidedIdeal op' J ↔ IsTwoSidedIdeal op (J.image σ.symm) := by
        intro J; constructor
        · rintro ⟨⟨y, hy⟩, hJ⟩
          refine ⟨⟨σ.symm y, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩, fun x hx a => ?_⟩
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          obtain ⟨hl, hr'⟩ := hJ w hw (σ a)
          refine ⟨Finset.mem_image.mpr ⟨op' (σ a) w, hl, by simp [op']⟩,
            Finset.mem_image.mpr ⟨op' w (σ a), hr', by simp [op']⟩⟩
        · rintro ⟨⟨x, hx⟩, hJ⟩
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          refine ⟨⟨y, hy⟩, fun w hw a => ?_⟩
          obtain ⟨hl, hr'⟩ := hJ (σ.symm w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩) (σ.symm a)
          rcases Finset.mem_image.mp hl with ⟨u, hu, hu_eq⟩
          rcases Finset.mem_image.mp hr' with ⟨v, hv, hv_eq⟩
          exact ⟨by convert hu; exact σ.symm.injective (by simpa [op'] using hu_eq.symm),
            by convert hv; exact σ.symm.injective (by simpa [op'] using hv_eq.symm)⟩
      have hpre : (tailSet r).image σ.symm = M := by
        ext x; simp only [Finset.mem_image]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact (hσM _).mp (by simpa using hy),
          fun hx => ⟨σ x, (hσM x).mpr hx, by simp⟩⟩
      have hM' : IsMinIdeal op' (tailSet r) := by
        refine ⟨(hId _).mpr (hpre.symm ▸ hM.1), fun J hJ hJsub => ?_⟩
        have heq := hM.2 (J.image σ.symm) ((hId J).mp hJ)
          (hpre ▸ Finset.image_subset_image hJsub)
        ext y; constructor
        · exact fun hy => hJsub hy
        · intro hy
          have : σ.symm y ∈ J.image σ.symm :=
            by rw [heq, ← hpre]; exact Finset.mem_image_of_mem _ hy
          rcases Finset.mem_image.mp this with ⟨w, hw, hwy⟩
          rwa [σ.symm.injective hwy] at hw
      have hmem : op' ∈ Big := Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr2, hrn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, hno', hM'⟩⟩
      exact ⟨op', hmem, ⟨ha', hno'⟩, Quot.sound (iso_symm hiso)⟩
    let pick : Qn → {op // op ∈ Big} := fun q => ⟨(hsurj q).choose, (hsurj q).choose_spec.1⟩
    have hinj : Function.Injective pick := fun q₁ q₂ heq => by
      have h1 := (hsurj q₁).choose_spec.2
      have h2 := (hsurj q₂).choose_spec.2
      have hop : (hsurj q₁).choose = (hsurj q₂).choose := congr_arg Subtype.val heq
      rw [← h1.2, ← h2.2]; exact congr_arg (Quot.mk _) (Subtype.ext hop)
    calc classesNoZero n = Nat.card Qn := rfl
      _ ≤ Nat.card {op // op ∈ Big} := Nat.card_le_card_of_injective pick hinj
      _ = Big.card := by simp
      _ ≤ ∑ r ∈ Finset.Icc 2 n, (canonSet r).card := Finset.card_biUnion_le
  -- Step 2: Bound `(canonSet r).card` for each `r ∈ Icc 2 n`!
  refine hstep1.trans (Finset.sum_le_sum fun r hr => ?_)
  rcases Finset.mem_Icc.mp hr with ⟨hr2, hrn⟩
  set m := n - r
  set M := tailSet r
  have hM_iff : ∀ x : Fin n, x ∈ M ↔ m ≤ x.1 := fun x => by
    simp [M, tailSet, m]
  let toM : Fin r → Fin n := fun i => ⟨m + i.1, by omega⟩
  let fromM : ∀ x : Fin n, m ≤ x.1 → Fin r := fun x hx => ⟨x.1 - m, by omega⟩
  -- Map `op ∈ canonSet r` to `(EL_r, ER_r, mulM, act, quotOp)`:
  --   `EL_r, ER_r : Finset (Fin r)` (`≤ 2^r * 2^r = 4^r`)
  --   `mulM ∈ filter IsSimpleSemigroup` (`simpleCount r`)
  --   `quotOp ∈ allSemigroups (m + 1)` (`(allSemigroups (m + 1)).card`)
  --   and in each fiber `|EL_r| + |ER_r| ≤ r + 1`, record `actL : Fin m × EL_r → Fin r` and
  --   `actR : ER_r × Fin m → Fin r` (`≤ r ^ ((r + 1) * m)`)!
  let restrictM : (Fin n → Fin n → Fin n) → (Fin r → Fin r → Fin r) := fun op i j =>
    if h : m ≤ (op (toM i) (toM j)).1 then fromM _ h else ⟨0, by omega⟩
  let toQ : Fin n → Fin (m + 1) := fun x => if hx : x.1 < m then ⟨x.1, by omega⟩ else ⟨m, by omega⟩
  let fromQ : Fin (m + 1) → Fin n := fun u =>
    if hu : u.1 < m then ⟨u.1, by omega⟩ else ⟨m, by omega⟩
  let reesQ : (Fin n → Fin n → Fin n) → (Fin (m + 1) → Fin (m + 1) → Fin (m + 1)) := fun op u v =>
    if u.1 < m ∧ v.1 < m then toQ (op (fromQ u) (fromQ v)) else ⟨m, by omega⟩
  have hmn : m + r = n := by dsimp [m]; omega
  have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
  have hM_card : M.card = r := by
    have heq : M = Finset.univ.map ⟨toM, fun a b h => Fin.ext (by
        have := congr_arg Fin.val h; change m + a.1 = m + b.1 at this; omega)⟩ := by
      ext x; simp only [hM_iff, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun hx => ⟨⟨x.1 - m, by have := x.2; omega⟩,
          Fin.ext (by change m + (x.1 - m) = x.1; omega)⟩,
        by rintro ⟨i, rfl⟩; change m ≤ m + i.1; omega⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsimple : ∀ op ∈ canonSet r, IsSimpleSemigroup (restrictM op) := by
    intro op hop
    rcases Finset.mem_filter.mp hop with ⟨hopA, _, hMmin⟩
    have ha : Assoc op := (Finset.mem_filter.mp hopA).2
    have hcl : ∀ i : Fin r, ∀ a : Fin n, m ≤ (op a (toM i)).1 ∧ m ≤ (op (toM i) a).1 :=
      fun i a => by
      have hi : toM i ∈ M := (hM_iff _).mpr (by dsimp [toM]; omega)
      obtain ⟨h1, h2⟩ := hMmin.1.2 (toM i) hi a
      exact ⟨(hM_iff _).mp h1, (hM_iff _).mp h2⟩
    have hval : ∀ i j : Fin r, toM (restrictM op i j) = op (toM i) (toM j) := fun i j => by
      have hm : m ≤ (op (toM i) (toM j)).1 := (hcl i (toM j)).2
      simp only [restrictM, dif_pos hm]
      exact Fin.ext (by change m + ((op (toM i) (toM j)).1 - m) = (op (toM i) (toM j)).1; omega)
    refine ⟨fun i j k => by
      apply Fin.ext
      have h1 := congr_arg Fin.val (hval (restrictM op i j) k)
      have h2 := congr_arg Fin.val (hval i (restrictM op j k))
      rw [hval i j] at h1; rw [hval j k] at h2
      have h3 := congr_arg Fin.val (ha (toM i) (toM j) (toM k))
      dsimp [toM] at h1 h2 h3; omega, fun J hJ => ?_⟩
    -- `J' = J.image toM` is a two-sided ideal of `op`! Wait: `J` is an ideal of `M`, so
    -- `M * J' * M ⊆ J'` is a two-sided ideal of `op`!
    rcases hJ.1 with ⟨j₀, hj₀⟩
    let J' := J.image toM
    let K := (M ×ˢ M).image fun p => op (op p.1 (toM j₀)) p.2
    have hK_eq : K = M := minIdeal_sandwich ha hMmin (by rw [hM_card]; exact hr2) (toM j₀)
      ((hM_iff _).mpr (by change m ≤ m + j₀.1; omega))
    have hKJ : K ⊆ J' := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, huv, rfl⟩
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      let iu : Fin r := fromM u ((hM_iff u).mp hu)
      let iv : Fin r := fromM v ((hM_iff v).mp hv)
      have hu' : toM iu = u := Fin.ext (by
        have := (hM_iff u).mp hu; dsimp [toM, iu, fromM]; omega)
      have hv' : toM iv = v := Fin.ext (by
        have := (hM_iff v).mp hv; dsimp [toM, iv, fromM]; omega)
      have hmem : restrictM op (restrictM op iu j₀) iv ∈ J :=
        (hJ.2 _ (hJ.2 j₀ hj₀ iu).1 iv).2
      refine Finset.mem_image.mpr ⟨_, hmem, ?_⟩
      rw [hval, hval, hu', hv']
    ext i; simp only [Finset.mem_univ, iff_true]
    have : toM i ∈ J' := hKJ (hK_eq.symm ▸ (hM_iff _).mpr (by dsimp [toM]; omega))
    rcases Finset.mem_image.mp this with ⟨j, hj, hji⟩
    have : j = i := Fin.ext (by
      have := congr_arg Fin.val hji; change m + j.1 = m + i.1 at this; omega)
    rwa [this] at hj
  have hrees : ∀ op ∈ canonSet r, reesQ op ∈ allSemigroups (m + 1) := fun op hop => by
    rcases Finset.mem_filter.mp hop with ⟨hopA, _, hMmin⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact reesQ_is_assoc m (Finset.mem_filter.mp hopA).2
      (lt_of_lt_of_le (by norm_num) hn) (by omega)
      (fun x y hx => by have := (hM_iff _).mp (hMmin.1.2 x ((hM_iff x).mpr hx) y).2; omega)
      (fun x y hy => by have := (hM_iff _).mp (hMmin.1.2 y ((hM_iff y).mpr hy) x).1; omega)
      toQ fromQ (fun _ => rfl) (fun u hu => dif_pos hu)
  have hact : ∀ op ∈ canonSet r, ∃ EL ER : Finset (Fin r),
      EL.card + ER.card ≤ r + 1 ∧
      (∀ i : Fin r, ∃ e ∈ EL, op (toM e) (toM i) = toM i) ∧
      (∀ i : Fin r, ∃ f ∈ ER, op (toM i) (toM f) = toM i) := by
    intro op hop
    rcases Finset.mem_filter.mp hop with ⟨hopA, _, hMmin⟩
    have ha : Assoc op := (Finset.mem_filter.mp hopA).2
    obtain ⟨EL', ER', hELM, hERM, hsum, hl, _, hr'⟩ :=
      action_compression ha hMmin (by rw [hM_card]; exact hr2)
    let pull : Finset (Fin n) → Finset (Fin r) := fun T =>
      Finset.univ.filter fun i => toM i ∈ T
    have hpull_card : ∀ T, T ⊆ M → (pull T).card ≤ T.card := fun T hTM => by
      have : (pull T).image toM ⊆ T := fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
      have hinj : Set.InjOn toM (pull T : Set (Fin r)) := fun a _ b _ h =>
        Fin.ext (by have := congr_arg Fin.val h; change m + a.1 = m + b.1 at this; omega)
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card this
    refine ⟨pull EL', pull ER', by
      have c1 := hpull_card EL' hELM; have c2 := hpull_card ER' hERM; linarith,
      fun i => ?_, fun i => ?_⟩
    · obtain ⟨e, he, hid⟩ := hl (toM i) ((hM_iff _).mpr (by dsimp [toM]; omega))
      have hem : m ≤ e.1 := (hM_iff e).mp (hELM he)
      refine ⟨fromM e hem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · convert he; exact Fin.ext (by dsimp [toM, fromM]; omega)
      · convert hid using 2; exact Fin.ext (by dsimp [toM, fromM]; omega)
    · obtain ⟨f, hf, hid⟩ := hr' (toM i) ((hM_iff _).mpr (by dsimp [toM]; omega))
      have hfm : m ≤ f.1 := (hM_iff f).mp (hERM hf)
      refine ⟨fromM f hfm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · convert hf; exact Fin.ext (by dsimp [toM, fromM]; omega)
      · convert hid using 2; exact Fin.ext (by dsimp [toM, fromM]; omega)
  let ELof : (Fin n → Fin n → Fin n) → Finset (Fin r) := fun op =>
    if h : op ∈ canonSet r then (hact op h).choose else ∅
  let ERof : (Fin n → Fin n → Fin n) → Finset (Fin r) := fun op =>
    if h : op ∈ canonSet r then (hact op h).choose_spec.choose else ∅
  let outerKey := fun op => (ELof op, ERof op, restrictM op, reesQ op)
  rw [show 4 ^ r * simpleCount r * r ^ ((r + 1) * m) * (allSemigroups (m + 1)).card =
    (4 ^ r * simpleCount r * (allSemigroups (m + 1)).card) * r ^ ((r + 1) * m) by ring]
  refine card_le_mul_of_key (canonSet r) outerKey
    (4 ^ r * simpleCount r * (allSemigroups (m + 1)).card) (r ^ ((r + 1) * m)) ?_ ?_
  · let Ssim := (Finset.univ : Finset (Fin r → Fin r → Fin r)).filter IsSimpleSemigroup
    have hsub : (canonSet r).image outerKey ⊆
        (Finset.univ : Finset (Finset (Fin r))) ×ˢ
        ((Finset.univ : Finset (Finset (Fin r))) ×ˢ (Ssim ×ˢ allSemigroups (m + 1))) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨op, hop, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsimple op hop⟩,
          hrees op hop⟩⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have h4 : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; norm_num
    change 2 ^ r * (2 ^ r * (simpleCount r * (allSemigroups (m + 1)).card)) ≤
      4 ^ r * simpleCount r * (allSemigroups (m + 1)).card
    rw [← h4]; exact le_of_eq (by ring)
  · intro op₀ hop₀
    set EL₀ := ELof op₀
    set ER₀ := ERof op₀
    have hsum₀ : EL₀.card + ER₀.card ≤ r + 1 := by
      have hs := (hact op₀ hop₀).choose_spec.choose_spec.1
      have h1 : EL₀ = (hact op₀ hop₀).choose := by simp only [EL₀, ELof, dif_pos hop₀]
      have h2 : ER₀ = (hact op₀ hop₀).choose_spec.choose := by simp only [ER₀, ERof, dif_pos hop₀]
      rwa [h1, h2]
    let z0 : Fin r := ⟨0, by omega⟩
    let actKey : (Fin n → Fin n → Fin n) →
        ((Fin m × {e // e ∈ EL₀}) ⊕ ({f // f ∈ ER₀} × Fin m) → Fin r) := fun op s =>
      match s with
      | Sum.inl (x, e) =>
        let w := op ⟨x.1, by omega⟩ (toM e.1)
        if hw : m ≤ w.1 then fromM w hw else z0
      | Sum.inr (f, x) =>
        let w := op (toM f.1) ⟨x.1, by omega⟩
        if hw : m ≤ w.1 then fromM w hw else z0
    set Fib := (canonSet r).filter fun op => outerKey op = outerKey op₀
    have hinj : Set.InjOn actKey Fib := by
      intro a ha b hb hact_eq
      rcases Finset.mem_filter.mp ha with ⟨haC, haK⟩
      rcases Finset.mem_filter.mp hb with ⟨hbC, hbK⟩
      have hK : outerKey a = outerKey b := haK.trans hbK.symm
      simp only [outerKey, Prod.mk.injEq] at hK haK
      rcases hK with ⟨_, _, hres, hq⟩
      have ha_assoc : Assoc a := (Finset.mem_filter.mp (Finset.mem_filter.mp haC).1).2
      have hb_assoc : Assoc b := (Finset.mem_filter.mp (Finset.mem_filter.mp hbC).1).2
      have haM : IsMinIdeal a M := (Finset.mem_filter.mp haC).2.2
      have hbM : IsMinIdeal b M := (Finset.mem_filter.mp hbC).2.2
      have htoM_from : ∀ w : Fin n, (hw : m ≤ w.1) → toM (fromM w hw) = w := fun w hw =>
        Fin.ext (by dsimp [toM, fromM]; omega)
      have hMM : ∀ x y : Fin n, m ≤ x.1 → m ≤ y.1 → a x y = b x y := fun x y hx hy => by
        have h1 := congr_fun (congr_fun hres (fromM x hx)) (fromM y hy)
        rw [← htoM_from x hx, ← htoM_from y hy]
        have hma : m ≤ (a (toM (fromM x hx)) (toM (fromM y hy))).1 :=
          (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) _).1
        have hmb : m ≤ (b (toM (fromM x hx)) (toM (fromM y hy))).1 :=
          (hM_iff _).mp (hbM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) _).1
        simp only [restrictM, dif_pos hma, dif_pos hmb] at h1
        rw [← htoM_from _ hma, h1, htoM_from _ hmb]
      have ha_sp := (hact a haC).choose_spec.choose_spec
      have hELa : (hact a haC).choose = EL₀ := by
        have t := haK.1; dsimp only [ELof] at t; rwa [dif_pos haC] at t
      have hERa : (hact a haC).choose_spec.choose = ER₀ := by
        have t := haK.2.1; dsimp only [ERof] at t; rwa [dif_pos haC] at t
      have hb_sp := (hact b hbC).choose_spec.choose_spec
      have hELb : (hact b hbC).choose = EL₀ := by
        have := (Finset.mem_filter.mp hb).2; simp only [outerKey, Prod.mk.injEq] at this
        have t1 := this.1; dsimp only [ELof] at t1; rwa [dif_pos hbC] at t1
      have hERb : (hact b hbC).choose_spec.choose = ER₀ := by
        have := (Finset.mem_filter.mp hb).2; simp only [outerKey, Prod.mk.injEq] at this
        have t1 := this.2.1; dsimp only [ERof] at t1; rwa [dif_pos hbC] at t1
      have hXM : ∀ x y : Fin n, x.1 < m → m ≤ y.1 → a x y = b x y := fun x y hx hy => by
        let iy := fromM y hy
        obtain ⟨e, he, haid⟩ := ha_sp.2.1 iy
        have he₀ : e ∈ EL₀ := hELa ▸ he
        have hbid : b (toM e) (toM iy) = toM iy := by
          rw [← hMM _ _ (by dsimp [toM]; omega) (by dsimp [toM]; omega), haid]
        have hxe : a x (toM e) = b x (toM e) := by
          have hc := congr_fun hact_eq (Sum.inl (⟨x.1, hx⟩, ⟨e, he₀⟩))
          have hma : m ≤ (a x (toM e)).1 :=
            (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) x).1
          have hmb : m ≤ (b x (toM e)).1 :=
            (hM_iff _).mp (hbM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) x).1
          simp only [actKey, Fin.eta, dif_pos hma, dif_pos hmb] at hc
          rw [← htoM_from _ hma, hc, htoM_from _ hmb]
        have hma : m ≤ (a x (toM e)).1 :=
          (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) x).1
        rw [← htoM_from y hy]
        calc a x (toM iy) = a x (a (toM e) (toM iy)) := by rw [haid]
          _ = a (a x (toM e)) (toM iy) := (ha_assoc _ _ _).symm
          _ = b (a x (toM e)) (toM iy) := hMM _ _ hma (by dsimp [toM]; omega)
          _ = b (b x (toM e)) (toM iy) := by rw [hxe]
          _ = b x (b (toM e) (toM iy)) := hb_assoc _ _ _
          _ = b x (toM iy) := by rw [hbid]
      have hMX : ∀ x y : Fin n, m ≤ x.1 → y.1 < m → a x y = b x y := fun x y hx hy => by
        let ix := fromM x hx
        obtain ⟨f, hf, haid⟩ := ha_sp.2.2 ix
        have hf₀ : f ∈ ER₀ := hERa ▸ hf
        have hbid : b (toM ix) (toM f) = toM ix := by
          rw [← hMM _ _ (by dsimp [toM]; omega) (by dsimp [toM]; omega), haid]
        have hfy : a (toM f) y = b (toM f) y := by
          have hc := congr_fun hact_eq (Sum.inr (⟨f, hf₀⟩, ⟨y.1, hy⟩))
          have hma : m ≤ (a (toM f) y).1 :=
            (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) y).2
          have hmb : m ≤ (b (toM f) y).1 :=
            (hM_iff _).mp (hbM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) y).2
          simp only [actKey, Fin.eta, dif_pos hma, dif_pos hmb] at hc
          rw [← htoM_from _ hma, hc, htoM_from _ hmb]
        have hma : m ≤ (a (toM f) y).1 :=
          (hM_iff _).mp (haM.1.2 _ ((hM_iff _).mpr (by dsimp [toM]; omega)) y).2
        rw [← htoM_from x hx]
        calc a (toM ix) y = a (a (toM ix) (toM f)) y := by rw [haid]
          _ = a (toM ix) (a (toM f) y) := ha_assoc _ _ _
          _ = b (toM ix) (a (toM f) y) := hMM _ _ (by dsimp [toM]; omega) hma
          _ = b (toM ix) (b (toM f) y) := by rw [hfy]
          _ = b (b (toM ix) (toM f)) y := (hb_assoc _ _ _).symm
          _ = b (toM ix) y := by rw [hbid]
      -- Finally, for `x.1 < m, y.1 < m`: if `a x y < m`, `reesQ` determines it directly; if
      -- `m ≤ (a x y).1` (hence `m ≤ (b x y).1`), apply Suschkewitsch action uniqueness via `EL₀`!!
      funext x y
      by_cases hx : x.1 < m
      · by_cases hy : y.1 < m
        · have hqxy := congr_fun (congr_fun hq ⟨x.1, by omega⟩) ⟨y.1, by omega⟩
          simp only [reesQ, if_pos (And.intro hx hy), fromQ, dif_pos hx, dif_pos hy,
            Fin.eta] at hqxy
          by_cases haxy : (a x y).1 < m
          · by_cases hbxy : (b x y).1 < m
            · simp only [toQ, dif_pos haxy, dif_pos hbxy, Fin.mk.injEq] at hqxy
              exact Fin.ext hqxy
            · simp only [toQ, dif_pos haxy, dif_neg hbxy, Fin.mk.injEq] at hqxy; omega
          · by_cases hbxy : (b x y).1 < m
            · simp only [toQ, dif_neg haxy, dif_pos hbxy, Fin.mk.injEq] at hqxy; omega
            · -- Both `a x y ∈ M` and `b x y ∈ M`! By `minRight_structure` & `hELa`:
              -- pick `e ∈ EL₀` with `a (toM e) (a x y) = a x y`, wait: we need `a x y = b x y`
              -- using `a (a x y) z = a x (a y z) = b x (b y z) = b (b x y) z` for ALL `z ∈ M`!
              -- And `a z (a x y) = b z (b x y)` for ALL `z ∈ M`!
              -- Suschkewitsch 3-line uniqueness: in `M`, pick `f ∈ M` with `b (b x y) f = b x y`
              -- and `e ∈ M` with `a e (a x y) = a x y`? Careful: `b (a x y) f = a (a x y) f =
              -- b (b x y) f = b x y`, so `b x y ∈ minRight b M (a x y)`, AND `a e (b x y) =
              -- a e (a x y) = a x y`! Pick right identity `f₁` of `a x y` in `b`: `a x y =
              -- b (a x y) f₁ = a (a x y) f₁ = b (b x y) f₁`! Since `b x y` and `a x y` lie in the
              -- SAME minimal left ideal of `b` (as `b u (a x y) = a u (a x y) = b u (b x y)`, so
              -- `b x y ∈ minLeft b M (b x y) = minLeft b M (a x y)`!), `f₁` is ALSO a right
              -- identity for `b x y`, hence `b (b x y) f₁ = b x y = a x y`!! **5 LINES!!**
              have hma : m ≤ (a x y).1 := by omega
              have hmb : m ≤ (b x y).1 := by omega
              have hR_eq : ∀ z ∈ M, b (a x y) z = b (b x y) z := fun z hz => by
                have hmz : m ≤ z.1 := (hM_iff z).mp hz
                have hmyz : m ≤ (a y z).1 := (hM_iff _).mp (haM.1.2 z hz y).1
                rw [← hMM _ _ hma hmz, ha_assoc, hXM y z hy hmz,
                  hXM x (b y z) hx (by rwa [← hXM y z hy hmz]), ← hb_assoc]
              have hL_eq : ∀ z ∈ M, b z (a x y) = b z (b x y) := fun z hz => by
                have hmz : m ≤ z.1 := (hM_iff z).mp hz
                have hmzx : m ≤ (a z x).1 := (hM_iff _).mp (haM.1.2 z hz x).2
                rw [← hMM _ _ hmz hma, ← ha_assoc, hMX z x hmz hx,
                  hMX (b z x) y (by rwa [← hMX z x hmz hx]) hy, hb_assoc]
              exact minIdeal_elem_eq_of_mul_eq hb_assoc hbM (by rw [hM_card]; exact hr2)
                ((hM_iff _).mpr hma) ((hM_iff _).mpr hmb) hR_eq hL_eq
        · exact hXM x y hx (by omega)
      · by_cases hy : y.1 < m
        · exact hMX x y (by omega) hy
        · exact hMM x y (by omega) (by omega)
    calc Fib.card = (Fib.image actKey).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ((Fin m × {e // e ∈ EL₀}) ⊕ ({f // f ∈ ER₀} × Fin m) → Fin r) :=
          Finset.card_le_univ _
      _ = r ^ ((EL₀.card + ER₀.card) * m) := by
          simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_coe]
          ring_nf
      _ ≤ r ^ ((r + 1) * m) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m hsum₀)

end ReesMinimalIdeal

/-! ### Section 6: Asymptotic assembly — almost all finite semigroups have a zero -/

section MainTheorem

/-- Lower bound on `classesWithZero n`: every map `f : Ico m n × Ico m n → Fin m` (`1 ≤ m < n`)
extends by zero `0 : Fin n` to a `3`-nilpotent semigroup on `Fin n` (with zero `0`), giving
`m ^ ((n - m) ^ 2)` distinct labelled semigroups with zero; since each isomorphism class has at most
`n!` labelled representatives, `F₀(n) ≤ classesWithZero n * n!`. -/
lemma F0_le_classesWithZero_mul_factorial {n : ℕ} (hn : 2 ≤ n) :
    F0 n ≤ classesWithZero n * n.factorial := by
  classical
  set Sz := (Finset.univ : Finset (Fin n → Fin n → Fin n)).filter fun op => Assoc op ∧ HasZero op
  -- Step 1: `F0 n ≤ Sz.card`.
  have hF0_Sz : F0 n ≤ Sz.card := by
    refine Finset.sup_le fun m hm => ?_
    rcases Finset.mem_Ico.mp hm with ⟨hm1, hmn⟩
    let z0 : Fin n := ⟨0, by omega⟩
    let mkOp : (Fin (n - m) → Fin (n - m) → Fin m) → (Fin n → Fin n → Fin n) := fun f a b =>
      if ha : m ≤ a.1 then
        if hb : m ≤ b.1 then ⟨(f ⟨a.1 - m, by omega⟩ ⟨b.1 - m, by omega⟩).1, by omega⟩
        else z0
      else z0
    have hmem : ∀ f, mkOp f ∈ Sz := fun f => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, z0, fun a => ?_⟩
      · intro a b c
        have hlt : ∀ x y, (mkOp f x y).1 < m := fun x y => by
          dsimp [mkOp]; split_ifs with h1 h2
          · exact (f _ _).2
          · exact hm1
          · exact hm1
        have hl : mkOp f (mkOp f a b) c = z0 := dif_neg (not_le.mpr (hlt a b))
        have hr : mkOp f a (mkOp f b c) = z0 := by
          have hnot : ¬ m ≤ (mkOp f b c).1 := not_le.mpr (hlt b c)
          by_cases ha' : m ≤ a.1
          · change (if _ : m ≤ a.1 then if _ : m ≤ (mkOp f b c).1 then _ else z0 else z0) = z0
            rw [dif_pos ha', dif_neg hnot]
          · exact dif_neg ha'
        exact hl.trans hr.symm
      · have h0 : ¬ m ≤ z0.1 := by dsimp [z0]; omega
        refine ⟨?_, by dsimp [mkOp]; rw [dif_neg h0]⟩
        by_cases ha' : m ≤ a.1
        · change (if _ : m ≤ a.1 then if _ : m ≤ z0.1 then _ else z0 else z0) = z0
          rw [dif_pos ha', dif_neg h0]
        · exact dif_neg ha'
    have hinj : Function.Injective mkOp := fun f₁ f₂ heq => by
      funext i j
      have h := congr_fun (congr_fun heq ⟨m + i.1, by omega⟩) ⟨m + j.1, by omega⟩
      have hi : m ≤ m + i.1 := by omega
      have hj : m ≤ m + j.1 := by omega
      simp only [mkOp, dif_pos hi, dif_pos hj, Fin.mk.injEq] at h
      exact Fin.ext (by simpa [Nat.add_sub_cancel_left] using h)
    calc m ^ ((n - m) ^ 2)
        = (Finset.univ : Finset (Fin (n - m) → Fin (n - m) → Fin m)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, ← pow_mul, ← sq]
      _ = (Finset.univ.image mkOp).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Sz.card := Finset.card_le_card fun op hop => by
            rcases Finset.mem_image.mp hop with ⟨f, _, rfl⟩; exact hmem f
  -- Step 2: `Sz.card ≤ classesWithZero n * n!` (each isomorphism orbit has size `≤ |Perm (Fin
  -- n)|`).
  let Qz := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} => Iso s.1 t.1
  let _ : Fintype Qz := Fintype.ofSurjective (Quot.mk _) Quot.mk_surjective
  let qOf : (Fin n → Fin n → Fin n) → Option Qz := fun op =>
    if h : Assoc op ∧ HasZero op then some (Quot.mk _ ⟨op, h⟩) else none
  have hSz_le : Sz.card ≤ classesWithZero n * n.factorial := by
    refine card_le_mul_of_key Sz qOf (classesWithZero n) n.factorial ?_ ?_
    · have hsub : Sz.image qOf ⊆ Finset.univ.image some := fun o ho => by
        rcases Finset.mem_image.mp ho with ⟨op, hop, rfl⟩
        dsimp only [qOf]; rw [dif_pos (Finset.mem_filter.mp hop).2]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      calc (Sz.image qOf).card ≤ (Finset.univ.image (some : Qz → Option Qz)).card :=
            Finset.card_le_card hsub
        _ = (Finset.univ : Finset Qz).card :=
            Finset.card_image_of_injective _ (Option.some_injective Qz)
        _ = classesWithZero n := by
            rw [Finset.card_univ]; exact (Nat.card_eq_fintype_card (α := Qz)).symm
    · intro op₀ hop₀
      have h₀ : Assoc op₀ ∧ HasZero op₀ := (Finset.mem_filter.mp hop₀).2
      let act : Equiv.Perm (Fin n) → (Fin n → Fin n → Fin n) := fun σ a b =>
        σ (op₀ (σ.symm a) (σ.symm b))
      have hsub : (Sz.filter fun op => qOf op = qOf op₀) ⊆ Finset.univ.image act := by
        intro op hop
        rcases Finset.mem_filter.mp hop with ⟨hopS, hq⟩
        have h1 : Assoc op ∧ HasZero op := (Finset.mem_filter.mp hopS).2
        simp only [qOf, dif_pos h1, dif_pos h₀, Option.some.injEq] at hq
        -- Equivalence relation generated by `Iso` IS `Iso`!
        have hiso : Iso op₀ op := by
          have heqv : Equivalence
              (fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} => Iso s.1 t.1) :=
            ⟨fun s => iso_refl s.1, fun h => iso_symm h, fun h1 h2 => iso_trans h1 h2⟩
          exact iso_symm (Quotient.exact (s := ⟨_, heqv⟩) hq)
        rcases hiso with ⟨σ, hσ⟩
        refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
        funext a b; simp [act, hσ]
      calc (Sz.filter fun op => qOf op = qOf op₀).card
          ≤ (Finset.univ.image act).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_image_le
        _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact hF0_Sz.trans hSz_le

lemma classesWithZero_pos {n : ℕ} (hn : 2 ≤ n) : 0 < classesWithZero n := by
  have := F0_le_classesWithZero_mul_factorial hn
  have hpos := F0_pos hn
  rcases Nat.eq_zero_or_pos (classesWithZero n) with h0 | hp
  · rw [h0, zero_mul] at this; omega
  · exact hp

/-- Shift inequality `log(F₀(n - s)) - log(F₀(n))` for `1 ≤ s ≤ n / 2` and large `n`: the maximizer
`m*` of `F₀(n - s)` lies in `[0.45 (n - s) / log(n - s), 0.55 (n - s) / log(n - s)]`, hence
`m* ≥ n / (5 log n)` and `m* ≤ n / log n`, and comparing with `m* ^ ((n - m*) ^ 2) ≤ F₀(n)` yields
`log(F₀(n - s)) - log(F₀(n)) ≤ -s * (2 * n - s - 2 * n / log n) * log(n / (5 log n))`. -/
lemma eventually_log_F0_shift : ∀ᶠ n : ℕ in atTop,
    let L := Real.log (n : ℝ)
    ∀ s : ℕ, 1 ≤ s → s ≤ n / 2 →
      Real.log (F0 (n - s) : ℝ) - Real.log (F0 n : ℝ) ≤
        -(s : ℝ) * (2 * (n : ℝ) - (s : ℝ) - 2 * (n : ℝ) / L) * (L - Real.log (5 * L)) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp eventually_phi_gaps
  filter_upwards [Filter.eventually_ge_atTop (max (2 * N₀ + 10) 1000),
    tendsto_log_nat.eventually_gt_atTop 1000] with n hn hL
  dsimp only at hL ⊢
  set L := Real.log (n : ℝ)
  have hLpos : 0 < L := by linarith
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  intro s hs1 hs2
  set N' := n - s
  have hN'ge : N₀ ≤ N' := by omega
  have hN'2 : 2 ≤ N' := by omega
  obtain ⟨m, hmI, hsup⟩ := Finset.exists_mem_eq_sup (Finset.Ico 1 N')
    (Finset.nonempty_Ico.mpr (by omega)) (fun k => k ^ ((N' - k) ^ 2))
  rcases Finset.mem_Ico.mp hmI with ⟨hm1, hmN'⟩
  have hlogF' : Real.log (F0 N' : ℝ) = phi N' m := by
    change Real.log (((Finset.Ico 1 N').sup _ : ℕ) : ℝ) = _
    rw [hsup]; simp [phi, Real.log_pow]
  rcases hN₀ N' hN'ge with ⟨hlo, _, hhi, _⟩
  set L' := Real.log (N' : ℝ)
  have hN'pos : (0 : ℝ) < (N' : ℝ) := by positivity
  have hL'le : L' ≤ L := Real.log_le_log hN'pos (by exact_mod_cast (show N' ≤ n by omega))
  have hL'pos : 0 < L' := Real.log_pos (by exact_mod_cast (show 1 < N' by omega))
  have hm_ge' : 9 / 20 * (N' : ℝ) / L' ≤ (m : ℝ) := by
    by_contra hlt; push Not at hlt
    have h0 := hlo m hm1 hlt
    have hp : 0 < (N' : ℝ) ^ 2 := sq_pos_of_pos hN'pos
    rw [hlogF', sub_self] at h0; linarith only [h0, hp]
  have hm_le' : (m : ℝ) ≤ 11 / 20 * (N' : ℝ) / L' := by
    by_contra hgt; push Not at hgt
    have h0 := hhi m hgt hmN'
    have hp : 0 < (N' : ℝ) ^ 2 := sq_pos_of_pos hN'pos
    rw [hlogF', sub_self] at h0; linarith only [h0, hp]
  have hN'half : (n : ℝ) / 2 ≤ (N' : ℝ) := by
    have : n ≤ 2 * N' := by omega
    have : (n : ℝ) ≤ 2 * (N' : ℝ) := by exact_mod_cast this
    linarith
  have hm_ge : (n : ℝ) / (5 * L) ≤ (m : ℝ) := by
    calc (n : ℝ) / (5 * L) ≤ 9 / 20 * ((n : ℝ) / 2) / L := by
          rw [div_le_div_iff₀ (by positivity) hLpos]
          have hnl : 0 ≤ (n : ℝ) * L := mul_nonneg hn_pos.le hLpos.le
          linarith only [hnl,
            show (n : ℝ) * L = 1 * ((n : ℝ) * L) by ring,
            show 9 / 20 * ((n : ℝ) / 2) * (5 * L) = 9 / 8 * ((n : ℝ) * L) by ring]
      _ ≤ 9 / 20 * (N' : ℝ) / L := by
          refine div_le_div_of_nonneg_right (by linarith) hLpos.le
      _ ≤ 9 / 20 * (N' : ℝ) / L' :=
          div_le_div_of_nonneg_left (by positivity) hL'pos hL'le
      _ ≤ (m : ℝ) := hm_ge'
  have hm_le : (m : ℝ) ≤ (n : ℝ) / L := by
    have hL'ge : 9 / 10 * L ≤ L' := by
      have := Real.log_le_log (by positivity) hN'half
      rw [Real.log_div hn_pos.ne' (by norm_num)] at this
      linarith [Real.log_two_lt_d9]
    have hN'n : (N' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N' ≤ n by omega)
    calc (m : ℝ) ≤ 11 / 20 * (N' : ℝ) / L' := hm_le'
      _ ≤ 11 / 20 * (n : ℝ) / (9 / 10 * L) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hL'ge
      _ ≤ (n : ℝ) / L := by
          rw [div_le_div_iff₀ (by positivity) hLpos]
          have hnl : 0 ≤ (n : ℝ) * L := mul_nonneg hn_pos.le hLpos.le
          linarith only [hnl,
            show 11 / 20 * (n : ℝ) * L = 11 / 20 * ((n : ℝ) * L) by ring,
            show (n : ℝ) * (9 / 10 * L) = 9 / 10 * ((n : ℝ) * L) by ring]
  have hlogm_ge : L - Real.log (5 * L) ≤ Real.log (m : ℝ) := by
    rw [← Real.log_div hn_pos.ne' (by positivity)]
    exact Real.log_le_log (by positivity) hm_ge
  have hlogF_ge : phi n m ≤ Real.log (F0 n : ℝ) := phi_le_log_F0 hm1 (by omega)
  have hdiff_phi : phi N' m - phi n m =
      -(s : ℝ) * (2 * (n : ℝ) - (s : ℝ) - 2 * (m : ℝ)) * Real.log (m : ℝ) := by
    dsimp [phi]
    rw [Nat.cast_sub hmN'.le, Nat.cast_sub (show m ≤ n by omega),
      show (N' : ℝ) = (n : ℝ) - (s : ℝ) by exact Nat.cast_sub (by omega)]
    ring
  have hfac_nn : 0 ≤ 2 * (n : ℝ) - (s : ℝ) - 2 * (m : ℝ) := by
    have hs_r : (s : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * s ≤ n by omega)
      linarith
    have hm_r : (m : ℝ) ≤ (n : ℝ) / 10 :=
      hm_le.trans (by
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hL]) hn_pos.le)
    linarith only [hs_r, hm_r, hn_pos]
  have hprod : (s : ℝ) * (2 * (n : ℝ) - (s : ℝ) - 2 * (n : ℝ) / L) * (L - Real.log (5 * L)) ≤
      (s : ℝ) * (2 * (n : ℝ) - (s : ℝ) - 2 * (m : ℝ)) * Real.log (m : ℝ) := by
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg (α := ℝ) s
    have hfac2 : 2 * (n : ℝ) - (s : ℝ) - 2 * (n : ℝ) / L ≤
        2 * (n : ℝ) - (s : ℝ) - 2 * (m : ℝ) := by
      rw [mul_div_assoc]; linarith only [hm_le]
    rcases le_or_gt (L - Real.log (5 * L)) 0 with hneg | hpos
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos ?_ hneg)
        (mul_nonneg (mul_nonneg hs_nn hfac_nn) (Real.log_nonneg (by exact_mod_cast hm1)))
      refine mul_nonneg hs_nn ?_
      have hs_r : (s : ℝ) ≤ (n : ℝ) / 2 := by
        have h2s : (2 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * s ≤ n by omega)
        linarith only [h2s]
      have h2L : 2 * (n : ℝ) / L ≤ (n : ℝ) / 2 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        linarith only [mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ L by linarith only [hL]) hn_pos.le]
      linarith only [hs_r, h2L, hn_pos]
    · refine mul_le_mul (mul_le_mul_of_nonneg_left hfac2 hs_nn) hlogm_ge hpos.le
        (mul_nonneg hs_nn hfac_nn)
  linarith

/-- Super-exponential decay of the fraction of zero-free isomorphism classes: for all sufficiently
large `n`, `classesNoZero n / classesWithZero n ≤ n ^ (-n / 2)`. -/
theorem eventually_classesNoZero_div_le : ∀ᶠ n : ℕ in atTop,
    (classesNoZero n : ℝ) / (classesWithZero n : ℝ) ≤ Real.exp (-(1 / 2) * (n : ℝ) *
      Real.log n) := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp labelled_semigroups_upper
  filter_upwards [Filter.eventually_ge_atTop (max (2 * N₁ + 20) 10000),
    eventually_log_F0_ge, eventually_log_F0_shift,
    tendsto_log_nat.eventually_gt_atTop 10000,
    tendsto_log_two_log_div_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))]
    with n hn hF0_ge hshift hL hrat
  dsimp only at hF0_ge hshift hL hrat
  set L := Real.log (n : ℝ)
  have hLpos : 0 < L := by linarith
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcz_pos : (0 : ℝ) < (classesWithZero n : ℝ) := Nat.cast_pos.mpr (classesWithZero_pos hn2)
  have hF0_pos : (0 : ℝ) < (F0 n : ℝ) := Nat.cast_pos.mpr (F0_pos hn2)
  -- `log(n! / F0 n) ≤ n * L - log(F0 n)`.
  have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hcz_inv : (1 : ℝ) / (classesWithZero n : ℝ) ≤ (n : ℝ) ^ n / (F0 n : ℝ) := by
    rw [div_le_div_iff₀ hcz_pos hF0_pos, one_mul]
    have := (Nat.cast_le (α := ℝ)).mpr (F0_le_classesWithZero_mul_factorial hn2)
    rw [Nat.cast_mul] at this
    exact this.trans ((mul_le_mul_of_nonneg_left hfac_le hcz_pos.le).trans
      (le_of_eq (mul_comm _ _)))
  have hlog5L : Real.log (5 * L) ≤ L / 100 := by
    have h1 : Real.log (2 * L) < 1 / 1000 * L := (div_lt_iff₀ hLpos).mp hrat
    have h2 : 5 * L = (5 / 2) * (2 * L) := by ring
    rw [h2, Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log (5 / 2 : ℝ) < 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 2); linarith
    linarith
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [hlog2]
  have hnL : 1000 * L ≤ (n : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg hLpos.le 3
    rw [Real.exp_log hnpos] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at h
    nlinarith only [h, hL]
  -- Bound every single summand `r ∈ Icc 2 n` by `F0 n / n^n * exp (-3/5 * n * L)`!
  have hterm : ∀ r ∈ Finset.Icc 2 n,
      ((4 ^ r * simpleCount r * r ^ ((r + 1) * (n - r)) *
        (allSemigroups (n - r + 1)).card : ℕ) : ℝ) * ((n : ℝ) ^ n / (F0 n : ℝ)) ≤
        Real.exp (-(3 / 5) * (n : ℝ) * L) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr2, hrn⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hlogr_le : Real.log (r : ℝ) ≤ L := Real.log_le_log hr_pos (by exact_mod_cast hrn)
    have hsim : (simpleCount r : ℝ) ≤ ((r : ℝ) ^ (r * (Nat.log 2 r + 8))) := by
      exact_mod_cast simpleCount_le hr2
    have hlog_sim : Real.log ((r : ℝ) ^ (r * (Nat.log 2 r + 8))) ≤
        (r : ℝ) * (2 * Real.log (r : ℝ) + 8) * Real.log (r : ℝ) := by
      rw [Real.log_pow]; push_cast
      have hnatlog : (Nat.log 2 r : ℝ) ≤ 2 * Real.log (r : ℝ) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 r ≤ (r : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hl := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hl
        have hl2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have hnn : (0 : ℝ) ≤ (Nat.log 2 r : ℝ) := Nat.cast_nonneg (α := ℝ) _
        nlinarith only [hl, hl2, hnn]
      have hlr_nn : 0 ≤ Real.log (r : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hnatlog]) hr_pos.le) hlr_nn
    rcases le_or_gt r (n / 2 + 1) with hr_lo | hr_hi
    · -- Case 1: `2 ≤ r ≤ n / 2 + 1` (`s = r - 1 ∈ [1, n / 2]`) — use `labelled_semigroups_upper`!
      set s := r - 1
      have hs1 : 1 ≤ s := by omega
      have hs2 : s ≤ n / 2 := by omega
      have hN1_le : N₁ ≤ n - s := by omega
      have hns_eq : n - r + 1 = n - s := by omega
      rw [hns_eq]
      have hlab : ((allSemigroups (n - s)).card : ℝ) ≤
          ((n - s : ℕ) : ℝ) ^ (((n - s : ℕ) : ℝ) / 3) * (F0 (n - s) : ℝ) := hN₁ (n - s) hN1_le
      have hF0s_pos : (0 : ℝ) < (F0 (n - s) : ℝ) := Nat.cast_pos.mpr (F0_pos (by omega))
      have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      set U : ℝ := (4 : ℝ) ^ r * (r : ℝ) ^ (r * (Nat.log 2 r + 8)) *
        (r : ℝ) ^ ((r + 1) * (n - r)) *
        (((n - s : ℕ) : ℝ) ^ (((n - s : ℕ) : ℝ) / 3) * (F0 (n - s) : ℝ)) *
        ((n : ℝ) ^ n / (F0 n : ℝ))
      have hle_U : ((4 ^ r * simpleCount r * r ^ ((r + 1) * (n - r)) *
          (allSemigroups (n - s)).card : ℕ) : ℝ) * ((n : ℝ) ^ n / (F0 n : ℝ)) ≤ U := by
        dsimp [U]; push_cast
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul ?_ hlab (Nat.cast_nonneg (α := ℝ) _) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hsim (by positivity)
      refine hle_U.trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
      have hlogU : Real.log U ≤
          2 * (r : ℝ) + (r : ℝ) * (2 * L + 8) * L +
          ((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ)) * Real.log (r : ℝ) +
          1 / 3 * (n : ℝ) * L + (n : ℝ) * L +
          (Real.log (F0 (n - s) : ℝ) - Real.log (F0 n : ℝ)) := by
        dsimp [U]
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) hF0_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_rpow hns_pos]
        push_cast
        rw [Nat.cast_sub hrn]
        have hns_log : ((n - s : ℕ) : ℝ) / 3 * Real.log ((n - s : ℕ) : ℝ) ≤ 1 / 3 * (n : ℝ) * L :=
          by
          have h1 : ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - s ≤ n by omega)
          have h2 : Real.log ((n - s : ℕ) : ℝ) ≤ L := Real.log_le_log hns_pos h1
          have h3 : 0 ≤ Real.log ((n - s : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ n - s by omega))
          have hm := mul_le_mul (show ((n - s : ℕ) : ℝ) / 3 ≤ 1 / 3 * (n : ℝ) by linarith only [h1])
            h2 h3 (by positivity)
          exact hm
        have hsim2 : (r : ℝ) * (2 * Real.log (r : ℝ) + 8) * Real.log (r : ℝ) ≤
            (r : ℝ) * (2 * L + 8) * L := by
          have hlr_nn : 0 ≤ Real.log (r : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
          have hm := mul_le_mul (show 2 * Real.log (r : ℝ) + 8 ≤ 2 * L + 8 by
            linarith only [hlogr_le]) hlogr_le hlr_nn (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm hr_pos.le
          linarith only [hm2,
            show (r : ℝ) * ((2 * Real.log (r : ℝ) + 8) * Real.log (r : ℝ)) =
              (r : ℝ) * (2 * Real.log (r : ℝ) + 8) * Real.log (r : ℝ) by ring,
            show (r : ℝ) * ((2 * L + 8) * L) = (r : ℝ) * (2 * L + 8) * L by ring]
        have h4le : (r : ℝ) * Real.log 4 ≤ 2 * (r : ℝ) := by
          linarith only [mul_le_mul_of_nonneg_left hlog4.le hr_pos.le]
        have hlog_sim' : ((r : ℝ) * ((Nat.log 2 r : ℝ) + 8)) * Real.log (r : ℝ) ≤
            (r : ℝ) * (2 * Real.log (r : ℝ) + 8) * Real.log (r : ℝ) := by
          rw [Real.log_pow] at hlog_sim; push_cast at hlog_sim; exact hlog_sim
        have hnpow : Real.log ((n : ℝ) ^ n) = (n : ℝ) * L := by rw [Real.log_pow]
        linarith only [h4le, hlog_sim', hsim2, hns_log, hnpow]
      have hsh := hshift s hs1 hs2
      have hLL : 99 / 100 * L ≤ L - Real.log (5 * L) := by linarith
      have hsr : (s : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
      have hsh2 : Real.log (F0 (n - s) : ℝ) - Real.log (F0 n : ℝ) ≤
          -(98 / 100) * (s : ℝ) * (2 * (n : ℝ) - (s : ℝ)) * L := by
        have hs_half : (s : ℝ) ≤ (n : ℝ) / 2 := by
          have : (2 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * s ≤ n by omega)
          linarith
        have h1 : 99 / 100 * (2 * (n : ℝ) - (s : ℝ)) ≤
            2 * (n : ℝ) - (s : ℝ) - 2 * (n : ℝ) / L := by
          have h2nL : 2 * (n : ℝ) / L ≤ 1 / 100 * (n : ℝ) := by
            rw [div_le_iff₀ hLpos]
            linarith only [mul_le_mul_of_nonneg_left (show (200 : ℝ) ≤ L by linarith only [hL])
              hnpos.le]
          linarith only [h2nL, hs_half, hnpos]
        have h2 : (98 / 100) * (s : ℝ) * (2 * (n : ℝ) - (s : ℝ)) * L ≤
            (s : ℝ) * (2 * (n : ℝ) - (s : ℝ) - 2 * (n : ℝ) / L) * (L - Real.log (5 * L)) := by
          have hm := mul_le_mul h1 hLL (by positivity) (by linarith only [h1, hs_half, hnpos])
          have hm2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) s)
          have hnn : 0 ≤ (s : ℝ) * (2 * (n : ℝ) - (s : ℝ)) * L :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) s)
              (by linarith only [hs_half, hnpos])) hLpos.le
          linarith only [hm2, hnn,
            show (s : ℝ) * (99 / 100 * (2 * (n : ℝ) - (s : ℝ)) * (99 / 100 * L)) =
              (9801 / 10000) * ((s : ℝ) * (2 * (n : ℝ) - (s : ℝ)) * L) by ring,
            show (s : ℝ) * ((2 * (n : ℝ) - (s : ℝ) - 2 * (n : ℝ) / L) * (L - Real.log (5 * L))) =
              (s : ℝ) * (2 * (n : ℝ) - (s : ℝ) - 2 * (n : ℝ) / L) * (L - Real.log (5 * L)) by ring]
        linarith only [hsh, h2]
      -- Split `r ∈ {2, 3, 4}` (constant `log r < 2`!) vs `5 ≤ r ≤ n / 2 + 1` (`s ≥ 4`)!
      rcases le_or_gt r 4 with hr4 | hr5
      · have hr_le4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr4
        have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have hs_le3 : (s : ℝ) ≤ 3 := by linarith only [hsr, hr_le4]
        have hlr2 : Real.log (r : ℝ) ≤ 2 :=
          (Real.log_le_log hr_pos hr_le4).trans hlog4.le
        have hlr_nn : 0 ≤ Real.log (r : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
        have hact_b : ((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ)) * Real.log (r : ℝ) ≤ 10 * (n : ℝ) := by
          have hc10 : ((r : ℝ) + 1) * Real.log (r : ℝ) ≤ 10 := by
            nlinarith only [hr_le4, hlr2, hlr_nn, hr_pos]
          have hr_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
          nlinarith only [hc10, hr_n, hr_pos, hlr_nn]
        have hsh_b : (s : ℝ) * (2 * (n : ℝ) - (s : ℝ)) ≥ 2 * (n : ℝ) - 3 := by
          nlinarith only [hs_ge1, hs_le3, hnL, hL]
        have hsim_b : 2 * (r : ℝ) + (r : ℝ) * (2 * L + 8) * L ≤ 1 / 100 * (n : ℝ) * L := by
          have h1 : (r : ℝ) * (2 * L + 8) ≤ 9 * L := by nlinarith only [hr_le4, hr_pos, hL]
          have h2 := mul_le_mul_of_nonneg_right h1 hLpos.le
          have h3 : 9 * L ≤ 1 / 101 * (n : ℝ) := by linarith only [hnL, hL]
          have h4 := mul_le_mul_of_nonneg_right h3 hLpos.le
          have h5 : 2 * (r : ℝ) ≤ 1 / 10100 * (n : ℝ) * L := by
            nlinarith only [hr_le4, hnL, hL]
          linarith only [h2, h4, h5]
        have h10n : 10 * (n : ℝ) ≤ 1 / 100 * (n : ℝ) * L := by nlinarith only [hnpos, hL]
        nlinarith only [hlogU, hsh2, hsh_b, hact_b, hsim_b, h10n, hL, hnL]
      · have hs_ge4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 4 ≤ s by omega)
        have hs_half : (s : ℝ) ≤ (n : ℝ) / 2 := by
          have h2s : (2 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * s ≤ n by omega)
          linarith only [h2s]
        have hact_b : ((r : ℝ) + 1) * ((n : ℝ) - (r : ℝ)) * Real.log (r : ℝ) ≤
            ((s : ℝ) + 2) * ((n : ℝ) - (s : ℝ) - 1) * L := by
          have hrs : (r : ℝ) = (s : ℝ) + 1 := by linarith only [hsr]
          rw [hrs]
          have hnn : 0 ≤ ((s : ℝ) + 2) * ((n : ℝ) - (s : ℝ) - 1) := by
            nlinarith only [hs_ge4, hs_half, hnL, hL]
          have hlr' : Real.log ((s : ℝ) + 1) ≤ L := by rwa [← hrs]
          exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hlr' hnn)
        have hsim_b : 2 * (r : ℝ) + (r : ℝ) * (2 * L + 8) * L ≤ 1 / 50 * (s : ℝ) * (n : ℝ) * L := by
          have hr_s : (r : ℝ) ≤ 2 * (s : ℝ) := by linarith only [hsr, hs_ge4]
          have h1 : 2 * L + 8 ≤ 3 * L := by linarith only [hL]
          have h2 : (r : ℝ) * (2 * L + 8) * L ≤ 6 * (s : ℝ) * L ^ 2 := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul hr_s h1 (by linarith only [hL]) (by linarith only [hs_ge4])) hLpos.le
            linarith only [hm,
              show 2 * (s : ℝ) * (3 * L) * L = 6 * (s : ℝ) * L ^ 2 by ring]
          have h3 : 6 * L ≤ 1 / 100 * (n : ℝ) := by linarith only [hnL]
          have h4 : 6 * (s : ℝ) * L ^ 2 ≤ 1 / 100 * (s : ℝ) * (n : ℝ) * L := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3 (by linarith only [hs_ge4])) hLpos.le
            linarith only [hm,
              show (s : ℝ) * (6 * L) * L = 6 * (s : ℝ) * L ^ 2 by ring,
              show (s : ℝ) * (1 / 100 * (n : ℝ)) * L = 1 / 100 * (s : ℝ) * (n : ℝ) * L by ring]
          have h5 : 2 * (r : ℝ) ≤ 1 / 100 * (s : ℝ) * (n : ℝ) * L := by
            have hnl1 : (400 : ℝ) ≤ (n : ℝ) * L := by nlinarith only [hnL, hL]
            have hm := mul_le_mul_of_nonneg_left hnl1 (show (0 : ℝ) ≤ (s : ℝ) by
              linarith only [hs_ge4])
            linarith only [hm, hr_s,
              show (s : ℝ) * ((n : ℝ) * L) = (s : ℝ) * (n : ℝ) * L by ring]
          linarith only [h2, h4, h5]
        -- Key polynomial identity:
        -- `-(98/100) s (2 n - s) + (s + 2)(n - s - 1) + (4/3) n + (1/50) s n`
        -- `= -(2/100) s^2 - (94/100) s n + (10/3) n - 2 s - s - 2`
        -- For `s ≥ 4`: `-(94/100) s n + (10/3) n ≤ (-3.76 + 3.34) n + ...` wait: check `s = 4`:
        -- `-(98/100)*4*(2n) + 6*n + (4/3)*n = (-7.84 + 7.333)*n = -0.507*n`, and `-(s+2)s = -24`!
        -- Wait: for `s = 4` we want `≤ -0.60 * n`, so include `r = 5` in the constant-`log r` case
        -- (`log 5 < 2` gives `6*2*n = 12 n << 7.84 n L`!!), and for `s ≥ 5` (`r ≥ 6`):
        -- `-(98/100)*5*2 + 7 + 1.333 + 0.10 = -9.80 + 8.433 = -1.367 < -0.60`!! HUGE MARGIN!!
        rcases eq_or_lt_of_le (show 5 ≤ r by omega) with rfl | hr6
        · have hlr2 : Real.log (5 : ℝ) ≤ 2 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            have he2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            nlinarith only [he1, he2]
          have hact5 : ((5 : ℝ) + 1) * ((n : ℝ) - (5 : ℝ)) * Real.log (5 : ℝ) ≤ 12 * (n : ℝ) := by
            have hl5 : 0 ≤ Real.log (5 : ℝ) := Real.log_nonneg (by norm_num)
            nlinarith only [hlr2, hl5, hnL, hL]
          have hs4 : (s : ℝ) = 4 := by dsimp [s]
          rw [hs4] at hsh2 hsim_b
          push_cast at hlogU
          nlinarith only [hlogU, hsh2, hsim_b, hact5, hnL, hL]
        · have hs_ge5 : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 5 ≤ s by omega)
          have hpoly : -(98 / 100) * (s : ℝ) * (2 * (n : ℝ) - (s : ℝ)) +
              ((s : ℝ) + 2) * ((n : ℝ) - (s : ℝ) - 1) + 4 / 3 * (n : ℝ) +
              1 / 50 * (s : ℝ) * (n : ℝ) ≤ -(3 / 5) * (n : ℝ) := by
            nlinarith only [hs_ge5, sq_nonneg (s : ℝ), hnpos]
          have hm := mul_le_mul_of_nonneg_right hpoly hLpos.le
          linarith only [hlogU, hsh2, hact_b, hsim_b, hm]
    · -- Case 2: `n / 2 + 1 < r ≤ n` — trivial bound `|allSemigroups k| ≤ k ^ (k ^ 2)` (`k ≤ n/2`)!
      set k := n - r + 1
      have hk1 : 1 ≤ k := by omega
      have hk_half : (k : ℝ) ≤ (n : ℝ) / 2 := by
        have : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * k ≤ n by omega)
        linarith
      have htriv : (allSemigroups k).card ≤ k ^ (k ^ 2) := by
        refine (Finset.card_le_univ _).trans (le_of_eq ?_)
        simp only [Fintype.card_fun, Fintype.card_fin]
        rw [← pow_mul, ← sq]
      set U : ℝ := (4 : ℝ) ^ r * (r : ℝ) ^ (r * (Nat.log 2 r + 8)) *
        (r : ℝ) ^ ((r + 1) * (n - r)) * (k : ℝ) ^ (k ^ 2) * ((n : ℝ) ^ n / (F0 n : ℝ))
      have hle_U : ((4 ^ r * simpleCount r * r ^ ((r + 1) * (n - r)) *
          (allSemigroups k).card : ℕ) : ℝ) * ((n : ℝ) ^ n / (F0 n : ℝ)) ≤ U := by
        dsimp [U]; push_cast
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul ?_ (by exact_mod_cast htriv) (Nat.cast_nonneg (α := ℝ) _) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hsim (by positivity)
      refine hle_U.trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
      dsimp [U]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) hF0_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      have _ := hnL
      have hr_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      have hnr_half : ((n - r : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have : ((n - r : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show n - r ≤ k by omega)
        linarith
      have hact_hi : ((r : ℝ) + 1) * ((n - r : ℕ) : ℝ) * Real.log (r : ℝ) ≤
          ((n : ℝ) + 1) * ((n : ℝ) / 2) * L := by
        refine mul_le_mul (mul_le_mul (by linarith) hnr_half (Nat.cast_nonneg (α :=
          ℝ) _) (by positivity))
          hlogr_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))) (by positivity)
      have hcomb : ((r : ℝ) + 1) * ((n - r : ℕ) : ℝ) * Real.log (r : ℝ) +
          (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ 3 / 4 * (n : ℝ) ^ 2 * L + (n : ℝ) * L := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg (α := ℝ) k
        have h1 : ((n : ℝ) + 1) * ((n - r : ℕ) : ℝ) + (k : ℝ) ^ 2 ≤
            3 / 4 * (n : ℝ) ^ 2 + (n : ℝ) := by
          have hnr_k : ((n - r : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show n - r ≤ k by omega)
          nlinarith only [hk_nn, hk_half, hnr_k, hnpos]
        have hlr_nn : 0 ≤ Real.log (r : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
        have hlk_le : Real.log (k : ℝ) ≤ L :=
          Real.log_le_log (by positivity) (by linarith only [hk_half, hnpos])
        have ha1 : ((r : ℝ) + 1) * ((n - r : ℕ) : ℝ) * Real.log (r : ℝ) ≤
            ((n : ℝ) + 1) * ((n - r : ℕ) : ℝ) * L :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hr_n])
            (Nat.cast_nonneg (α := ℝ) _)) hlogr_le hlr_nn (by positivity)
        have ha2 : (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (k : ℝ) ^ 2 * L :=
          mul_le_mul_of_nonneg_left hlk_le (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right h1 hLpos.le
        linarith only [ha1, ha2, hm,
          show (((n : ℝ) + 1) * ((n - r : ℕ) : ℝ) + (k : ℝ) ^ 2) * L =
            ((n : ℝ) + 1) * ((n - r : ℕ) : ℝ) * L + (k : ℝ) ^ 2 * L by ring,
          show (3 / 4 * (n : ℝ) ^ 2 + (n : ℝ)) * L =
            3 / 4 * (n : ℝ) ^ 2 * L + (n : ℝ) * L by ring]
      have hF0_9 : 9 / 10 * (n : ℝ) ^ 2 * L ≤ Real.log (F0 n : ℝ) := by
        have h1 : Real.log (2 * L) < 1 / 1000 * L := (div_lt_iff₀ hLpos).mp hrat
        have h2 : 4 * Real.log (2 * L) / L < 4 / 1000 := by
          rw [mul_div_assoc]; linarith only [hrat]
        have hc : 9 / 10 * L ≤ L - Real.log (2 * L) - 1 - 4 * Real.log (2 * L) / L := by
          linarith only [h1, h2, hL]
        linarith only [hF0_ge, mul_le_mul_of_nonneg_left hc (sq_nonneg (n : ℝ)),
          show (n : ℝ) ^ 2 * (9 / 10 * L) = 9 / 10 * (n : ℝ) ^ 2 * L by ring]
      have hsim_hi : (r : ℝ) * ((Nat.log 2 r : ℝ) + 8) * Real.log (r : ℝ) ≤
          1 / 50 * (n : ℝ) ^ 2 * L := by
        have hs1 : (r : ℝ) * (2 * Real.log (r : ℝ) + 8) * Real.log (r : ℝ) ≤
            (n : ℝ) * (2 * L + 8) * L := by
          have hlr_nn : 0 ≤ Real.log (r : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
          have h1 : (r : ℝ) * (2 * Real.log (r : ℝ) + 8) ≤ (n : ℝ) * (2 * L + 8) :=
            mul_le_mul hr_n (by linarith only [hlogr_le]) (by positivity) hnpos.le
          exact mul_le_mul h1 hlogr_le hlr_nn (by positivity)
        have hs2 : (r : ℝ) * ((Nat.log 2 r : ℝ) + 8) * Real.log (r : ℝ) =
            Real.log ((r : ℝ) ^ (r * (Nat.log 2 r + 8))) := by rw [Real.log_pow]; push_cast; rfl
        have hs3 : 2 * L + 8 ≤ 1 / 50 * (n : ℝ) := by linarith only [hnL, hL]
        have hs4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs3 hnpos.le) hLpos.le
        linarith only [hlog_sim, hs1, hs2, hs4,
          show (n : ℝ) * (1 / 50 * (n : ℝ)) * L = 1 / 50 * (n : ℝ) ^ 2 * L by ring]
      have h4r : (r : ℝ) * Real.log 4 ≤ 1 / 100 * (n : ℝ) ^ 2 * L := by
        have h1 : (r : ℝ) * Real.log 4 ≤ 2 * (n : ℝ) := by
          nlinarith only [hr_n, hr_pos, hlog4]
        have h2 : 2 * (n : ℝ) ≤ 1 / 100 * (n : ℝ) ^ 2 * L := by
          have hm := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 1 / 100 * (n : ℝ) * L by
            nlinarith only [hnL, hL]) hnpos.le
          linarith only [hm,
            show (n : ℝ) * (1 / 100 * (n : ℝ) * L) = 1 / 100 * (n : ℝ) ^ 2 * L by ring]
        linarith only [h1, h2]
      have hnL2 : 2 * (n : ℝ) * L ≤ 1 / 100 * (n : ℝ) ^ 2 * L := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 1 / 100 * (n : ℝ) by
            linarith only [hnL, hL]) hnpos.le) hLpos.le
        linarith only [hm,
          show (n : ℝ) * (1 / 100 * (n : ℝ)) * L = 1 / 100 * (n : ℝ) ^ 2 * L by ring]
      have hgap : (3 / 5) * (n : ℝ) * L ≤ 1 / 10 * (n : ℝ) ^ 2 * L := by
        linarith only [hnL2, mul_pos hnpos hLpos]
      have hnpow : Real.log ((n : ℝ) ^ n) = (n : ℝ) * L := by rw [Real.log_pow]
      linarith only [hcomb, hF0_9, hsim_hi, h4r, hnL2, hgap, hnpow]
  -- Sum over `r ∈ Icc 2 n` (`≤ n` terms): `n * exp(-3/5 * n * L) ≤ exp(-1/2 * n * L)`!
  calc (classesNoZero n : ℝ) / (classesWithZero n : ℝ)
      = (classesNoZero n : ℝ) * (1 / (classesWithZero n : ℝ)) := by ring
    _ ≤ (classesNoZero n : ℝ) * ((n : ℝ) ^ n / (F0 n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcz_inv (Nat.cast_nonneg (α := ℝ) _)
    _ ≤ (∑ r ∈ Finset.Icc 2 n,
          ((4 ^ r * simpleCount r * r ^ ((r + 1) * (n - r)) *
            (allSemigroups (n - r + 1)).card : ℕ) : ℝ) * ((n : ℝ) ^ n / (F0 n : ℝ))) := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast classesNoZero_le hn2
    _ ≤ ∑ _r ∈ Finset.Icc 2 n, Real.exp (-(3 / 5) * (n : ℝ) * L) :=
        Finset.sum_le_sum hterm
    _ ≤ (n : ℝ) * Real.exp (-(3 / 5) * (n : ℝ) * L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [Nat.card_Icc]; exact_mod_cast (show n + 1 - 2 ≤ n by omega)
    _ = Real.exp (L - 3 / 5 * (n : ℝ) * L) := by
        have heq : (n : ℝ) = Real.exp L := (Real.exp_log hnpos).symm
        conv_lhs => arg 1; rw [heq]
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(1 / 2) * (n : ℝ) * L) :=
        Real.exp_le_exp.mpr (by nlinarith only [hnL, hL])

lemma tendsto_classesNoZero_div_classesWithZero :
    Tendsto (fun n => (classesNoZero n : ℝ) / (classesWithZero n : ℝ)) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity)
    eventually_classesNoZero_div_le ?_
  have h1 : Tendsto (fun n : ℕ => -(1 / 2) * (n : ℝ) * Real.log (n : ℝ)) atTop atBot := by
    refine Filter.tendsto_atBot.mpr fun B => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (max 1 (-2 * B)),
      tendsto_log_nat.eventually_gt_atTop 1] with n hn hL
    have hn1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    have hnB : -2 * B < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    nlinarith
  exact Real.tendsto_exp_atBot.comp h1

/-- **MathOverflow 476254 (main theorem)**: the proportion of isomorphism classes of finite
semigroups of order `n` that contain a two-sided zero element tends to `1` as `n → ∞`. -/
theorem mathoverflow_476254 :
    Tendsto (fun n => (classesWithZero n : ℝ) / (classes n : ℝ)) atTop (nhds 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) /
      (1 + (classesNoZero n : ℝ) / (classesWithZero n : ℝ))) atTop (nhds 1) := by
    have hden : Tendsto (fun n : ℕ => (1 : ℝ) +
        (classesNoZero n : ℝ) / (classesWithZero n : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_classesNoZero_div_classesWithZero
    have hq := Filter.Tendsto.div (tendsto_const_nhds (x := (1 : ℝ))) hden (by norm_num)
    simpa only [Pi.div_def, add_zero, mul_zero, div_one] using hq
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hcz : (0 : ℝ) < (classesWithZero n : ℝ) := Nat.cast_pos.mpr (classesWithZero_pos hn)
  rw [classes_eq_add n, Nat.cast_add]
  field_simp

/-- The operation has a left zero or a right zero element (MathOverflow 476254, statement (2)). -/
def HasLeftOrRightZero {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  (∃ z, ∀ a, op z a = z) ∨ (∃ z, ∀ a, op a z = z)

/-- The number of isomorphism classes of semigroups of order `n` with a left or right zero. -/
noncomputable def classesWithLeftOrRightZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasLeftOrRightZero op} =>
    Iso s.1 t.1)

/-- **Corollary 1 (MathOverflow 476254, statement (2))**: the proportion of isomorphism classes of
semigroups of order `n` having a left zero or a right zero (and hence a contractible classifying
space `BS`, Sweeney 2025) tends to `1` as `n → ∞`. -/
theorem classesWithLeftOrRightZero_tendsto_one :
    Tendsto (fun n => (classesWithLeftOrRightZero n : ℝ) / (classes n : ℝ)) atTop (nhds 1) := by
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (classesWithZero n : ℝ) / (classes n : ℝ) ≤
        (classesWithLeftOrRightZero n : ℝ) / (classes n : ℝ) ∧
      (classesWithLeftOrRightZero n : ℝ) / (classes n : ℝ) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hle1 : classesWithZero n ≤ classesWithLeftOrRightZero n := by
      let f : Quot (fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} =>
          Iso s.1 t.1) →
        Quot (fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasLeftOrRightZero op} =>
          Iso s.1 t.1) :=
        Quot.lift (fun s => Quot.mk _ ⟨s.1, s.2.1,
          let ⟨z, hz⟩ := s.2.2; Or.inl ⟨z, fun a => (hz a).2⟩⟩)
          (fun _ _ h => Quot.sound h)
      have hinj : Function.Injective f := by
        have he1 : Equivalence
            (fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} => Iso s.1 t.1) :=
          ⟨fun s => iso_refl s.1, fun h => iso_symm h, fun h1 h2 => iso_trans h1 h2⟩
        have he2 : Equivalence
            (fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasLeftOrRightZero op} =>
              Iso s.1 t.1) :=
          ⟨fun s => iso_refl s.1, fun h => iso_symm h, fun h1 h2 => iso_trans h1 h2⟩
        exact Quot.ind fun a => Quot.ind fun b h =>
          Quot.sound (Quotient.exact (s := ⟨_, he2⟩) h)
      have : Finite (Quot fun s t :
          {op : Fin n → Fin n → Fin n // Assoc op ∧ HasLeftOrRightZero op} => Iso s.1 t.1) :=
        Finite.of_surjective (Quot.mk _) Quot.mk_surjective
      exact Nat.card_le_card_of_injective f hinj
    have hle2 : classesWithLeftOrRightZero n ≤ classes n := by
      let g : Quot (fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasLeftOrRightZero op} =>
          Iso s.1 t.1) →
        Quot (fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => Iso s.1 t.1) :=
        Quot.lift (fun s => Quot.mk _ ⟨s.1, s.2.1⟩) (fun _ _ h => Quot.sound h)
      have hinj : Function.Injective g := by
        have he2 : Equivalence
            (fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => Iso s.1 t.1) :=
          ⟨fun s => iso_refl s.1, fun h => iso_symm h, fun h1 h2 => iso_trans h1 h2⟩
        exact Quot.ind fun a => Quot.ind fun b h =>
          Quot.sound (Quotient.exact (s := ⟨_, he2⟩) h)
      have : Finite (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => Iso s.1 t.1) :=
        Finite.of_surjective (Quot.mk _) Quot.mk_surjective
      exact Nat.card_le_card_of_injective g hinj
    have hc_pos : (0 : ℝ) < (classes n : ℝ) := by
      rw [classes_eq_add]; have := classesWithZero_pos hn; positivity
    exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hle1) hc_pos.le,
      (div_le_one hc_pos).mpr (Nat.cast_le.mpr hle2)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' mathoverflow_476254 tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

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

/-- **Corollary 2**: the proportion of equivalence classes (up to isomorphism and anti-isomorphism)
of finite semigroups of order `n` containing a two-sided zero element also tends to `1`. -/
theorem equivClassesWithZero_tendsto_one :
    Tendsto (fun n => (equivClassesWithZero n : ℝ) / (equivClasses n : ℝ)) atTop (nhds 1) := by
  classical
  have hrel : ∀ n : ℕ, 2 ≤ n →
      classesWithZero n ≤ 2 * equivClassesWithZero n ∧
      equivClasses n ≤ equivClassesWithZero n + classesNoZero n := by
    intro n hn
    have hflip_zero : ∀ {op : Fin n → Fin n → Fin n},
        HasZero op → HasZero (fun a b => op b a) := fun ⟨z, hz⟩ =>
      ⟨z, fun a => (hz a).symm⟩
    have hzero_inv : ∀ {op op' : Fin n → Fin n → Fin n},
        IsoOrAntiIso op op' → HasZero op → HasZero op' := by
      rintro op op' (h | h) hz
      · exact hasZero_of_iso h hz
      · exact hflip_zero (hasZero_of_iso h hz)
    have hsymm : ∀ {op op' : Fin n → Fin n → Fin n},
        IsoOrAntiIso op op' → IsoOrAntiIso op' op := by
      rintro op op' (h | ⟨σ, hσ⟩)
      · exact Or.inl (iso_symm h)
      · refine Or.inr ⟨σ.symm, fun a b => σ.injective ?_⟩
        simpa using (hσ (σ.symm b) (σ.symm a)).symm
    let Qz := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} => Iso s.1 t.1
    let Ez := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} =>
      IsoOrAntiIso s.1 t.1
    let En := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op} =>
      IsoOrAntiIso s.1 t.1
    let E := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => IsoOrAntiIso s.1 t.1
    let Qn := Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ ¬ HasZero op} => Iso s.1 t.1
    have : Finite Qz := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    have : Finite Ez := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    have : Finite En := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    -- Surjection `Ez × Bool → Qz`: pick a representative `s` of `e : Ez`, send `(e, false) ↦ [s]`
    -- and `(e, true) ↦ [flip s]`!
    have hrep : ∀ e : Ez, ∃ s : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op},
        Quot.mk _ s = e := Quot.mk_surjective
    let twoMap : Ez × Bool → Qz := fun ⟨e, b⟩ =>
      let s := (hrep e).choose
      if b then Quot.mk _ ⟨fun x y => s.1 y x, fun x y z => (s.2.1 z y x).symm, hflip_zero s.2.2⟩
      else Quot.mk _ s
    have htwo_surj : Function.Surjective twoMap := by
      refine Quot.ind fun t => ?_
      set e : Ez := Quot.mk _ t
      set s := (hrep e).choose
      have heq : Quot.mk _ s = Quot.mk _ t := (hrep e).choose_spec
      have heqv : Equivalence
          (fun a b : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} =>
            IsoOrAntiIso a.1 b.1) :=
        ⟨fun a => Or.inl (iso_refl a.1), fun h => hsymm h, by
          rintro a b c (⟨σ₁, h₁⟩ | ⟨σ₁, h₁⟩) (⟨σ₂, h₂⟩ | ⟨σ₂, h₂⟩)
          · exact Or.inl ⟨σ₁.trans σ₂, fun x y => by simp [h₁, h₂]⟩
          · exact Or.inr ⟨σ₁.trans σ₂, fun x y => by simp [h₁, h₂]⟩
          · exact Or.inr ⟨σ₁.trans σ₂, fun x y => by simp [h₁, h₂]⟩
          · exact Or.inl ⟨σ₁.trans σ₂, fun x y => by simp [h₁, h₂]⟩⟩
      rcases Quotient.exact (s := ⟨_, heqv⟩) heq with h | ⟨σ, hσ⟩
      · exact ⟨(e, false), Quot.sound h⟩
      · exact ⟨(e, true), Quot.sound ⟨σ, fun x y => by simpa using hσ y x⟩⟩
    have h1 : classesWithZero n ≤ 2 * equivClassesWithZero n := by
      have := Nat.card_le_card_of_surjective twoMap htwo_surj
      have hcb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
      rw [Nat.card_prod, hcb, mul_comm] at this; exact this
    -- Surjection `Ez ⊕ Qn → E`!
    let sumMap : Ez ⊕ Qn → E := Sum.elim
      (Quot.lift (fun s => Quot.mk _ ⟨s.1, s.2.1⟩) (fun _ _ h => Quot.sound h))
      (Quot.lift (fun s => Quot.mk _ ⟨s.1, s.2.1⟩) (fun _ _ h => Quot.sound (Or.inl h)))
    have hsum_surj : Function.Surjective sumMap := Quot.ind fun s => by
      by_cases hz : HasZero s.1
      · exact ⟨Sum.inl (Quot.mk _ ⟨s.1, s.2, hz⟩), rfl⟩
      · exact ⟨Sum.inr (Quot.mk _ ⟨s.1, s.2, hz⟩), rfl⟩
    have : Finite Qn := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
    have h2 : equivClasses n ≤ equivClassesWithZero n + classesNoZero n := by
      have := Nat.card_le_card_of_surjective sumMap hsum_surj
      rwa [Nat.card_sum] at this
    exact ⟨h1, h2⟩
  have hlo : Tendsto (fun n : ℕ => (1 : ℝ) /
      (1 + 2 * ((classesNoZero n : ℝ) / (classesWithZero n : ℝ)))) atTop (nhds 1) := by
    have hden : Tendsto (fun n : ℕ => (1 : ℝ) +
        2 * ((classesNoZero n : ℝ) / (classesWithZero n : ℝ))) atTop (nhds (1 + 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_classesNoZero_div_classesWithZero.const_mul 2)
    have hq := Filter.Tendsto.div (tendsto_const_nhds (x := (1 : ℝ))) hden (by norm_num)
    simpa only [Pi.div_def, add_zero, mul_zero, div_one] using hq
  have hbounds : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) / (1 + 2 * ((classesNoZero n : ℝ) / (classesWithZero n : ℝ))) ≤
        (equivClassesWithZero n : ℝ) / (equivClasses n : ℝ) ∧
      (equivClassesWithZero n : ℝ) / (equivClasses n : ℝ) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    obtain ⟨h1, h2⟩ := hrel n hn
    have hcz : (0 : ℝ) < (classesWithZero n : ℝ) := Nat.cast_pos.mpr (classesWithZero_pos hn)
    have h1r : (classesWithZero n : ℝ) ≤ 2 * (equivClassesWithZero n : ℝ) := by exact_mod_cast h1
    have h2r : (equivClasses n : ℝ) ≤ (equivClassesWithZero n : ℝ) + (classesNoZero n : ℝ) := by
      exact_mod_cast h2
    have hez : (0 : ℝ) < (equivClassesWithZero n : ℝ) := by linarith
    have hle_ec : equivClassesWithZero n ≤ equivClasses n := by
      let f : Quot (fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} =>
          IsoOrAntiIso s.1 t.1) →
        Quot (fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => IsoOrAntiIso s.1 t.1) :=
        Quot.lift (fun s => Quot.mk _ ⟨s.1, s.2.1⟩) (fun _ _ h => Quot.sound h)
      have heqv : Equivalence
          (fun a b : {op : Fin n → Fin n → Fin n // Assoc op} => IsoOrAntiIso a.1 b.1) :=
        ⟨fun a => Or.inl (iso_refl a.1),
         fun h => by
           rcases h with h | ⟨σ, hσ⟩
           · exact Or.inl (iso_symm h)
           · exact Or.inr ⟨σ.symm, fun x y => σ.injective (by
               rw [σ.apply_symm_apply, hσ, σ.apply_symm_apply, σ.apply_symm_apply])⟩,
         by
           rintro a b c (⟨σ₁, h₁⟩ | ⟨σ₁, h₁⟩) (⟨σ₂, h₂⟩ | ⟨σ₂, h₂⟩)
           · exact Or.inl ⟨σ₁.trans σ₂, fun x y => by simp [h₁, h₂]⟩
           · exact Or.inr ⟨σ₁.trans σ₂, fun x y => by simp [h₁, h₂]⟩
           · exact Or.inr ⟨σ₁.trans σ₂, fun x y => by simp [h₁, h₂]⟩
           · exact Or.inl ⟨σ₁.trans σ₂, fun x y => by simp [h₁, h₂]⟩⟩
      have : Finite (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} =>
          IsoOrAntiIso s.1 t.1) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
      exact Nat.card_le_card_of_injective f
        (Quot.ind fun a => Quot.ind fun b h => Quot.sound (Quotient.exact (s := ⟨_, heqv⟩) h))
    have hec_pos : (0 : ℝ) < (equivClasses n : ℝ) :=
      lt_of_lt_of_le hez (Nat.cast_le.mpr hle_ec)
    refine ⟨?_, (div_le_one hec_pos).mpr (Nat.cast_le.mpr hle_ec)⟩
    have hstep : (equivClassesWithZero n : ℝ) /
        ((equivClassesWithZero n : ℝ) + (classesNoZero n : ℝ)) ≤
        (equivClassesWithZero n : ℝ) / (equivClasses n : ℝ) :=
      div_le_div_of_nonneg_left hez.le hec_pos h2r
    refine le_trans ?_ hstep
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * ((classesNoZero n : ℝ) / (classesWithZero n : ℝ)) *
        (equivClassesWithZero n : ℝ) ≥ (classesNoZero n : ℝ) := by
      rw [ge_iff_le, mul_comm 2, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hcz]
      nlinarith [Nat.cast_nonneg (α := ℝ) (classesNoZero n)]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

end MainTheorem

end Mathoverflow476254

set_option linter.hashCommand false in
/--
info: 'Mathoverflow476254.mathoverflow_476254' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow476254.mathoverflow_476254

set_option linter.hashCommand false in
/--
info: 'Mathoverflow476254.eventually_classesNoZero_div_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow476254.eventually_classesNoZero_div_le

set_option linter.hashCommand false in
/--
info: 'Mathoverflow476254.classesWithLeftOrRightZero_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow476254.classesWithLeftOrRightZero_tendsto_one

set_option linter.hashCommand false in
/--
info: 'Mathoverflow476254.equivClassesWithZero_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow476254.equivClassesWithZero_tendsto_one

set_option linter.hashCommand false in
/--
info: 'Mathoverflow476254.labelled_semigroups_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow476254.labelled_semigroups_upper

end
