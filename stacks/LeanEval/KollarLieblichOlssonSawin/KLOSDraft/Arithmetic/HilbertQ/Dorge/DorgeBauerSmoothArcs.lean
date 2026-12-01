/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauer.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.IntegerPointsSublinear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerAlgebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerRootLocus

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Dörge–Bauer: integer points on smooth arcs

The corrected Bombieri–Pila core `graph_integer_points_sublinear` (under `HasKDerivDecay`),
branch-union covers, and the analytic packages for `x ^ r`-type branches.
-/

open _root_.Polynomial

open ResolventConstruction

/- **Bombieri–Pila / finite-difference core (integer points on a smooth non-polynomial
arc).**

Corrected statement.  As `graph_integer_points_sublinear_false` (the `sin (π x)`
counterexample) and `graph_integer_points_sublinear_still_false` (a `C²`, eventually-zero
second derivative) show, neither smoothness + non-polynomiality alone, nor the addition of
a *weakly* monotone `k`-th derivative tending to `0`, is enough.  The genuine theorem
requires the `k`-th derivative `iteratedDerivWithin k f (Ici 1)` to be **strictly** monotone
(equivalently, of one strict sign, since it also tends to `0`), so that no tail of `f` is a
polynomial — precisely the behaviour of a real Puiseux branch of an algebraic function at
infinity, which is what feeds `int_root_locus_large_cover`.

Under that hypothesis the set of integers `1 ≤ t ≤ N` at which `f` takes an integer value
grows sublinearly: its cardinality is `O(N^α)` for some `α < 1`.

This is the genuinely deep analytic input (the one-variable Bombieri–Pila determinant
method / Jarník's theorem on integer points on convex arcs).  It is now **proved** (as
`graph_integer_points_sublinear` below) from the elementary divided-difference development
in `InverseGalois/NumberTheory/IntegerPointsSublinear.lean`, under the honest hypothesis `HasKDerivDecay`
(a polynomial decay rate `|f⁽ᵏ⁾(x)| ≤ C₀·x^(-β)` on `f⁽ᵏ⁾`).  A *fixed* power saving
`O(Nᵅ)` genuinely requires such a rate: with only `f⁽ᵏ⁾ → 0` the count is `o(N)` but not
`O(Nᵅ)` for any fixed `α < 1`.  Every real algebraic Puiseux branch at infinity satisfies
the rate. -/
/-- **A polynomial decay rate on the `k`-th derivative.**  `|f⁽ᵏ⁾(x)| ≤ C₀·x^(-β)` on
`[1, ∞)` for some `β > 0`.  This is the (genuine) hypothesis under which a fixed power
saving `O(Nᵅ)` holds; it is satisfied by every real algebraic Puiseux branch at infinity
(whose `k`-th derivative behaves like `c·x^{r-k}`). -/
def HasKDerivDecay (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ C₀ β : ℝ, 0 < β ∧ ∀ x : ℝ, (1 : ℝ) ≤ x →
    |iteratedDerivWithin k f (Set.Ici 1) x| ≤ C₀ * x ^ (-β)

lemma graph_integer_points_sublinear
    (f : ℝ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Ici (1 : ℝ)))
    (hmono : StrictMonoOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1))
    (hrate : HasKDerivDecay f k) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ) ∧
          ∃ m : ℤ, f (t : ℝ) = (m : ℝ)} : ℝ) ≤ C * (N : ℝ) ^ α := by
  obtain ⟨C₀, β, hβ, hr⟩ := hrate
  exact IntegerPointsSublinear.integerValue_count_sublinear f k hk hf hmono C₀ β hβ hr

/-! ### Decomposition of `int_root_locus_large_cover`

The large-root cover is assembled from three geometrically distinct pieces of the
integer-root locus:

* the **positive-`t` branches** (`posBranchesUnion`): for `t ≥ T₀` every integer root is a
  value `y = gⱼ(t)` of one of finitely many real algebraic branches `gⱼ` at `+∞`;
* the **negative-`t` branches** (`negBranchesUnion`): symmetrically for `t ≤ -T₀`, via
  branches `hⱼ(-t)`;
* the **bounded core** `|t| < T₀`, a fixed finite set independent of `N`. -/

/-- The union of the positive-`t` branch loci: integers `t` with `1 ≤ t ≤ N` at which some
branch function `g j` takes an integer value. -/
def posBranchesUnion (n : ℕ) (g : Fin n → ℝ → ℝ) (N : ℕ) : Set ℤ :=
  ⋃ j, {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (N : ℝ) ∧ ∃ m : ℤ, g j (t : ℝ) = (m : ℝ)}

/-- The union of the negative-`t` branch loci: integers `t` with `1 ≤ -t ≤ N` at which some
branch function `h j` takes an integer value at `-t`. -/
def negBranchesUnion (n : ℕ) (h : Fin n → ℝ → ℝ) (N : ℕ) : Set ℤ :=
  ⋃ j, {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ (N : ℝ) ∧
      ∃ m : ℤ, h j (-(t : ℝ)) = (m : ℝ)}

/-
**Reflected form of `graph_integer_points_sublinear`.**  Counting integers `t` with
`1 ≤ -t ≤ N` at which `f(-t)` is an integer is the same (after `t ↦ -t`) as counting
integer values of `f` on `[1, N]`, hence sublinear.
-/
lemma graph_integer_points_sublinear_neg
    (f : ℝ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hf : ContDiffOn ℝ k f (Set.Ici (1 : ℝ)))
    (hmono : StrictMonoOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1))
    (hrate : HasKDerivDecay f k) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ (N : ℝ) ∧
          ∃ m : ℤ, f (-(t : ℝ)) = (m : ℝ)} : ℝ) ≤ C * (N : ℝ) ^ α := by
  obtain ⟨C, α, hC, hα, hα', h⟩ := graph_integer_points_sublinear f k hk hf hmono hrate
  refine ⟨C, α, hC, hα, hα', fun N hN ↦ ?_⟩
  convert h N hN using 1
  rw [← Set.ncard_image_of_injective _ neg_injective]
  congr
  ext
  simp

/-
**A locus contained in a fixed integer interval is sublinear** (indeed bounded).
Used for the bounded core `|t| < T₀`, whose size does not depend on `N`.
-/
lemma ncard_inter_Icc_sublinear (a b : ℤ) (S : ℕ → Set ℤ)
    (hsub : ∀ N, S N ⊆ Set.Icc a b) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard (S N) : ℝ) ≤ C * (N : ℝ) ^ α := by
  refine ⟨1 + (Set.ncard (Set.Icc a b) : ℝ), 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · positivity
  · intro N hN
    norm_cast
    exact le_add_of_nonneg_of_le zero_le_one (Set.ncard_le_ncard (hsub N))

/-
**Combining three sublinear finite covers into one `Fin`-indexed cover.**
If `S N ⊆ A N ∪ B N ∪ D N` and each of `A, B, D` is finite and sublinear, then `S` is
covered by the three-element family `![A, B, D]`.
-/
lemma three_cover (S A B D : ℕ → Set ℤ)
    (hcov : ∀ N, S N ⊆ A N ∪ B N ∪ D N)
    (hAf : ∀ N, (A N).Finite) (hBf : ∀ N, (B N).Finite) (hDf : ∀ N, (D N).Finite)
    (hA : ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (A N) : ℝ) ≤ C * (N : ℝ) ^ α)
    (hB : ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (B N) : ℝ) ≤ C * (N : ℝ) ^ α)
    (hD : ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (D N) : ℝ) ≤ C * (N : ℝ) ^ α) :
    ∃ (n : ℕ) (T : Fin n → ℕ → Set ℤ),
      (∀ N : ℕ, S N ⊆ ⋃ j, T j N) ∧
      (∀ (j : Fin n) (N : ℕ), (T j N).Finite) ∧
      (∀ j : Fin n, ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
          (Set.ncard (T j N) : ℝ) ≤ C * (N : ℝ) ^ α) := by
  refine ⟨3, fun j N ↦ if j = 0 then A N else if j = 1 then B N else D N, ?_, ?_, ?_⟩ <;> simp [Fin.forall_fin_succ]
  · intro N x hx
    specialize hcov N hx
    simp_all [Fin.exists_fin_succ]
    tauto
  · tauto
  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨C, α, hC, hα, hα', h⟩ := hA
      exact ⟨C, hC, α, hα, hα', h⟩
    · obtain ⟨C, α, hC, hα, hα', h⟩ := hB
      exact ⟨C, hC, α, hα, hα', h⟩
    · obtain ⟨C, α, hC, hα, hα', h⟩ := hD
      exact ⟨C, hC, α, hα, hα', h⟩

/-
**Positive branches are finite and grow sublinearly.**  Each branch locus is exactly a
`graph_integer_points_sublinear` set, and the finite union of sublinear sets is sublinear
(`sublinear_finite_cover`).
-/
lemma pos_branches_cover_sublinear (n k : ℕ) (hk : 2 ≤ k) (g : Fin n → ℝ → ℝ)
    (hg_cd : ∀ j, ContDiffOn ℝ k (g j) (Set.Ici (1 : ℝ)))
    (hg_mono : ∀ j, StrictMonoOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1))
    (hg_rate : ∀ j, HasKDerivDecay (g j) k) :
    (∀ N, (posBranchesUnion n g N).Finite) ∧
    (∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard (posBranchesUnion n g N) : ℝ) ≤ C * (N : ℝ) ^ α) := by
  constructor
  · intro N
    apply Set.Finite.subset (Set.finite_Icc (1 : ℤ) (N : ℤ))
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    refine ⟨?_, ?_⟩
    · exact_mod_cast hj.1
    · exact_mod_cast hj.2.1
  · convert sublinear_finite_cover (posBranchesUnion n g)
      (fun j N ↦ {t : ℤ | (1 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ N ∧ ∃ m : ℤ, g j (t : ℝ) = (m : ℝ)})
      ?_ ?_ ?_ using 1
    · exact fun N ↦ Set.iUnion_subset fun j ↦
        Set.subset_iUnion
          (fun j ↦ {t : ℤ | 1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ N ∧ ∃ m : ℤ, g j (t : ℝ) = m}) j
    · exact fun j N ↦ Set.Finite.subset (Set.finite_Icc (1 : ℤ) N) fun x hx ↦ ⟨mod_cast hx.1, mod_cast hx.2.1⟩
    · exact fun j ↦ graph_integer_points_sublinear (g j) k hk (hg_cd j) (hg_mono j) (hg_rate j)

/-
**Negative branches are finite and grow sublinearly.**  Same as
`pos_branches_cover_sublinear` using the reflected estimate
`graph_integer_points_sublinear_neg`.
-/
lemma neg_branches_cover_sublinear (n k : ℕ) (hk : 2 ≤ k) (h : Fin n → ℝ → ℝ)
    (hh_cd : ∀ j, ContDiffOn ℝ k (h j) (Set.Ici (1 : ℝ)))
    (hh_mono : ∀ j, StrictMonoOn (iteratedDerivWithin k (h j) (Set.Ici 1)) (Set.Ici 1) ∨
        StrictAntiOn (iteratedDerivWithin k (h j) (Set.Ici 1)) (Set.Ici 1))
    (hh_rate : ∀ j, HasKDerivDecay (h j) k) :
    (∀ N, (negBranchesUnion n h N).Finite) ∧
    (∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard (negBranchesUnion n h N) : ℝ) ≤ C * (N : ℝ) ^ α) := by
  constructor
  · intro N
    have h_finite : ∀ j, Set.Finite
        {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ (N : ℝ) ∧ ∃ m : ℤ, h j (-(t : ℝ)) = m} := by
      intro j
      apply Set.Finite.subset (Set.finite_Icc (-N : ℤ) (-1 : ℤ))
      intro t ht
      norm_num
      obtain ⟨ht₁, ht₂, m, hm⟩ := ht
      refine ⟨?_, ?_⟩
      · have h1 : (-N : ℝ) ≤ t := by linarith
        exact_mod_cast h1
      · have h2 : (t : ℝ) ≤ -1 := by linarith
        exact_mod_cast h2
    exact Set.finite_iUnion h_finite
  · convert sublinear_finite_cover (negBranchesUnion n h)
      (fun j N ↦ {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ N ∧ ∃ m : ℤ, h j (-(t : ℝ)) = (m : ℝ)})
      ?_ ?_ ?_ using 1
    · exact fun N ↦ Set.iUnion_subset fun j ↦
        Set.subset_iUnion
          (fun j ↦ {t : ℤ | (1 : ℝ) ≤ (-(t : ℝ)) ∧ (-(t : ℝ)) ≤ N ∧ ∃ m : ℤ, h j (-(t : ℝ)) = m}) j
    · intro j N
      apply Set.Finite.subset (Set.finite_Icc (-N : ℤ) (-1 : ℤ))
      intro t ht
      refine ⟨?_, ?_⟩
      · have h1 : (-N : ℝ) ≤ t := by linarith [ht.1, ht.2.1]
        exact_mod_cast h1
      · have h2 : (t : ℝ) ≤ -1 := by linarith [ht.1, ht.2.1]
        exact_mod_cast h2
    · exact fun j ↦ graph_integer_points_sublinear_neg (h j) k hk (hh_cd j) (hh_mono j) (hh_rate j)

/-
**Analytic package for a pure power branch `x ↦ c · x^r` (`r ∉ ℕ`).**

This is the model case of a real algebraic branch at infinity: a non-polynomial power
function. It supplies *exactly* the smoothness / strictly-monotone-decaying `k`-th
derivative structure required by `graph_integer_points_sublinear` (and hence packaged, for
the genuine algebraic branches, inside `large_root_branch_data`).

Concretely, for a nonzero constant `c`, a real exponent `r` that is **not** a natural number
(so no branch is a polynomial — the shadow of `P` having no rational root), and any
`k ≥ 2` with `r < k`, the function `f x = c · x^r` is `C^k` on `[1, ∞)`, its `k`-th
derivative
`iteratedDerivWithin k f [1,∞) x = c · (r)(r-1)⋯(r-k+1) · x^{r-k}`
is strictly monotone on `[1, ∞)` (the exponent `r - k < 0` and the falling factorial is
nonzero because `r ∉ ℕ`) and tends to `0` at `+∞`.

The key Mathlib inputs are `Real.iter_deriv_rpow_const` (closed form of the iterated
derivative of `x^r`) and `iteratedDerivWithin_eq_iteratedDeriv` (to transfer it to
`iteratedDerivWithin … (Ici 1)`).
-/
lemma rpow_mul_analytic_package (c r : ℝ) (k : ℕ)
    (_hk : 2 ≤ k) (hrk : r < (k : ℝ)) (hc : c ≠ 0)
    (hr : ∀ j : ℕ, r ≠ (j : ℝ)) :
    ContDiffOn ℝ k (fun x ↦ c * x ^ r) (Set.Ici (1 : ℝ)) ∧
    (StrictMonoOn (iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1)) (Set.Ici 1) ∨
      StrictAntiOn (iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1)) (Set.Ici 1)) ∧
    Filter.Tendsto (iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1)) Filter.atTop
      (nhds 0) := by
  constructor
  · refine ContDiffOn.mul contDiffOn_const ?_
    refine ContDiffOn.rpow contDiffOn_id contDiffOn_const <| ?_
    intro x hx
    linarith [Set.mem_Ici.mp hx]
  · constructor
    -- The `k`-th derivative of `f` is `c · (descPochhammer ℝ k).eval r · x^(r-k)`.
    · have h_deriv : ∀ x ∈ Set.Ici 1, iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1) x
          = c * (Polynomial.eval r (descPochhammer ℝ k)) * x ^ (r - k) := by
        intro x hx
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · have := @Real.iter_deriv_rpow_const r x k
          simp_all [mul_comm, mul_left_comm, iteratedDeriv_eq_iterate]
        · exact uniqueDiffOn_Ici _
        · exact ContDiffAt.mul contDiffAt_const
            (ContDiffAt.rpow contDiffAt_id contDiffAt_const <| by linarith [Set.mem_Ici.mp hx])
        · exact hx
      -- Since `c ≠ 0` and `r ∉ ℕ`, the factor `c · (descPochhammer ℝ k).eval r` is nonzero.
      have h_nonzero : c * (Polynomial.eval r (descPochhammer ℝ k)) ≠ 0 := by
        rw [descPochhammer_eval_eq_prod_range]
        exact mul_ne_zero hc <| Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero_of_ne <| hr i
      cases lt_or_gt_of_ne h_nonzero <;> simp_all [StrictMonoOn, StrictAntiOn]
      · exact Or.inl fun a ha b hb hab ↦ by rw [Real.rpow_lt_rpow_iff_of_neg] <;> linarith
      · exact Or.inr fun a ha b hb hab ↦ by rw [Real.rpow_lt_rpow_iff_of_neg] <;> linarith
    -- The `k`-th derivative of `f` is `c · (∏ i ∈ range k, (r - i)) · x^(r-k)`.
    · have h_deriv : ∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin k (fun x ↦ c * x ^ r) (Set.Ici 1) x
          = c * (∏ i ∈ Finset.range k, (r - i)) * x ^ (r - k) := by
        intro x hx
        convert iteratedDerivWithin_eq_iteratedDeriv _ _ _ using 1
        · simp [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]
          rw [descPochhammer_eval_eq_prod_range]
          ring
        · exact uniqueDiffOn_Ici _
        · exact ContDiffAt.mul contDiffAt_const (ContDiffAt.rpow contDiffAt_id contDiffAt_const <| by linarith [hx.out])
        · exact hx.out.le
      rw [Filter.tendsto_congr' (Filter.eventuallyEq_of_mem (Filter.Ioi_mem_atTop 1) h_deriv)]
      simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr hrk))

/-
**The pure power branch `x ↦ c·x^r` has a polynomial `k`-th-derivative decay rate**
(for `r < k`).  Its `k`-th derivative is `c·(descPochhammer r) · x^{r-k}`, so `|f⁽ᵏ⁾(x)| ≤
C₀·x^(-(k-r))` with `β = k - r > 0`.
-/
lemma rpow_mul_hasKDerivDecay (c r : ℝ) (k : ℕ) (_hk : 2 ≤ k) (hrk : r < (k : ℝ)) :
    HasKDerivDecay (fun x ↦ c * x ^ r) k := by
  refine ⟨|c * (Polynomial.eval r (descPochhammer ℝ k))|, (k : ℝ) - r, sub_pos.mpr hrk, fun x hx ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1)]
  · have h_deriv : iteratedDeriv k (fun x ↦ c * x ^ r) x
        = c * (Polynomial.eval r (descPochhammer ℝ k)) * x ^ (r - k) := by
      have := @Real.iter_deriv_rpow_const
      convert congr_arg (fun y ↦ c * y) (this r x k) using 1 <;> norm_num [mul_assoc, iteratedDeriv_eq_iterate]
    rw [h_deriv, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    ring_nf
    norm_num
  · exact ContDiffAt.mul contDiffAt_const (ContDiffAt.rpow contDiffAt_id contDiffAt_const <| by positivity)
  · exact hx

/-
**Analytic package from a sign-definite `(k+1)`-th derivative.**

A convenient reduction of the smoothness / strictly-monotone-decaying `k`-th derivative
package required by `graph_integer_points_sublinear` (and produced, for the genuine
algebraic branches, by `large_root_branch_data`).  Instead of checking strict monotonicity
of the `k`-th derivative directly, it suffices to exhibit a *sign-definite* `(k+1)`-th
derivative on the interior `(1, ∞)` (together with the `k`-th derivative tending to `0`):
strict positivity of `f^{(k+1)}` makes `f^{(k)}` strictly increasing, strict negativity
makes it strictly decreasing.  This is exactly the shape one gets for a real algebraic
branch, whose `(k+1)`-th derivative behaves like a nonzero constant times `x^{r-k-1}`.
-/
lemma analytic_package_of_kSucc_deriv (f : ℝ → ℝ) (k : ℕ) (_hk : 2 ≤ k)
    (hf : ContDiffOn ℝ (k + 1) f (Set.Ici (1 : ℝ)))
    (hsign : (∀ x ∈ Set.Ioi (1 : ℝ), 0 < iteratedDerivWithin (k + 1) f (Set.Ici 1) x) ∨
             (∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin (k + 1) f (Set.Ici 1) x < 0))
    (htend : Filter.Tendsto (iteratedDerivWithin k f (Set.Ici 1)) Filter.atTop (nhds 0)) :
    ContDiffOn ℝ k f (Set.Ici 1) ∧
    (StrictMonoOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) ∨
      StrictAntiOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1)) ∧
    Filter.Tendsto (iteratedDerivWithin k f (Set.Ici 1)) Filter.atTop (nhds 0) := by
  refine ⟨hf.of_le ?_, ?_, htend⟩
  · exact_mod_cast Nat.le_succ _
  · have hcont : ContinuousOn (iteratedDerivWithin k f (Set.Ici 1)) (Set.Ici 1) :=
      hf.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast Nat.le_succ k)
        (uniqueDiffOn_Ici _)
    have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ), deriv (iteratedDerivWithin k f (Set.Ici 1)) x =
        iteratedDerivWithin (k + 1) f (Set.Ici 1) x := by
      intro x hx
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    rcases hsign with hsign | hsign
    · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Ici 1) hcont ?_)
      intro x hx
      rw [interior_Ici] at hx
      rw [hderiv x hx]
      exact hsign x hx
    · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Ici 1) hcont ?_)
      intro x hx
      rw [interior_Ici] at hx
      rw [hderiv x hx]
      exact hsign x hx


end KLOS.HilbertQ

end
