/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauer.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Int.Star
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Rat.Star
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.ResolventConstruction

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Dörge–Bauer: algebraic infrastructure

Gauss-lemma irreducibility transfer, Cauchy root bound, coefficient bounds of monic
factors, finiteness of bad specializations for a fixed factor, and the sublinear-complement
lemma (`infinite_complement_of_sublinear_ncard`).
-/

open _root_.Polynomial

open ResolventConstruction


/-!
## Section 1: Gauss's Lemma — Irreducibility Transfer

Key results for transferring irreducibility between `R[X]` and `Frac(R)[X]`.
-/

/-- A monic irreducible polynomial over a GCD domain remains irreducible over the
fraction field. This is a consequence of Gauss's lemma: monic polynomials are primitive,
and primitive irreducible polynomials remain irreducible over the fraction field. -/
lemma irreducible_map_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {f : Polynomial R} (hf_monic : f.Monic) (hf_irr : Irreducible f) :
    Irreducible (f.map (algebraMap R K)) := by
  exact (hf_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map).mp hf_irr

/-- Over `ℚ[T]`, a monic irreducible polynomial `f ∈ ℚ[T][X]` remains irreducible when
viewed over `ℚ(T)[X]`. Here `ℚ(T) = FractionRing(ℚ[T])`.

This is the Gauss lemma in the specific form needed for HIT: the bivariate polynomial
`f(T, X)`, irreducible in `ℚ[T, X] = ℚ[T][X]`, remains irreducible when we allow
the `T`-coefficients to be rational functions. -/
lemma irreducible_over_ratFunc
    {f : Polynomial (Polynomial ℚ)} (hf_monic : f.Monic) (hf_irr : Irreducible f) :
    Irreducible (f.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) := by
  exact irreducible_map_fractionRing hf_monic hf_irr

/-!
## Section 2: Coprimality from Irreducibility

An irreducible polynomial over a field is coprime with any polynomial of strictly
smaller degree (that is nonzero).
-/

/-
An irreducible polynomial over a field is coprime with any nonzero polynomial of
strictly smaller degree. This is because an irreducible polynomial in a PID is prime,
and a prime cannot divide a nonzero polynomial of smaller degree.
-/
lemma Polynomial.Monic.isCoprime_of_irreducible_of_natDegree_lt {K : Type*} [Field K]
    {f g : Polynomial K} (hf_irr : Irreducible f) (hg_ne : g ≠ 0)
    (hdeg : g.natDegree < f.natDegree) :
    IsCoprime f g := by
  refine hf_irr.coprime_iff_not_dvd.2 fun h ↦ ?_
  exact Nat.not_lt_of_ge (Polynomial.natDegree_le_of_dvd h hg_ne) hdeg

/-
Consequence: the resultant of an irreducible polynomial with a nonzero polynomial
of strictly smaller degree is nonzero.
-/
lemma Polynomial.resultant_ne_zero_of_irreducible {K : Type*} [Field K]
    {f g : Polynomial K} (hf_irr : Irreducible f) (hg_ne : g ≠ 0)
    (hdeg : g.natDegree < f.natDegree) :
    Polynomial.resultant f g ≠ 0 := by
  have := Polynomial.Monic.isCoprime_of_irreducible_of_natDegree_lt hf_irr hg_ne hdeg
  obtain ⟨a, b, h⟩ := this
  contrapose! h
  rw [Polynomial.resultant_eq_zero_iff] at h
  exact fun h' ↦ h.2 ⟨a, b, h'⟩

/-!
## Section 3: Integer Factors of Monic Integer Polynomials (Gauss's Lemma for ℤ[X])

If `f ∈ ℤ[X]` is monic and `f = g · h` in `ℚ[X]` with `g, h` monic,
then `g, h ∈ ℤ[X]`.
-/

/-
A monic polynomial over ℤ that is a product of two monic polynomials over ℚ
must have both factors in ℤ[X]. This follows from Gauss's lemma: the product of
primitive polynomials is primitive, and monic polynomials are primitive.
-/
lemma monic_int_factor_of_monic_int_dvd {f : Polynomial ℤ} {g : Polynomial ℚ}
    (hf_monic : f.Monic)
    (hg_monic : g.Monic)
    (hg_dvd : g ∣ f.map (Int.castRingHom ℚ)) :
    ∃ g' : Polynomial ℤ, g'.Monic ∧ g'.map (Int.castRingHom ℚ) = g := by
  -- By Gauss's Lemma, since `g` is monic and divides `f` in `ℚ[X]`, there is a monic `g' ∈ ℤ[X]` with `g' = g`.
  obtain ⟨g', hg', hg'_monic⟩ : ∃ g' : Polynomial ℤ, g'.Monic ∧ g = g'.map (Int.castRingHom ℚ) := by
    have h_intg : ∀ c ∈ g.support, IsIntegral ℤ (g.coeff c) :=
      fun c _ ↦ isIntegral_coeff_of_dvd f g hf_monic hg_monic hg_dvd c
    have h_alg_int : ∀ c ∈ g.support, ∃ z : ℤ, g.coeff c = z := by
      intro c hc
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h_intg c hc)
      use z
      simp_all
    choose! z hz using h_alg_int
    refine ⟨∑ c ∈ g.support, z c • Polynomial.X ^ c, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some]
      any_goals exact g.natDegree
      · simp_all [Polynomial.Monic.def, Polynomial.leadingCoeff, Polynomial.natDegree]
        exact_mod_cast hz _ (by simp_all) |>.symm.trans hg_monic
      · rw [Polynomial.degree_eq_of_le_of_coeff_ne_zero] <;> norm_num
        · exact le_trans (Polynomial.degree_sum_le _ _)
            (Finset.sup_le fun x hx ↦ Polynomial.degree_C_mul_X_pow_le _ _ |> le_trans
              <| WithBot.coe_le_coe.mpr <| Polynomial.le_natDegree_of_mem_supp _ hx)
        · refine ⟨hg_monic.ne_zero, ?_⟩
          specialize hz (Polynomial.natDegree g)
          simp_all only [mem_support_iff, ne_eq, coeff_natDegree, Monic.leadingCoeff, one_ne_zero, not_false_eq_true,
            forall_const]
          apply Aesop.BuiltinRules.not_intro
          intro a
          simp_all only [Int.cast_zero, one_ne_zero]
    · ext
      simp_all only [mem_support_iff, ne_eq, zsmul_eq_mul, coeff_map, finset_sum_coeff, coeff_intCast_mul, Int.cast_eq,
        coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_not, eq_intCast, Int.cast_ite, Int.cast_zero]
      split
      next h => simp_all only
      next h =>
        apply hz
        simp_all only [not_false_eq_true]
  tauto

/-!
## Section 4: Root Bounds (Cauchy's Bound)

Every root of a monic polynomial `p(X) = Xⁿ + aₙ₋₁Xⁿ⁻¹ + ⋯ + a₀` over ℂ satisfies
`‖α‖ ≤ 1 + ∑ᵢ ‖aᵢ‖`.
-/

/-
**Cauchy's root bound**: Every root of a monic polynomial `p` over ℂ satisfies
`‖α‖ ≤ 1 + ∑ᵢ ‖p.coeff i‖` where the sum is over non-leading coefficients.
-/
lemma cauchy_root_bound {p : Polynomial ℂ} (hp : p.Monic) {α : ℂ} (hα : p.IsRoot α) :
    ‖α‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  by_cases hα_le_one : ‖α‖ ≤ 1
  · exact le_add_of_le_of_nonneg hα_le_one <| Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  · -- Since ‖α‖ > 1, we can divide both sides of the inequality by ‖α‖^{n-1} > 0: ‖α‖ ≤ ∑ᵢ ‖aᵢ‖ ≤ 1 + ∑ᵢ ‖aᵢ‖.
    have h_div : ‖α‖ ^ p.natDegree ≤ (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖α‖ ^ (p.natDegree - 1) := by
      have h_eq : ‖α‖ ^ p.natDegree = ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * α ^ i‖ := by
        simp_all [Polynomial.eval_eq_sum_range]
        simp_all [Finset.sum_range_succ]
        rw [eq_neg_of_add_eq_zero_left hα, norm_neg, norm_pow]
      rw [h_eq]
      refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      simpa [abs_mul] using mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
        (by positivity)
    rcases n : p.natDegree with (_ | n) <;> simp_all [pow_succ']
    nlinarith [pow_pos (zero_lt_one.trans hα_le_one) ‹_›]

/-
A simpler form of Cauchy's bound using the maximum coefficient.
-/
lemma cauchy_root_bound_max {p : Polynomial ℂ} (hp : p.Monic) {α : ℂ} (hα : p.IsRoot α)
    (_hd : 1 ≤ p.natDegree)
    {B : ℝ} (hB : ∀ i, i < p.natDegree → ‖p.coeff i‖ ≤ B) :
    ‖α‖ ≤ 1 + p.natDegree * B := by
  -- Apply Cauchy's bound to get ‖α‖ ≤ 1 + ∑ i ∈ range n, ‖p.coeff i‖.
  have h_cauchy : ‖α‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
    exact cauchy_root_bound hp hα
  exact h_cauchy.trans
    (by simpa using Finset.sum_le_sum fun i (hi : i ∈ Finset.range p.natDegree) ↦ hB i (Finset.mem_range.mp hi))

/-!
## Section 5: Coefficient Bounds for Factors

If `g` is a monic factor of a monic polynomial `f` over ℂ, and all roots of `f` have
absolute value at most `B`, then the coefficients of `g` satisfy
`‖gᵢ‖ ≤ (k choose i) · Bⁱ` where `k = deg g`.
-/

/-
Coefficients of a monic polynomial are elementary symmetric functions of its roots,
hence bounded by binomial coefficients times the root bound.

More precisely, if `g = ∏ᵢ (X - αᵢ)` with `‖αᵢ‖ ≤ B`, then
`‖coeff g j‖ ≤ (k choose (k - j)) · B^(k - j)` for `j < k = deg g`.
-/
lemma factor_coeff_bound {g : Polynomial ℂ} (hg : g.Monic) (k : ℕ) (hk : g.natDegree = k)
    {B : ℝ} (hB : 0 ≤ B)
    (hroots : ∀ α : ℂ, g.IsRoot α → ‖α‖ ≤ B)
    (j : ℕ) (hj : j < k) :
    ‖g.coeff j‖ ≤ (k.choose (k - j)) * B ^ (k - j) := by
  obtain ⟨l, hl⟩ :
      ∃ l : List ℂ, l.length = k ∧ g = List.prod (List.map (fun α ↦ Polynomial.X - Polynomial.C α) l) := by
    have h_factor :
        ∃ l : Multiset ℂ, l.card = k ∧ g = Multiset.prod (Multiset.map (fun α ↦ Polynomial.X - Polynomial.C α) l) := by
      use g.roots
      have := Polynomial.Splits.natDegree_eq_card_roots (show g.Splits from ?_)
      · refine ⟨this ▸ hk, ?_⟩
        nth_rw 1 [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg]
        omega
      · exact IsAlgClosed.splits g
    obtain ⟨l, hl₁, hl₂⟩ := h_factor
    refine ⟨l.toList, ?_, ?_⟩
    · simpa using hl₁
    · simpa using hl₂
  -- By Vieta's formulas, the coefficient of `X^j` in `g` is `(-1)^(k-j) · σ_(k-j)(α₁, …, α_k)`, where `σ_(k-j)` is the `(k-j)`-th elementary symmetric polynomial.
  have h_vieta : g.coeff j = (-1) ^ (k - j) *
      Multiset.sum (Multiset.map (fun s ↦ Multiset.prod s)
        (Multiset.powersetCard (k - j) (Multiset.ofList l))) := by
    have h_coeff : g.coeff j =
        Polynomial.coeff
          (Multiset.prod (Multiset.map (fun α ↦ Polynomial.X - Polynomial.C α) (Multiset.ofList l))) j := by
      simp_all
    rw [h_coeff, Multiset.prod_X_sub_C_coeff]
    · simp [hl.1, Multiset.esymm]
    · simpa [hl.1] using hj.le
  -- Since `|αᵢ| ≤ B` for all `i`, we have `|σ_(k-j)| ≤ (k choose (k-j)) · B^(k-j)`.
  have h_prod_bound : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≤ B) → ‖Multiset.prod s‖ ≤ B ^ Multiset.card s := by
    intros s hs
    induction s using Multiset.induction <;> norm_num at *
    simpa only [pow_succ'] using
      mul_le_mul hs.1
        (by
          apply_assumption
          tauto) (by positivity) (by positivity)
  have h_subset_bound : ∀ s ∈ Multiset.powersetCard (k - j) (Multiset.ofList l),
      ‖Multiset.prod s‖ ≤ B ^ (k - j) := by
    intros s hs
    specialize h_prod_bound s
    simp_all [Multiset.mem_powersetCard]
    refine h_prod_bound fun α hα ↦ hroots α ?_
    rw [Polynomial.eval_list_prod]
    simp_all [List.prod_eq_zero_iff, sub_eq_zero]
    exact Multiset.mem_of_le hs.1 hα
  have h_sum_bound :
      ‖Multiset.sum (Multiset.map (fun s ↦ Multiset.prod s)
        (Multiset.powersetCard (k - j) (Multiset.ofList l)))‖ ≤ (Nat.choose k (k - j)) * B ^ (k - j) := by
    refine le_trans (norm_multiset_sum_le _) ?_
    have h1 := Multiset.sum_le_card_nsmul
      (Multiset.map (fun x => ‖x‖) (Multiset.map (fun s ↦ Multiset.prod s)
        (Multiset.powersetCard (k - j) (Multiset.ofList l)))) (B ^ (k - j)) (by
      intro x hx
      simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact h_subset_bound s hs)
    refine h1.trans (le_of_eq ?_)
    simp [Multiset.card_powersetCard, hl.1]
  simp_all

/-!
## Section 6: Finite Polynomial Root Counting

A nonzero polynomial in one variable has finitely many roots. This extends to
counting integer roots and projections of polynomial curves.
-/

/-
A nonzero polynomial over ℚ has finitely many rational roots.
-/
lemma Polynomial.finite_roots_rat {p : Polynomial ℚ} (hp : p ≠ 0) :
    Set.Finite {x : ℚ | p.IsRoot x} := by
  exact p.roots.toFinset.finite_toSet.subset fun x hx ↦ by simp_all

/-
A nonzero polynomial over ℤ (viewed as a polynomial in one variable) has at most
`natDegree` integer roots.
-/
lemma int_roots_bounded {p : Polynomial ℤ} (hp : p ≠ 0) :
    Set.Finite {x : ℤ | (p.map (Int.castRingHom ℚ)).IsRoot (x : ℚ)} := by
  refine Set.Finite.of_finite_image (f := fun x : ℤ ↦ (x : ℚ)) ?_ ?_
  · refine Set.Finite.subset
      (p.map (Int.castRingHom ℚ) |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet) ?_
    norm_num [Set.subset_def]
    exact fun a ha ↦ ⟨by rw [Polynomial.map_eq_zero_iff] <;> (first | (intro a_1; subst a_1; simp_all only [ne_eq, not_true_eq_false]) | (intro a₁ a₂ a_1; simp_all only [ne_eq, eq_intCast, Int.cast_inj])), ha⟩
  · simp

/-
For a fixed monic polynomial `g ∈ ℤ[X]` of degree `k` and a polynomial
`f ∈ ℚ[T][X]` irreducible over `ℚ(T)`, the set of integers `t` for which
`g ∣ f(t, X)` is finite.

This is because the condition `g ∣ f(t, X)` translates to `k` polynomial
equations in `t`, and since `f` is irreducible (hence `g` does not divide `f`
over `ℚ(T)`), at least one of these equations is nonzero.
-/
lemma finite_specializations_for_fixed_factor
    {f : Polynomial (Polynomial ℚ)} {g : Polynomial ℤ}
    (hf_irr : Irreducible f) (hf_monic : f.Monic)
    (hg_monic : g.Monic) (hg_deg : 0 < g.natDegree) (hg_lt : g.natDegree < f.natDegree) :
    Set.Finite {t : ℤ | (g.map (Int.castRingHom ℚ)) ∣
      f.map (Polynomial.evalRingHom (↑t : ℚ))} := by
  -- Polynomial division gives `q(T, X)` and a remainder `r(T, X)` with `f(T, X) = g(X) q(T, X) + r(T, X)` and `deg_X r < deg g = k`.
  obtain ⟨q, r, hr⟩ :
      ∃ q r : Polynomial ℚ[X], f = g.map (algebraMap ℤ (Polynomial ℚ)) * q + r ∧ r.degree < g.natDegree := by
    refine ⟨f /ₘ (g.map (algebraMap ℤ ℚ[X])), f %ₘ (g.map (algebraMap ℤ ℚ[X])), ?_, ?_⟩
    · rw [add_comm, Polynomial.modByMonic_add_div f _]
    · convert Polynomial.degree_modByMonic_lt f _
      · rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero, Polynomial.degree_eq_natDegree]
        · simp_all only [ne_eq]
          apply Aesop.BuiltinRules.not_intro
          intro a
          subst a
          simp_all only [not_monic_zero]
        · simp_all only [algebraMap_int_eq, Monic.leadingCoeff, eq_intCast, Int.cast_one, ne_eq, one_ne_zero, not_false_eq_true]
      · exact hg_monic.map _
  -- Since `g` does not divide `f` over `ℚ(T)`, the remainder `r` must be nonzero.
  have hr_nonzero : r ≠ 0 := by
    contrapose! hg_lt
    simp_all
    rw [irreducible_mul_iff] at hf_irr
    rcases hf_irr with (⟨hg₁, hg₂⟩ | ⟨hg₁, hg₂⟩) <;>
      have := Polynomial.natDegree_eq_zero_of_isUnit hg₂ <;> simp_all
    rw [Polynomial.natDegree_mul']
    · simp [hg_monic.natDegree_map, this]
    · rw [← Polynomial.leadingCoeff_mul, hf_monic.leadingCoeff]
      exact one_ne_zero
  -- The condition `g(X) ∣ f(t, X)` is equivalent to `r(t, X) = 0`.
  have h_equiv : ∀ t : ℤ, (g.map (Int.castRingHom ℚ)) ∣ (f.map (evalRingHom (t : ℚ))) ↔
      ∀ j < g.natDegree, Polynomial.eval (t : ℚ) (r.coeff j) = 0 := by
    intro t
    constructor
    · intro h_div
      have h_r_zero : (r.map (evalRingHom (t : ℚ))) = 0 := by
        have h_r_dvd : (g.map (Int.castRingHom ℚ)) ∣ (r.map (evalRingHom (t : ℚ))) := by
          simp_all
          convert dvd_sub h_div
            (dvd_mul_right (map (Int.castRingHom ℚ) g) (map (evalRingHom (t : ℚ)) q)) using 1
          ring_nf!
          simp [mul_comm, Polynomial.map_map]
          rw [sub_eq_zero, mul_comm]
          congr
          ext
          simp
        refine Polynomial.eq_zero_of_dvd_of_degree_lt h_r_dvd ?_
        refine lt_of_le_of_lt (b := ↑(Polynomial.natDegree r)) ?_ ?_
        · exact le_trans (Polynomial.degree_map_le) (Polynomial.degree_le_natDegree)
        · rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero] <;> norm_num [hg_monic]
          exact_mod_cast Polynomial.natDegree_lt_iff_degree_lt (by trivial) |>.2 hr.2
      simp_all [Polynomial.ext_iff]
    · intro h
      have h_r_zero : (r.map (evalRingHom (t : ℚ))) = 0 := by
        ext j
        by_cases hj : j < g.natDegree <;> simp_all
        rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr.2 (WithBot.coe_le_coe.mpr hj)),
          Polynomial.eval_zero]
      simp_all [Polynomial.map_map]
      have hcomp : (evalRingHom (t : ℚ) |> RingHom.comp <| Int.castRingHom ℚ[X]) = (Int.castRingHom ℚ) := by
        ext
        simp
      have hcomp' : (evalRingHom (t : ℚ)).comp (algebraMap ℤ ℚ[X]) = Int.castRingHom ℚ := by
        ext
        simp
      rw [hcomp']
      exact dvd_mul_right _ _
  -- Since `r` is nonzero, some `j < g.natDegree` has `r.coeff j ≠ 0`.
  obtain ⟨j, hj_lt, hj_nonzero⟩ : ∃ j < g.natDegree, r.coeff j ≠ 0 := by
    contrapose! hr_nonzero
    ext j
    by_cases hj : j < g.natDegree <;> simp_all [Polynomial.coeff_eq_zero_of_degree_lt]
    rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr.2 (WithBot.coe_le_coe.mpr hj)),
      Polynomial.coeff_zero]
  refine Set.Finite.subset
    (r.coeff j |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet
      |> Set.Finite.image (fun x : ℚ ↦ ⌊x⌋)) ?_
  intro t ht
  specialize h_equiv t
  refine ⟨(t : ℚ), ?_, Int.floor_intCast t⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq]
  exact ⟨hj_nonzero, h_equiv.mp ht j hj_lt⟩

/-!
## Section 7: The Dörge Counting Estimate

The heart of the Dörge–Bauer proof: for a monic irreducible `f ∈ ℚ[T][X]`, the
number of integers `t ∈ [-N, N]` for which `f(t, X)` has a monic factor of degree `k`
is bounded sublinearly in `N`.

The argument combines:
1. Root bounds → coefficient bounds on factors
2. Each fixed factor occurs for finitely many `t`
3. The number of possible factors for `t ∈ [-N, N]` grows sublinearly
-/

/-- The set of monic integer polynomials of degree `k` with all coefficients bounded
by `B` in absolute value. -/
def boundedMonicPolys (k : ℕ) (B : ℤ) : Set (Polynomial ℤ) :=
  {g : Polynomial ℤ | g.Monic ∧ g.natDegree = k ∧
    ∀ i, i < k → |g.coeff i| ≤ B}

/-
The set of bounded monic polynomials is finite.
-/
lemma finite_boundedMonicPolys (k : ℕ) (B : ℤ) :
    Set.Finite (boundedMonicPolys k B) := by
  refine Set.Finite.subset ?_
    (show boundedMonicPolys k B ⊆
        { g : Polynomial ℤ | ∃ c : Fin k → ℤ, g = Polynomial.monomial k 1 +
          ∑ i : Fin k, Polynomial.monomial i (c i) ∧ ∀ i : Fin k, |c i| ≤ B } from ?_)
  · refine Set.Finite.subset
      (Set.toFinite (Finset.image (fun c : Fin k → ℤ ↦ (monomial k) 1 +
        ∑ i : Fin k, (monomial i) (c i)) (Finset.Icc (-B • 1) (B • 1)))) ?_
    intro g hg
    obtain ⟨c, rfl, hc⟩ := hg
    refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩
    simp [Pi.le_def, abs_le] at *
    simp_all
  · intro g hg
    refine ⟨fun i ↦ g.coeff i, ?_, ?_⟩ <;> have := hg.2.1 <;> simp_all [← Polynomial.C_mul_X_pow_eq_monomial]
    · conv_lhs => rw [g.as_sum_range_C_mul_X_pow]
      simp [this, Finset.sum_range, Fin.sum_univ_castSucc]
      rw [add_comm, ← this, hg.1.coeff_natDegree]
      norm_num
    · exact fun i ↦ hg.2.2 _ (Fin.is_lt i)

/-!
## Section 7: The Dörge Density Estimate

The heart of the Dörge–Bauer proof: for a monic irreducible `f ∈ ℚ[T][X]`, the
number of integers `t ∈ [-N, N]` for which `f(t, X)` has a monic factor of degree `k`
is bounded sublinearly in `N`. This section provides the key intermediate results.
-/

/-
If a subset `S ⊆ ℤ` grows sublinearly (i.e., `|S ∩ [-N, N]| ≤ C · N^α` with `α < 1`),
then the complement `Sᶜ` is infinite.

The proof is by contradiction: if `Sᶜ` were finite with `m` elements, then for large `N`,
`|S ∩ [-N, N]| ≥ 2N + 1 - m`, which exceeds `C · N^α` for `N` large enough.
-/
lemma infinite_complement_of_sublinear_ncard {S : Set ℤ} {C : ℝ} {α : ℝ}
    (_hC : 0 < C) (hα : α < 1)
    (hS : ∀ N : ℕ, 0 < N →
      (Set.ncard (S ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α) :
    Set.Infinite Sᶜ := by
  by_contra h
  -- If Sᶜ is finite, then for large N, |S ∩ [-N, N]| ≥ 2N + 1 - m.
  obtain ⟨m, hm⟩ :
      ∃ m : ℕ, ∀ N : ℕ, 0 < N → (S ∩ Set.Icc (-N : ℤ) N).ncard ≥ (2 * N + 1) - m := by
    -- Since Sᶜ is finite, let m be its cardinality.
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Set.ncard (Sᶜ) := by
      exact ⟨_, rfl⟩
    -- For any N ≥ 1, the set S ∩ [-N, N] contains all but m elements of ℤ.
    use m
    intro N hN_pos
    have h_card :
        (S ∩ Set.Icc (-N : ℤ) N).ncard + (Sᶜ ∩ Set.Icc (-N : ℤ) N).ncard = 2 * N + 1 := by
      rw [← Set.ncard_union_eq]
      · rw [show S ∩ Set.Icc (-N : ℤ) N ∪ Sᶜ ∩ Set.Icc (-N : ℤ) N = Set.Icc (-N : ℤ) N by
          ext x
          by_cases hx : x ∈ S <;> simp_all]
        norm_num [Set.ncard_eq_toFinset_card']
        ring_nf
        norm_cast
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.1 hx₁.1
    simp at *
    have hsub : Set.ncard (Sᶜ ∩ Set.Icc (-N : ℤ) N) ≤ m := by
      rw [hm]
      exact Set.ncard_le_ncard (fun x hx ↦ hx.1) h
    linarith
  -- Choose N large enough such that 2N + 1 - m > C * N^α.
  obtain ⟨N, hN⟩ :
      ∃ N : ℕ, 0 < N ∧ (2 * N + 1 - m : ℝ) > C * N ^ α := by
    -- Since `α < 1`, we have `C · N^α / N → 0` as `N → ∞`.
    have h_lim :
        Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ α / (N : ℝ)) Filter.atTop (nhds 0) := by
      have h_lim_sub : Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (α - 1)) Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_rpow_neg_atTop (by linarith : 0 < - (α - 1)) |> Filter.Tendsto.comp
            <| tendsto_natCast_atTop_atTop)
      refine h_lim_sub.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      rw [Real.rpow_sub_one (by positivity)]
      ring
    have := h_lim.eventually (gt_mem_nhds <| show 0 < 1 / 2 by norm_num)
    rw [Filter.eventually_atTop] at this
    rcases this with ⟨N, hN⟩
    refine ⟨N + m + 1, by positivity, ?_⟩
    have := hN (N + m + 1) (by linarith)
    rw [div_lt_iff₀ (by positivity)] at this
    push_cast at *
    linarith
  specialize hm N hN.1
  rw [ge_iff_le, tsub_le_iff_right] at hm
  have hnc : (2 * N + 1 : ℝ) ≤ (S ∩ Set.Icc (-N : ℤ) N |> Set.ncard : ℝ) + m := by
    exact_mod_cast hm
  linarith [hS N hN.1]


end KLOS.HilbertQ

end
