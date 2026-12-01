/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauerBranches.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/


module

public import Mathlib.Tactic.Cases
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauer

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Reflection, tail extensions and asymptotics for Dörge–Bauer branches

This file contains the reflection `T ↦ -T` of the base ring `ℤ[T]`, the model branch
`dummyBranch` (`x ↦ √x`), extension of functions from a tail to `[1, ∞)`, and the
asymptotic-derivative analytic package.
-/

open _root_.Polynomial ResolventConstruction


/-!
### Decomposition of `large_root_branch_data`

* `reflectT` and its four algebraic lemmas reduce the `-∞` direction to the `+∞`
  direction: `(reflectT P)(s, Y) = P(-s, Y)`, and monicity / `Y`-degree / the
  no-`ℚ(T)`-root hypothesis are all preserved.
* `dummyBranch` (the model branch `x ↦ √x`) carries the full analytic package for every
  `k ≥ 2`; it is used to pad the two branch families to a common size.
* `real_branches_sign_deriv_pos` is the *reduced analytic core*: it only has to produce
  the `+∞` branches together with a **sign-definite `(k+1)`-th derivative** (plus the
  `k`-th derivative tending to `0`) — the shape that `analytic_package_of_kSucc_deriv`
  turns into the strictly-monotone-decaying package.  It is stated `∀ k ≥ k₀` so that the
  `g`- and `h`-families can later be forced onto a common derivative order `k`.
* `branch_data_pos` assembles the full `+∞` package from the core via
  `analytic_package_of_kSucc_deriv`.
* `large_root_branch_data` finally glues the `+∞` package of `P` (the `g`'s) and the
  `+∞` package of `reflectT P` (the `h`'s), padding with `dummyBranch`. -/

/-- Reflection `T ↦ -T` of the base ring `ℤ[T]`, lifted coefficientwise to `ℤ[T][Y]`.
It satisfies `(reflectT P)(s, Y) = P(-s, Y)` (see `reflectT_evalRingHom`), which lets the
`-∞` branch analysis be reduced to the `+∞` analysis. -/
noncomputable def reflectT (P : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  P.map (Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).toRingHom

/-- Evaluating the reflected polynomial at `T := s` is the same as evaluating the original
at `T := -s`. -/
lemma reflectT_evalRingHom (P : Polynomial (Polynomial ℤ)) (s : ℤ) :
    (reflectT P).map (Polynomial.evalRingHom s) = P.map (Polynomial.evalRingHom (-s)) := by
  rw [reflectT, Polynomial.map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro n
    simp
  · simp

/-- Reflection preserves monicity in `Y`. -/
lemma reflectT_monic {P : Polynomial (Polynomial ℤ)} (hP : P.Monic) : (reflectT P).Monic :=
  hP.map _

/-- Reflection preserves the `Y`-degree. -/
lemma reflectT_natDegree (P : Polynomial (Polynomial ℤ)) :
    (reflectT P).natDegree = P.natDegree := by
  rw [reflectT]
  apply natDegree_map_eq_of_injective
  have hinv : ∀ p : Polynomial ℤ,
      (Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).toRingHom
        ((Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).toRingHom p) = p := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a _ => simp
  exact Function.LeftInverse.injective hinv

/-
Reflection preserves the "no root in `ℚ(T)`" hypothesis.
-/
lemma reflectT_no_root {P : Polynomial (Polynomial ℤ)}
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∀ a : FractionRing (Polynomial ℚ), ¬ ((reflectT P).map toRatFunc).IsRoot a := by
  -- Choose any `a` in the fraction field of `ℚ[X]`.
  intro a
  by_contra h_contra
  -- Let's obtain the ℚ[T]-automorphism `hσ` induced by `X ↦ -X`.
  obtain ⟨hσ, hσ_inv⟩ : ∃ hσ : Polynomial ℚ ≃+* Polynomial ℚ, ∀ p : Polynomial ℚ, hσ p = p.comp (-Polynomial.X) := by
    refine ⟨{ toFun := fun p ↦ p.comp (-Polynomial.X)
              invFun := fun p ↦ p.comp (-Polynomial.X)
              left_inv := ?_
              right_inv := ?_
              map_mul' := ?_
              map_add' := ?_ }, ?_⟩
    · intro p
      simp [Polynomial.comp_assoc]
    · intro p
      simp [Polynomial.comp_assoc]
    · intro p q
      simp [Polynomial.mul_comp]
    · intro p q
      simp [Polynomial.add_comp]
    · intro p
      rfl
  -- Let's obtain the automorphism `τ` of the fraction field `K` induced by `hσ`.
  obtain ⟨τ, hτ⟩ :
      ∃ τ : FractionRing (Polynomial ℚ) ≃+* FractionRing (Polynomial ℚ),
        ∀ p : Polynomial ℚ,
          τ (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p) =
            algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (hσ p) :=
    ⟨IsFractionRing.ringEquivOfRingEquiv hσ, fun p ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap hσ p⟩
  -- The commutation `τ.toRingHom.comp toRatFunc = toRatFunc.comp σ`.
  have h_comm :
      τ.toRingHom.comp toRatFunc = toRatFunc.comp (Polynomial.aeval (-Polynomial.X : Polynomial ℤ)).toRingHom := by
    ext
    · simp [toRatFunc]
    · convert hτ (Polynomial.X) using 1
      · simp [toRatFunc]
      · simp [toRatFunc, hσ_inv]
  -- Rewrite `(reflectT P).map toRatFunc = P.map (τ.toRingHom.comp toRatFunc)`.
  have h_map : (reflectT P).map toRatFunc = P.map (τ.toRingHom.comp toRatFunc) := by
    unfold reflectT
    simp_all only [IsRoot.def, RingEquiv.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe]
    ext n : 1
    simp_all only [coeff_map, RingHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
  -- Rewrite `(P.map (τ.toRingHom.comp toRatFunc)).eval a = τ ((P.map toRatFunc).eval (τ.symm a))`.
  have h_eval : (P.map (τ.toRingHom.comp toRatFunc)).eval a = τ ((P.map toRatFunc).eval (τ.symm a)) := by
    simp [Polynomial.eval_map]
    simp [Polynomial.eval₂_eq_sum_range]
  simp_all [Polynomial.IsRoot]

/-- A fixed model branch `x ↦ √x` used to pad the two branch families to a common size.
It carries the full analytic package for every `k ≥ 2`. -/
noncomputable def dummyBranch : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ)

/-- The model branch `x ↦ √x` has the strictly-monotone-decaying `k`-th derivative
package for every `k ≥ 2`.  Immediate from `rpow_mul_analytic_package` with `c = 1`,
`r = 1/2`. -/
lemma dummyBranch_package (k : ℕ) (hk : 2 ≤ k) :
    ContDiffOn ℝ k dummyBranch (Set.Ici (1 : ℝ)) ∧
    (StrictMonoOn (iteratedDerivWithin k dummyBranch (Set.Ici 1)) (Set.Ici 1) ∨
      StrictAntiOn (iteratedDerivWithin k dummyBranch (Set.Ici 1)) (Set.Ici 1)) ∧
    Filter.Tendsto (iteratedDerivWithin k dummyBranch (Set.Ici 1)) Filter.atTop (nhds 0) ∧
    HasKDerivDecay dummyBranch k := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := rpow_mul_analytic_package 1 (1 / 2) k hk
    (by linarith) (by norm_num)
    (by
      intro j hj
      have h1 : (1 : ℝ) = 2 * j := by linarith
      have h2 : (1 : ℤ) = 2 * j := by exact_mod_cast h1
      omega)
  have hrate := rpow_mul_hasKDerivDecay 1 (1 / 2) k hk (by linarith)
  have hfun : (fun x : ℝ ↦ (1 : ℝ) * x ^ (1 / 2 : ℝ)) = dummyBranch := by
    funext x
    simp [dummyBranch, one_mul]
  rw [hfun] at h hrate
  exact ⟨h.1, h.2.1, h.2.2, hrate⟩

/-- **Witness that the `∀ k`-uniform branch statement is unattainable.**

For the branch `φ(x) = x^{4/3} + x^{1/3}` of `P = Y³ - T·(T+1)³` (see the discussion in
`real_branches_sign_deriv_pos`), the third derivative
`φ'''(x) = (2/27)·x^{-8/3}·(5 - 4x)` is **positive** at `x = 11/10 > 1` and **negative**
at `x = 2`, so `φ'''` is not sign-definite on `(1,∞)`.  Since covering forces any branch
function to agree with `φ` at the integer roots (`t = s³ ↦ s⁴ + s = φ(t)`), no single
family can have a sign-definite `(k+1)`-th derivative on all of `(1,∞)` for `k = 2`; the
sign-change threshold only grows with `k`.  This is what makes the per-`k` choice of `T₀`
and `g` in `real_branches_sign_deriv_pos` necessary. -/
lemma dorge_branch_third_deriv_sign_change :
    (0 < iteratedDeriv 3 (fun x : ℝ ↦ x ^ (4/3:ℝ) + x ^ (1/3:ℝ)) (11/10)) ∧
      iteratedDeriv 3 (fun x : ℝ ↦ x ^ (4/3:ℝ) + x ^ (1/3:ℝ)) 2 < 0 := by
  have hcd : ∀ (r : ℝ) (x : ℝ), 0 < x → ContDiffAt ℝ 3 (fun x : ℝ ↦ x ^ r) x := by
    intro r x hx
    exact Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)
  have key : ∀ x : ℝ, 0 < x →
      iteratedDeriv 3 (fun x : ℝ ↦ x ^ (4/3:ℝ) + x ^ (1/3:ℝ)) x
        = x ^ (-(8:ℝ)/3) * ((2/27) * (5 - 4*x)) := by
    intro x hx
    rw [show (fun x : ℝ ↦ x ^ (4/3:ℝ) + x ^ (1/3:ℝ))
          = (fun x : ℝ ↦ x ^ (4/3:ℝ)) + (fun x : ℝ ↦ x ^ (1/3:ℝ)) from rfl]
    rw [iteratedDeriv_add (hcd _ x hx) (hcd _ x hx)]
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        Real.iter_deriv_rpow_const, Real.iter_deriv_rpow_const,
        descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range]
    have he1 : ((4:ℝ)/3 - (3:ℕ)) = -(8:ℝ)/3 + 1 := by
      push_cast
      ring
    have h1 : x ^ ((4:ℝ)/3 - (3:ℕ)) = x ^ (-(8:ℝ)/3) * x := by
      rw [he1, Real.rpow_add hx, Real.rpow_one]
    have he2 : ((1:ℝ)/3 - (3:ℕ)) = -(8:ℝ)/3 := by
      push_cast
      ring
    have h2 : x ^ ((1:ℝ)/3 - (3:ℕ)) = x ^ (-(8:ℝ)/3) := by
      rw [he2]
    rw [h1, h2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [key _ (by norm_num)]
    apply mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    norm_num
  · rw [key _ (by norm_num)]
    apply mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by norm_num) _)
    norm_num

/-
**Finite-order gluing.**  If `f` is `C^n` on `[c,∞)` and all its within-derivatives up
to order `n` vanish at the endpoint `c`, then extending `f` by `0` to the left of `c` gives a
globally `C^n` function on `ℝ`.  Proved by induction on `n`, differentiating the extension
and recognising its derivative as the extension-by-zero of `derivWithin f (Ici c)`.
-/
lemma contDiff_extend_by_zero {n : ℕ} {c : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Ici c))
    (hvanish : ∀ j ≤ n, iteratedDerivWithin j f (Set.Ici c) c = 0) :
    ContDiff ℝ n (fun x ↦ if c ≤ x then f x else 0) := by
  induction' n with n ih generalizing f c
  · simp_all [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = c
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have := Metric.continuousOn_iff.mp hf c (by norm_num) ε hε
      simp_all [dist_eq_norm]
      obtain ⟨δ, hδ, H⟩ := this
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      split_ifs <;> simp [*]
    · by_cases hx' : x < c
      · exact ContinuousAt.congr (continuousAt_const)
          (Filter.EventuallyEq.symm <|
            Filter.eventuallyEq_of_mem (Iio_mem_nhds hx') fun y hy ↦ if_neg hy.out.not_ge)
      · have hlt : c < x := lt_of_le_of_ne (le_of_not_gt hx') (Ne.symm hx)
        exact ContinuousAt.congr (hf.continuousAt <| Ici_mem_nhds hlt)
          (Filter.EventuallyEq.symm <| Filter.eventuallyEq_of_mem (Ioi_mem_nhds hlt) fun y hy ↦ if_pos hy.out.le)
  · have h_deriv :
        ∀ x, HasDerivAt (fun x ↦ if c ≤ x then f x else 0) (if c ≤ x then derivWithin f (Set.Ici c) x else 0) x := by
      intro x
      by_cases hx : c ≤ x
      · by_cases hx' : x = c
        · have hdz_f : HasDerivWithinAt f 0 (Set.Ici c) c := by
            have hdz_dw : derivWithin f (Set.Ici c) c = 0 := by
              simpa using hvanish 1 (by linarith)
            have hdz_diff : DifferentiableWithinAt ℝ f (Set.Ici c) c :=
              hf.differentiableOn (by norm_num) c (by norm_num)
            rw [← hdz_dw]
            exact hdz_diff.hasDerivWithinAt
          have hdz_Ici : HasDerivWithinAt (fun x ↦ if c ≤ x then f x else 0) 0 (Set.Ici c) c := by
            apply hdz_f.congr (fun x hx ↦ by simp_all)
            simp
          have hdz_Iic : HasDerivWithinAt (fun x ↦ if c ≤ x then f x else 0) 0 (Set.Iic c) c := by
            rw [hasDerivWithinAt_iff_tendsto] at *
            rw [Metric.tendsto_nhdsWithin_nhds] at *
            intro ε hε
            use 1
            norm_num
            intro x hx₁ hx₂
            split_ifs <;> norm_num at *
            · norm_num [show x = c by linarith]
              linarith
            · specialize hvanish 0
              simp_all
          have hdz_union : HasDerivWithinAt (fun x ↦ if c ≤ x then f x else 0) 0 (Set.Ici c ∪ Set.Iic c) c :=
            HasDerivWithinAt.union hdz_Ici hdz_Iic
          have hnhds : Set.Ici c ∪ Set.Iic c ∈ nhds c := by
            rw [show Set.Ici c ∪ Set.Iic c = Set.univ from by ext y; simp [le_total]]
            exact Filter.univ_mem
          have hD := hdz_union.hasDerivAt hnhds
          rw [hx', if_pos le_rfl, hdz_f.derivWithin (uniqueDiffOn_Ici c c <| by norm_num)]
          exact hD
        · have hlt : c < x := lt_of_le_of_ne hx <| Ne.symm hx'
          rw [if_pos hx, derivWithin_of_mem_nhds (Ici_mem_nhds hlt)]
          exact HasDerivAt.congr_of_eventuallyEq
            ((hf.differentiableOn (by norm_num)).hasDerivAt (Ici_mem_nhds hlt))
            (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hlt) fun y hy ↦ if_pos hy.out.le)
      · exact HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const _ _)
          (Filter.eventuallyEq_of_mem (Iio_mem_nhds (lt_of_not_ge hx)) fun y hy ↦ if_neg hy.out.not_ge)
          |> HasDerivAt.congr_deriv <| by simp_all
    have := @ih c (derivWithin f (Set.Ici c)) ?_ ?_ <;> simp_all
    · rw [contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (h_deriv x).differentiableAt, ?_, ?_⟩
      · tauto
      · rw [show deriv _ = _ from funext fun x ↦ HasDerivAt.deriv (h_deriv x)]
        exact this
    · exact hf.derivWithin (uniqueDiffOn_Ici c) (by trivial)
    · intro j hj
      specialize hvanish (j + 1) (by linarith)
      simp_all [iteratedDerivWithin_succ']

lemma deriv_taylor_step (m : ℕ) (c : ℝ) (b : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    deriv (fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (Nat.descFactorial j k : ℝ) * (x - c) ^ (j - k)) x
      = ∑ j ∈ Finset.range (m + 1), b j * (Nat.descFactorial j (k + 1) : ℝ) * (x - c) ^ (j - (k + 1)) := by
  have hd : ∀ j ∈ Finset.range (m + 1),
      HasDerivAt (fun x ↦ b j * (Nat.descFactorial j k : ℝ) * (x - c) ^ (j - k))
        (b j * (Nat.descFactorial j (k + 1) : ℝ) * (x - c) ^ (j - (k + 1))) x := by
    intro j _
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - c) ^ (j - k)) (((j - k : ℕ) : ℝ) * (x - c) ^ (j - k - 1)) x := by
      simpa using ((hasDerivAt_id x).sub_const c).fun_pow (j - k)
    have h2 := h1.const_mul (b j * (Nat.descFactorial j k : ℝ))
    refine h2.congr_deriv ?_
    rw [Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring
  have := HasDerivAt.fun_sum hd
  exact this.deriv

lemma iterate_deriv_taylor (m : ℕ) (c : ℝ) (b : ℕ → ℝ) (i : ℕ) :
    deriv^[i] (fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (x - c) ^ j) =
      fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (Nat.descFactorial j i : ℝ) * (x - c) ^ (j - i) := by
  induction i with
  | zero => funext x; simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    exact deriv_taylor_step m c b i x

lemma iteratedDeriv_pow_sub_sum_at (m : ℕ) (c : ℝ) (b : ℕ → ℝ) (i : ℕ) (hi : i ≤ m) :
    iteratedDeriv i (fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (x - c) ^ j) c
      = b i * (Nat.factorial i) := by
  rw [iteratedDeriv_eq_iterate, iterate_deriv_taylor]
  beta_reduce
  rw [Finset.sum_eq_single i]
  · simp [Nat.descFactorial_self]
  · intro j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    · have : j - i ≠ 0 := by omega
      simp [this]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

lemma iteratedDeriv_pow_sub_sum_top (m : ℕ) (c : ℝ) (b : ℕ → ℝ) (x : ℝ) :
    iteratedDeriv m (fun x ↦ ∑ j ∈ Finset.range (m + 1), b j * (x - c) ^ j) x
      = b m * (Nat.factorial m) := by
  rw [iteratedDeriv_eq_iterate, iterate_deriv_taylor]
  beta_reduce
  rw [Finset.sum_eq_single m]
  · simp [Nat.descFactorial_self]
  · intro j hj hjm
    have : j < m := by have := Finset.mem_range.1 hj; omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr this]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-
**Extension of a branch tail from `[T₀,∞)` to `[1,∞)`.**

Given a function `f` that is `C^{k+1}` on `[T₀,∞)` (with `1 ≤ T₀`), whose `(k+1)`-th
derivative is sign-definite on `(T₀,∞)` and whose `k`-th derivative tends to `0` at `+∞`,
there is a function `g` defined and `C^{k+1}` on all of `[1,∞)` that:
* agrees with `f` on `[T₁,∞)` for some `T₁ ≥ T₀`;
* has a sign-definite `(k+1)`-th derivative on `(1,∞)`;
* has a `k`-th derivative tending to `0` at `+∞`.

Construction: pick `c > T₀` with `f^{(k+1)}(c) ≠ 0` (possible since `f^{(k+1)}` is
strictly of one sign on `(T₀,∞)`), and let `g` be `f` on `[c,∞)` and the degree-`(k+1)`
Taylor polynomial of `f` at `c` on `[1,c)`.  The two pieces agree to order `k+1` at `c`,
so `g` is `C^{k+1}`, and `g^{(k+1)}` equals the (constant, nonzero) value `f^{(k+1)}(c)`
below `c` and `f^{(k+1)}` (same sign) above `c`, hence is sign-definite on `(1,∞)`.  Since
`g = f` on `[c,∞)`, the `k`-th derivative decay is inherited.  This isolates the elementary
extension step from the genuinely deep branch-existence content.
-/
lemma extend_to_Ici_one (f : ℝ → ℝ) (k : ℕ) (_hk : 2 ≤ k) (T₀ : ℝ) (hT₀ : 1 ≤ T₀)
    (hf : ContDiffOn ℝ (k + 1) f (Set.Ici T₀))
    (hsign : (∀ x ∈ Set.Ioi T₀, 0 < iteratedDerivWithin (k + 1) f (Set.Ici T₀) x) ∨
             (∀ x ∈ Set.Ioi T₀, iteratedDerivWithin (k + 1) f (Set.Ici T₀) x < 0))
    (htend : Filter.Tendsto (iteratedDerivWithin k f (Set.Ici T₀)) Filter.atTop (nhds 0)) :
    ∃ (T₁ : ℝ) (g : ℝ → ℝ), T₀ ≤ T₁ ∧
      ContDiffOn ℝ (k + 1) g (Set.Ici (1 : ℝ)) ∧
      ((∀ x ∈ Set.Ioi (1 : ℝ), 0 < iteratedDerivWithin (k + 1) g (Set.Ici 1) x) ∨
        (∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin (k + 1) g (Set.Ici 1) x < 0)) ∧
      Filter.Tendsto (iteratedDerivWithin k g (Set.Ici 1)) Filter.atTop (nhds 0) ∧
      (∀ x, T₁ ≤ x → g x = f x) := by
  cases' hsign with hsign_pos hsign_neg
  · -- Set `c := T₀ + 1`, so `1 < c`, `T₀ < c`, and `c ∈ Set.Ioi T₀`.
    set c := T₀ + 1 with hc_def
    have hc_pos : 1 < c := by
      linarith
    have hc_gt_T₀ : T₀ < c := by
      linarith
    have hc_mem_Ioi : c ∈ Set.Ioi T₀ := hc_gt_T₀
    -- Define the Taylor coefficients `b : ℕ → ℝ := fun j ↦ iteratedDeriv j f c / (Nat.factorial j)`, the polynomial `p : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (k+2), b j * (x - c)^j`, the correction `e : ℝ → ℝ := fun x ↦ if c ≤ x then (f x - p x) else 0`, and `g := fun x ↦ p x + e x`.
    set b : ℕ → ℝ := fun j ↦ iteratedDeriv j f c / (Nat.factorial j)
    set p : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (k + 2), b j * (x - c) ^ j
    set e : ℝ → ℝ := fun x ↦ if c ≤ x then (f x - p x) else 0
    set g : ℝ → ℝ := fun x ↦ p x + e x
    -- Show that `g` is `C^{k+1}` on `[1,∞)`.
    have hg_contDiff : ContDiff ℝ (k + 1) g := by
      apply_rules [ContDiff.add, contDiff_extend_by_zero]
      · exact ContDiff.sum fun _ _ ↦
          ContDiff.mul (contDiff_const) (ContDiff.pow (contDiff_id.sub contDiff_const) _)
      · apply ContDiffOn.sub
        · exact hf.mono (Set.Ici_subset_Ici.mpr hc_gt_T₀.le)
        · exact ContDiff.contDiffOn
            (ContDiff.sum fun _ _ ↦
              ContDiff.mul (contDiff_const) (ContDiff.pow (contDiff_id.sub contDiff_const) _))
      · intro j hj
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · have h_sub : iteratedDeriv j (fun x ↦ f x - p x) c = iteratedDeriv j f c - iteratedDeriv j p c := by
            apply iteratedDeriv_sub
            · exact (hf.contDiffAt (Ici_mem_nhds hc_gt_T₀)).of_le (mod_cast hj)
            · fun_prop
          have h_p_val : iteratedDeriv j p c = b j * (Nat.factorial j) :=
            iteratedDeriv_pow_sub_sum_at (k + 1) c b j (Nat.le_trans hj (Nat.le_refl _))
          rw [h_sub, h_p_val, div_mul_cancel₀ _ (by positivity), sub_self]
        · exact uniqueDiffOn_Ici _
        · apply ContDiffAt.sub
          · exact (hf.contDiffAt (Ici_mem_nhds hc_mem_Ioi)).of_le (mod_cast hj)
          · fun_prop
        · norm_num
    refine ⟨c, g, by linarith, hg_contDiff.contDiffOn, ?_, ?_, ?_⟩
    · -- For `x ∈ Set.Ioi 1`, `iteratedDerivWithin (k + 1) g (Set.Ici 1) x = iteratedDeriv (k + 1) g x`.
      have h_iteratedDerivWithin_eq_iteratedDeriv :
          ∀ x ∈ Set.Ioi 1, iteratedDerivWithin (k + 1) g (Set.Ici 1) x = iteratedDeriv (k + 1) g x := by
        intro x hx
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hg_contDiff.contDiffAt.of_le (by norm_num)
        · exact hx.out.le
      -- For `x < c`, `iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) p x = V`.
      have h_iteratedDeriv_g_lt_c : ∀ x ∈ Set.Iio c, iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) f c := by
        intros x hx
        have h_eq : ∀ y ∈ Set.Iio c, g y = p y := by
          grind only [= Set.mem_Iio]
        have h_gp : iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) p x := by
          apply Filter.EventuallyEq.iteratedDeriv_eq
          filter_upwards [Iio_mem_nhds hx] with y hy using h_eq y hy
        rw [h_gp, iteratedDeriv_pow_sub_sum_top]
        rw [div_mul_cancel₀ _ (by positivity)]
      -- For `x > c`, `iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) f x`.
      have h_iteratedDeriv_g_gt_c : ∀ x ∈ Set.Ioi c, iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) f x := by
        intro x hx
        have h_eq : ∀ y ∈ Set.Ioi c, g y = f y := by
          grind only [= Set.mem_Ioi]
        rw [Filter.EventuallyEq.iteratedDeriv_eq]
        filter_upwards [Ioi_mem_nhds hx] with y hy using h_eq y hy
      -- For `x = c`, `iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) f c`.
      have h_iteratedDeriv_g_eq_c : iteratedDeriv (k + 1) g c = iteratedDeriv (k + 1) f c := by
        have h_tendsto_g :
            Filter.Tendsto (fun x ↦ iteratedDeriv (k + 1) g x)
              (nhdsWithin c (Set.Iio c)) (nhds (iteratedDeriv (k + 1) g c)) := by
          have h_cont : Continuous (iteratedDeriv (k + 1) g) := by
            apply_rules [ContDiff.continuous_iteratedDeriv]
            norm_cast
          exact h_cont.continuousWithinAt
        exact tendsto_nhds_unique h_tendsto_g
          (Filter.Tendsto.congr'
            (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ by rw [h_iteratedDeriv_g_lt_c x hx])
            tendsto_const_nhds)
      left
      intro x hx
      by_cases hx' : x < c <;> by_cases hx'' : x = c <;> simp_all
      · convert hsign_pos (T₀ + 1) (by linarith) using 1
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hf.contDiffAt (Ici_mem_nhds (by linarith))
        · norm_num
      · convert hsign_pos (T₀ + 1) (by linarith) using 1
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hf.contDiffAt (Ici_mem_nhds (by linarith))
        · norm_num
      · rw [h_iteratedDeriv_g_gt_c x (lt_of_le_of_ne hx' (Ne.symm hx''))]
        convert hsign_pos x (by linarith) using 1
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hf.contDiffAt (Ici_mem_nhds <| by linarith)
        · exact Set.mem_Ici.mpr (by linarith)
    · -- For `x > c`, `iteratedDerivWithin k g (Set.Ici 1) x = iteratedDeriv k g x = iteratedDeriv k f x = iteratedDerivWithin k f (Set.Ici T₀) x`.
      have h_eq : ∀ x > c, iteratedDerivWithin k g (Set.Ici 1) x = iteratedDerivWithin k f (Set.Ici T₀) x := by
        intros x hx_gt_c
        have h_deriv_eq : ∀ j ≤ k, iteratedDeriv j g x = iteratedDeriv j f x := by
          intros j hj_le_k
          have h_gf : ∀ y ∈ Set.Ioi c, g y = f y := by
            grind only [= Set.mem_Ioi]
          rw [Filter.EventuallyEq.iteratedDeriv_eq]
          filter_upwards [lt_mem_nhds hx_gt_c] with y hy using h_gf y hy
        convert h_deriv_eq k le_rfl using 1
        · rw [iteratedDerivWithin_eq_iteratedDeriv]
          · exact uniqueDiffOn_Ici _
          · exact hg_contDiff.contDiffAt.of_le (by norm_num)
          · exact Set.mem_Ici.mpr (by linarith)
        · rw [iteratedDerivWithin_eq_iteratedDeriv]
          · exact uniqueDiffOn_Ici _
          · exact (hf.contDiffAt (Ici_mem_nhds <| by linarith)).of_le (by norm_num)
          · exact Set.mem_Ici.mpr (by linarith)
      apply htend.congr'
      filter_upwards [Filter.eventually_gt_atTop c] with x hx using h_eq x hx ▸ rfl
    · grind only
  · obtain ⟨c, hc⟩ : ∃ c > T₀, iteratedDerivWithin (k + 1) f (Set.Ici T₀) c < 0 := by
      refine ⟨T₀ + 1, by linarith, hsign_neg _ ?_⟩
      norm_num
    obtain ⟨g, hg⟩ :
        ∃ g : ℝ → ℝ, ContDiff ℝ (k + 1) g ∧
          (∀ x, c ≤ x → g x = f x) ∧
          (∀ x, x < c → g x = ∑ j ∈ Finset.range (k + 2), (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) := by
      obtain ⟨g, hg⟩ :
          ∃ g : ℝ → ℝ, ContDiff ℝ (k + 1) g ∧
            (∀ x, c ≤ x →
              g x = f x - ∑ j ∈ Finset.range (k + 2), (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) ∧
            (∀ x, x < c → g x = 0) := by
        have := @contDiff_extend_by_zero (k + 1) c
          (fun x ↦ f x - ∑ j ∈ Finset.range (k + 2),
            iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) ?_ ?_
        · exact ⟨_, this, fun x hx ↦ if_pos hx, fun x hx ↦ if_neg hx.not_ge⟩
        · apply ContDiffOn.sub
          · exact hf.mono (Set.Ici_subset_Ici.mpr hc.1.le)
          · exact ContDiffOn.sum fun _ _ ↦
              ContDiffOn.mul (contDiffOn_const) (ContDiffOn.pow (contDiffOn_id.sub contDiffOn_const) _)
        · intro j hj
          have h_dw :
              iteratedDerivWithin j
                  (fun x ↦ f x - ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) (Set.Ici c) c =
                iteratedDeriv j
                  (fun x ↦ f x - ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) c := by
            rw [iteratedDerivWithin_eq_iteratedDeriv]
            · exact uniqueDiffOn_Ici _
            · apply ContDiffAt.sub
              · exact (hf.contDiffAt (Ici_mem_nhds hc.1)).of_le (mod_cast by linarith)
              · fun_prop
            · norm_num
          have h_dsub :
              iteratedDeriv j
                  (fun x ↦ f x - ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) c =
                iteratedDeriv j f c - iteratedDeriv j
                  (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) c := by
            apply iteratedDeriv_sub
            · exact (hf.contDiffAt (Ici_mem_nhds hc.1)).of_le (mod_cast by linarith)
            · fun_prop
          have h_dpoly :
              iteratedDeriv j
                  (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    iteratedDeriv j f c / (j.factorial : ℝ) * (x - c) ^ j) c = iteratedDeriv j f c := by
            convert iteratedDeriv_pow_sub_sum_at (k + 1) c
              (fun j ↦ iteratedDeriv j f c / (j.factorial : ℝ)) j hj using 1
            rw [div_mul_cancel₀ _ (by positivity)]
          linarith
      use fun x ↦ g x + ∑ j ∈ Finset.range (k + 2), (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j
      refine ⟨?_, ?_, ?_⟩
      · exact hg.1.add <| ContDiff.sum fun _ _ ↦
          ContDiff.mul (contDiff_const) <| ContDiff.pow (contDiff_id.sub contDiff_const) _
      · exact fun x hx ↦ by simp [hg.2.1 x hx]
      · exact fun x hx ↦ by simp [hg.2.2 x hx]
    refine ⟨c, g, by linarith, hg.1.contDiffOn, ?_, ?_, ?_⟩ <;> norm_num [hg.2]
    · have hdn_split :
          ∀ x, iteratedDeriv (k + 1) g x =
            if x < c then iteratedDeriv (k + 1) g c else iteratedDerivWithin (k + 1) f (Set.Ici T₀) x := by
        intro x
        split_ifs <;> simp_all
        · have hdn_lt :
              ∀ x, x < c → iteratedDeriv (k + 1) g x =
                iteratedDeriv (k + 1) (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                  (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) x := by
            intro x hx
            rw [Filter.EventuallyEq.iteratedDeriv_eq]
            filter_upwards [Iio_mem_nhds hx] with y hy
            simp_all
          have hdn_poly_const :
              ∀ x, iteratedDeriv (k + 1) (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) x =
                iteratedDeriv (k + 1) (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) c := by
            intro x
            rw [iteratedDeriv_pow_sub_sum_top, iteratedDeriv_pow_sub_sum_top]
          have hdn_gc :
              iteratedDeriv (k + 1) g c =
                iteratedDeriv (k + 1) (fun x ↦ ∑ j ∈ Finset.range (k + 2),
                    (iteratedDeriv j f c / (Nat.factorial j)) * (x - c) ^ j) c := by
            have hdn_tendsto :
                Filter.Tendsto (fun x ↦ iteratedDeriv (k + 1) g x)
                  (nhdsWithin c (Set.Iio c)) (nhds (iteratedDeriv (k + 1) g c)) := by
              have hdn_cont : ContinuousAt (iteratedDeriv (k + 1) g) c := by
                have hdn_cd : ContDiff ℝ (k + 1 - (k + 1)) (iteratedDeriv (k + 1) g) := by
                  convert hg.1.continuous_iteratedDeriv (k + 1) using 1
                  norm_num [contDiff_iff_continuous_differentiable]
                exact hdn_cd.continuous.continuousAt
              exact hdn_cont.mono_left inf_le_left
            exact tendsto_nhds_unique hdn_tendsto
              (Filter.Tendsto.congr'
                (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ by simp_all) tendsto_const_nhds)
          grind only
        · rw [iteratedDerivWithin_eq_iteratedDeriv]
          · have hdn_gt : ∀ x, c < x → iteratedDeriv (k + 1) g x = iteratedDeriv (k + 1) f x := by
              intro x hx
              apply Filter.EventuallyEq.iteratedDeriv_eq
              filter_upwards [lt_mem_nhds hx] with y hy using hg.2.1 y hy.le
            cases lt_or_eq_of_le ‹_› <;> simp_all
            have hdn_tg :
                Filter.Tendsto (fun y ↦ iteratedDeriv (k + 1) g y)
                  (nhdsWithin x (Set.Ioi x)) (nhds (iteratedDeriv (k + 1) g x)) := by
              have hdn_cg : ContinuousAt (iteratedDeriv (k + 1) g) x := by
                have hdn_cdg : ContDiff ℝ (↑k + 1) g := hg.1
                fun_prop
              exact hdn_cg.mono_left inf_le_left
            have hdn_tf :
                Filter.Tendsto (fun y ↦ iteratedDeriv (k + 1) f y)
                  (nhdsWithin x (Set.Ioi x)) (nhds (iteratedDeriv (k + 1) f x)) := by
              have hdn_cdf : ContDiffOn ℝ (↑(k + 1 - (k + 1))) (iteratedDeriv (k + 1) f) (Set.Ioi T₀) := by
                have hdn_cf : ContDiffOn ℝ (↑(k + 1)) f (Set.Ioi T₀) :=
                  hf.mono Set.Ioi_subset_Ici_self
                have hdn_cdm : ∀ m ≤ k + 1, ContDiffOn ℝ (↑(k + 1 - m)) (iteratedDeriv m f) (Set.Ioi T₀) := by
                  intro m hm
                  induction' m with m ih <;> simp_all [iteratedDeriv_succ]
                  have := ih (by linarith)
                  convert this.deriv_of_isOpen isOpen_Ioi _ using 1
                  norm_cast
                  omega
                exact hdn_cdm _ le_rfl
              exact hdn_cdf.continuousOn.continuousAt (Ioi_mem_nhds hc.1)
                |> fun h ↦ h.mono_left inf_le_left
            exact tendsto_nhds_unique ‹_›
              (hdn_tf.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦ by simp_all)
          · exact uniqueDiffOn_Ici _
          · exact (hf.contDiffAt (Ici_mem_nhds (by linarith))).of_le (by norm_num)
          · exact le_trans hc.1.le ‹_›
      have hdn_within : ∀ x, 1 < x → iteratedDerivWithin (k + 1) g (Set.Ici 1) x = iteratedDeriv (k + 1) g x := by
        intro x hx
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact hg.1.contDiffAt.of_le (by norm_num)
        · exact hx.le
      grind only [= Set.mem_Ioi]
    · have h_tendsto : Filter.Tendsto (fun x ↦ iteratedDerivWithin k g (Set.Ici 1) x) Filter.atTop (nhds 0) := by
        have key : ∀ j, ∀ y ∈ Set.Ioi c,
            iteratedDerivWithin j g (Set.Ici 1) y = iteratedDerivWithin j f (Set.Ici T₀) y := by
          intro j
          induction' j with j ih <;> intro y hy
          · simp only [iteratedDerivWithin_zero]
            exact hg.2.1 y hy.out.le
          · simp only [iteratedDerivWithin_succ]
            rw [Filter.EventuallyEq.derivWithin_eq]
            any_goals exact fun x ↦ iteratedDerivWithin j f (Set.Ici T₀) x
            · rw [derivWithin_of_mem_nhds (Ici_mem_nhds <| by linarith [hy.out]),
                derivWithin_of_mem_nhds (Ici_mem_nhds <| by linarith [hy.out])]
            · filter_upwards [self_mem_nhdsWithin,
                mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hy)]
                with z hz₁ hz₂ using ih z hz₂
            · exact ih y hy
        have h_eq : ∀ x > c, iteratedDerivWithin k g (Set.Ici 1) x = iteratedDerivWithin k f (Set.Ici T₀) x :=
          fun x hx ↦ key k x hx
        exact Filter.Tendsto.congr'
          (Filter.eventuallyEq_of_mem (Filter.Ioi_mem_atTop c) fun x hx ↦ by rw [h_eq x hx]) htend
      exact h_tendsto
    · exact hg.2.1

/-
**Analytic package from a leading derivative asymptotic.**

This is the clean, self-contained analytic step behind `real_branches_on_tail`.  Suppose a
function `f` has, for every derivative order `m ≥ m₀`, the leading power asymptotic
`f⁽ᵐ⁾(x) ∼ c · (descPochhammer ℝ m).eval s · x^{s−m}`  (as `x → +∞`),
with a nonzero constant `c` and an exponent `s` that is **not** a natural number (so the
falling factorial `∏_{i<m}(s−i)` never vanishes).  This is exactly the behaviour of a real
Puiseux branch of an algebraic function at infinity whose leading non-polynomial exponent
is `s`.

Then for every large `k` (namely `k ≥ k₀` for a suitable `k₀ ≥ 2`) the `k`-th derivative
tends to `0` (because `s − k < 0`) and the `(k+1)`-th derivative is *sign-definite* on a
tail `(T₁, ∞)` (because its leading coefficient `c · ∏_{i≤k}(s−i)` is nonzero and
`x^{s−k−1} > 0`).  This is precisely the shape consumed by `real_branches_on_tail`.
-/
lemma asymptotic_deriv_analytic_package
    (f : ℝ → ℝ) (s c : ℝ) (hc : c ≠ 0) (hs : ∀ i : ℕ, s ≠ (i : ℝ)) (m₀ : ℕ)
    (hasymp : ∀ m : ℕ, m₀ ≤ m →
        Filter.Tendsto (fun x ↦ iteratedDeriv m f x / x ^ (s - (m : ℝ)))
          Filter.atTop (nhds (c * Polynomial.eval s (descPochhammer ℝ m)))) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∃ T₁ : ℝ,
      ((∀ x, T₁ < x → 0 < iteratedDeriv (k + 1) f x) ∨
        (∀ x, T₁ < x → iteratedDeriv (k + 1) f x < 0)) ∧
      Filter.Tendsto (iteratedDeriv k f) Filter.atTop (nhds 0) := by
  refine ⟨m₀ + ⌈s⌉₊ + 2, ?_, fun k hk ↦ ?_⟩
  · linarith
  · -- For the `(k+1)`-th derivative, since `c · ∏_{i≤k}(s-i) ≠ 0`, the sign of `c · ∏_{i≤k}(s-i) · x^(s-(k+1))` is constant for large `x`.
    have h_sign : ∃ T₁ : ℝ, (∀ x > T₁, 0 < iteratedDeriv (k + 1) f x) ∨ (∀ x > T₁, iteratedDeriv (k + 1) f x < 0) := by
      have h_sign :
          Filter.Tendsto (fun x ↦ iteratedDeriv (k + 1) f x / x ^ (s - (k + 1)))
            Filter.atTop (nhds (c * (descPochhammer ℝ (k + 1)).eval s)) := by
        exact_mod_cast hasymp _ (by linarith)
      have h_sign_ne_zero : c * (descPochhammer ℝ (k + 1)).eval s ≠ 0 := by
        simp_all [descPochhammer_eval_eq_prod_range]
        exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero_of_ne <| hs i
      cases lt_or_gt_of_ne h_sign_ne_zero <;> simp_all [div_eq_mul_inv]
      · have := h_sign.eventually (gt_mem_nhds ‹_›)
        rw [Filter.eventually_atTop] at this
        rcases this with ⟨T₁, hT₁⟩
        refine ⟨Max.max T₁ 1, Or.inr fun x hx ↦ ?_⟩
        have := hT₁ x (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx))
        exact lt_of_not_ge fun h ↦ this.not_ge <| mul_nonneg h <|
          inv_nonneg.mpr <| Real.rpow_nonneg (by linarith [le_max_right T₁ 1]) _
      · have := h_sign.eventually (lt_mem_nhds ‹_›)
        rw [Filter.eventually_atTop] at this
        rcases this with ⟨T₁, hT₁⟩
        refine ⟨Max.max T₁ 1, Or.inl fun x hx ↦ ?_⟩
        have := hT₁ x (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hx))
        have := inv_pos.mpr (Real.rpow_pos_of_pos (by linarith [le_max_right T₁ 1] : 0 < x) (s - (k + 1)))
        nlinarith
    have h_tendsto :
        Filter.Tendsto (fun x ↦ (iteratedDeriv k f x) / x ^ (s - k) * x ^ (s - k))
          Filter.atTop (nhds 0) := by
      have hks : 0 < (k : ℝ) - s := by
        have hkm : (k : ℝ) ≥ m₀ + ⌈s⌉₊ + 2 := by norm_cast
        linarith [Nat.le_ceil s]
      convert Filter.Tendsto.mul (hasymp k (by linarith))
        (tendsto_rpow_neg_atTop hks) using 2
      · ring_nf
      · ring
    refine ⟨h_sign.choose, h_sign.choose_spec, h_tendsto.congr' ?_⟩
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [div_mul_cancel₀ _ <| ne_of_gt <| Real.rpow_pos_of_pos hx _]

/-- `dummyBranch = x ↦ √x` is `C^∞` on any positive tail `[T₀,∞)` (`T₀ ≥ 1`). -/
lemma dummyBranch_contDiffOn_top (T₀ : ℤ) (hT₀ : 1 ≤ T₀) :
    ContDiffOn ℝ ⊤ dummyBranch (Set.Ici (T₀ : ℝ)) := by
  unfold dummyBranch
  apply ContDiffOn.rpow contDiffOn_id contDiffOn_const
  intro x hx
  have : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
  simp only [Set.mem_Ici] at hx
  simp only [id]
  linarith

/-- The pure-power model branch `dummyBranch = x ↦ √x` has the exact leading derivative
asymptotic with `c = 1` and `s = 1/2` (indeed the ratio is *constant* on the positive
tail).  This lets `dummyBranch` be used to pad the branch family in
`branch_leading_asymptotics`. -/
lemma dummyBranch_deriv_asymptotic (m : ℕ) :
    Filter.Tendsto (fun x ↦ iteratedDeriv m dummyBranch x / x ^ ((1 / 2 : ℝ) - (m : ℝ)))
      Filter.atTop (nhds (1 * Polynomial.eval (1 / 2 : ℝ) (descPochhammer ℝ m))) := by
  unfold dummyBranch
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, one_mul,
    mul_div_assoc, div_self (by positivity), mul_one]

end KLOS.HilbertQ

end
