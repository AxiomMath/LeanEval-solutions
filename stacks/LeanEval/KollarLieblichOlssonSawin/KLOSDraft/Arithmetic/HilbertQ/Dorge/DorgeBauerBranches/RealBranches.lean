/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauerBranches.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/


module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerBranches.Reflection

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Real root branches for the Dörge–Bauer argument

This file specializes `ℤ[T]`-coefficient polynomials to real parameters, and constructs
smooth real root branches near simple (separable) roots, covering the real roots.
-/

open _root_.Polynomial ResolventConstruction

/-- Real specialization `T ↦ x` of a `ℤ[T]`-coefficient polynomial, as a ring hom
`ℤ[T] →+* ℝ`.  Used to talk about real roots `P(x, y) = 0` of the family. -/
noncomputable def evalIntPolyReal (x : ℝ) : Polynomial ℤ →+* ℝ :=
  (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))

/-- An integer root of the integer specialization `P(t, ·)` is a real root of the real
specialization `P(x, ·)` at `x = t`.  This bridges the integer covering statement to the
real branches. -/
lemma isRoot_evalIntPolyReal_of_isRoot_evalRingHom
    (P : Polynomial (Polynomial ℤ)) (t : ℤ) (y : ℤ)
    (h : (P.map (Polynomial.evalRingHom t)).IsRoot y) :
    (P.map (evalIntPolyReal (t : ℝ))).IsRoot (y : ℝ) := by
  have hev : (evalIntPolyReal (t : ℝ)) = (Int.castRingHom ℝ).comp (Polynomial.evalRingHom t) := by
    ext c <;> simp [evalIntPolyReal]
  unfold Polynomial.IsRoot at h ⊢
  rw [hev, ← Polynomial.map_map, Polynomial.eval_map,
    show ((y : ℤ) : ℝ) = (Int.castRingHom ℝ) y from rfl, eval₂_at_apply, h, map_zero]

/-
**Rationality from integer values (Lagrange interpolation).**

A real polynomial `q` that takes an integer value at infinitely many integers has rational
coefficients: `q = q'.map (ℚ → ℝ)` for some `q' ∈ ℚ[X]`.  Indeed `q` is the Lagrange
interpolant through any `q.natDegree + 1` of those integer nodes with integer (hence
rational) data, so it agrees with the rational interpolant mapped into `ℝ`.
-/
lemma realPoly_ratl_of_infinite_int_values (q : Polynomial ℝ)
    (hinf : {t : ℤ | ∃ z : ℤ, q.eval (t : ℝ) = (z : ℝ)}.Infinite) :
    ∃ q' : Polynomial ℚ, q'.map (algebraMap ℚ ℝ) = q := by
  -- Let `d = q.natDegree`.
  set d := q.natDegree with hd
  -- Choose `d + 1` distinct integers `t₀, t₁, …, t_d` from the infinite set.
  obtain ⟨t, ht_distinct, ht_mem⟩ :
      ∃ t : Fin (d + 1) → ℤ, Function.Injective t ∧ ∀ i, ∃ z : ℤ, q.eval (t i : ℝ) = z := by
    have := hinf.exists_subset_card_eq (d + 1)
    obtain ⟨t, ht₁, ht₂⟩ := this
    refine ⟨fun i ↦ t.orderEmbOfFin (by trivial) i, ?_, fun i ↦ ht₁ <| by simp⟩
    intro a₁ a₂ a
    simp_all only [EmbeddingLike.apply_eq_iff_eq, d]
  choose z hz using ht_mem
  -- By Lagrange interpolation, there is a unique polynomial `q'` of degree at most `d` with `q'(t i) = z i` for all `i`.
  obtain ⟨q', hq'⟩ : ∃ q' : Polynomial ℚ, q'.degree ≤ d ∧ ∀ i, q'.eval (t i : ℚ) = z i := by
    use Finset.sum Finset.univ fun i ↦
      Polynomial.C (z i : ℚ) * Finset.prod (Finset.erase Finset.univ i) fun j ↦
        Polynomial.C (1 / (t i - t j : ℚ)) * (Polynomial.X - Polynomial.C (t j : ℚ))
    refine ⟨le_trans (Polynomial.degree_sum_le _ _) ?_, ?_⟩
    · simp [Polynomial.degree_prod]
      exact fun i ↦ le_trans
        (add_le_add (Polynomial.degree_C_le)
          (Finset.sum_le_sum fun j hj ↦
            add_le_add (Polynomial.degree_C_le) (Polynomial.degree_X_sub_C_le _)))
        (by norm_num)
    · intro i
      rw [Polynomial.eval_finset_sum, Finset.sum_eq_single i] <;>
        simp_all [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, ht_distinct.eq_iff]
      · rw [Finset.prod_eq_one fun j hj ↦ by
          rw [inv_mul_cancel₀]
          exact sub_ne_zero_of_ne <| mod_cast ht_distinct.ne <| by simp_all only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, d]; apply Aesop.BuiltinRules.not_intro; intro a; subst a; simp_all only [not_true_eq_false]]
        norm_num
      · exact fun j hj ↦ Or.inr ⟨i, Ne.symm hj, Or.inr rfl⟩
  use q'
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    (Finset.image (fun i : Fin (d + 1) ↦ (t i : ℝ)) Finset.univ) ?_ ?_
  · apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    have hinj : Function.Injective (fun i : Fin (d + 1) ↦ (t i : ℝ)) :=
      fun i j hij ↦ by simpa [ht_distinct.eq_iff] using hij
    simp_all [Finset.card_image_of_injective _ hinj]
    exact ⟨lt_of_le_of_lt hq'.1 (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)),
      lt_of_le_of_lt (Polynomial.degree_le_natDegree) (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))⟩
  · simp_all [Polynomial.eval_map]

/-
**A rational eventual root of `P` gives a root in `ℚ(T)`.** -/
lemma ratl_eventual_root_gives_ratFunc_root
    (P : Polynomial (Polynomial ℤ)) (T₀ : ℝ) (q' : Polynomial ℚ)
    (hroot : ∀ x : ℝ, T₀ ≤ x →
      (P.map (evalIntPolyReal x)).eval ((q'.map (algebraMap ℚ ℝ)).eval x) = 0) :
    ∃ a : FractionRing (Polynomial ℚ), (P.map toRatFunc).IsRoot a := by
  -- Let Ψ := eval q' PQ. By hypothesis, Ψ.map φ = 0.
  set Ψ : Polynomial ℚ := Polynomial.eval q' (P.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))
  have hΨ : Polynomial.map (algebraMap ℚ ℝ) Ψ = 0 := by
    -- The pushforward `Ψ.map (algebraMap ℚ ℝ)` is a polynomial in `ℝ[X]`.
    have hΨ_poly : ∀ x : ℝ, T₀ ≤ x → (Ψ.map (algebraMap ℚ ℝ)).eval x = 0 := by
      intro x hx
      have h_eval :
          Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) Ψ) =
            Polynomial.eval (Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) q'))
              (Polynomial.map (evalIntPolyReal x) P) := by
        simp [Ψ]
        simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
        simp [evalIntPolyReal, Polynomial.aeval_def, Polynomial.eval_map]
        simp [Polynomial.eval₂_map]
        congr! 2
      rw [h_eval]
      exact hroot x hx
    have hΨ_inf_roots : Set.Infinite {x : ℝ | (Ψ.map (algebraMap ℚ ℝ)).eval x = 0} :=
      Set.Infinite.mono hΨ_poly (Set.Ici_infinite T₀)
    exact Classical.not_not.1 fun h ↦
      hΨ_inf_roots <| Set.Finite.subset
        (Polynomial.map (algebraMap ℚ ℝ) Ψ |> Polynomial.roots |> Multiset.toFinset |> Finset.finite_toSet)
        fun x hx ↦ by simp_all
  simp_all [Polynomial.ext_iff]
  -- Since Ψ is the zero polynomial, we have that P(q') = 0 in ℚ(T).
  use (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) q'
  convert congr_arg (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))
    (show Ψ = 0 from Polynomial.ext hΨ) using 1
  · unfold Ψ toRatFunc
    simp [Polynomial.eval_map]
    simp [Polynomial.eval₂_eq_sum_range]
  · norm_num

/-- The real specialization `P.map (evalIntPolyReal x)` is monic (for `P` monic), since
`evalIntPolyReal x` is a ring hom sending the leading coefficient `1` to `1`. -/
lemma evalIntPolyReal_map_monic (P : Polynomial (Polynomial ℤ)) (hP : P.Monic) (x : ℝ) :
    (P.map (evalIntPolyReal x)).Monic :=
  hP.map _

/-- The real specialization preserves the `Y`-degree (for `P` monic). -/
lemma evalIntPolyReal_map_natDegree (P : Polynomial (Polynomial ℤ)) (hP : P.Monic) (x : ℝ) :
    (P.map (evalIntPolyReal x)).natDegree = P.natDegree :=
  hP.natDegree_map _

/-
The two-variable evaluation map `(x, y) ↦ P.map (evalIntPolyReal x) |>.eval y` is a
polynomial in `(x, y)` (its coefficients are polynomial functions of `x` and it is
polynomial in `y`), hence `C^∞` on all of `ℝ²`.  This is the smooth ambient function whose
zero set carries the real root branches, and is the natural input to the implicit function
theorem.
-/
lemma evalIntPolyReal_eval_contDiff (P : Polynomial (Polynomial ℤ)) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (P.map (evalIntPolyReal p.1)).eval p.2) := by
  unfold evalIntPolyReal
  simp [Polynomial.eval_map]
  rw [Polynomial.as_sum_range_C_mul_X_pow P]
  simp [Polynomial.eval₂_finset_sum]
  refine ContDiff.sum fun i hi ↦ ContDiff.mul ?_ ?_
  · simp [Polynomial.eval_eq_sum_range]
    exact ContDiff.sum fun _ _ ↦ ContDiff.mul (contDiff_const) (contDiff_fst.pow _)
  · exact contDiff_snd.pow i

/-
**Local implicit-function branch at a simple real root.**  If `y₀` is a *simple* real
root of the specialization `P.map (evalIntPolyReal x₀)` (root with nonzero derivative),
then there is a `C^∞` real function `φ` near `x₀` with `φ x₀ = y₀` that is a genuine real
root of the family in a neighborhood of `x₀`: `P.map (evalIntPolyReal x) |>.eval (φ x) = 0`.

This is the pure implicit-function-theorem step of the branch construction, applied to the
smooth ambient map `evalIntPolyReal_eval_contDiff`.  It is the local, reusable core toward
`real_root_branches_cover`.
-/
lemma real_branch_at_simple_root (P : Polynomial (Polynomial ℤ)) (x₀ y₀ : ℝ)
    (hroot : (P.map (evalIntPolyReal x₀)).eval y₀ = 0)
    (hsimple : (P.map (evalIntPolyReal x₀)).derivative.eval y₀ ≠ 0) :
    ∃ φ : ℝ → ℝ, φ x₀ = y₀ ∧ ContDiffAt ℝ ⊤ φ x₀ ∧
      ∀ᶠ x : ℝ in nhds x₀, (P.map (evalIntPolyReal x)).eval (φ x) = 0 := by
  let F : ℝ × ℝ → ℝ := fun p ↦ (P.map (evalIntPolyReal p.1)).eval p.2
  have hsmooth : ContDiff ℝ ⊤ F := evalIntPolyReal_eval_contDiff P
  have hF : HasFDerivAt F (fderiv ℝ F (x₀, y₀)) (x₀, y₀) :=
    DifferentiableAt.hasFDerivAt (hsmooth.contDiffAt.differentiableAt (by norm_num))
  have hF_contDiff : ContDiffAt ℝ ⊤ F (x₀, y₀) := hsmooth.contDiffAt
  have hcomp : HasFDerivAt (fun t => F (x₀, t)) (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ ℝ ℝ) y₀ :=
    hF.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
  have hL1 : (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ ℝ ℝ) 1 =
      (P.map (evalIntPolyReal x₀)).derivative.eval y₀ := by
    rw [← Polynomial.deriv, ← hcomp.hasDerivAt.deriv]
  have if₂ : (fderiv ℝ F (x₀, y₀) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hsimple), ?_⟩
    apply ContinuousLinearMap.ext_ring
    rw [hL1]
    simp [ContinuousLinearEquiv.unitsEquivAut]
  have pn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hF_contDiff.implicitFunction pn if₂, ?_, ?_, ?_⟩
  · exact hF_contDiff.implicitFunction_apply_self pn if₂
  · exact hF_contDiff.contDiffAt_implicitFunction pn if₂
  · filter_upwards [hF_contDiff.eventually_apply_implicitFunction pn if₂] with x hx
    exact hx.trans hroot

/-- The `Y`-derivative of the real specialization is the specialization of the
`Y`-derivative: `(P.map (evalIntPolyReal x)).derivative = P.derivative.map (evalIntPolyReal x)`.
This lets the *simple-root* condition on the specialization `Q_x = P.map (evalIntPolyReal x)`
be read off from `P`'s formal `Y`-derivative. -/
lemma evalIntPolyReal_map_derivative (P : Polynomial (Polynomial ℤ)) (x : ℝ) :
    (P.map (evalIntPolyReal x)).derivative = P.derivative.map (evalIntPolyReal x) := by
  rw [Polynomial.derivative_map]

/-- A separable real polynomial has only *simple* roots: the derivative is nonzero at every
root.  This is exactly the hypothesis `real_branch_at_simple_root` needs, so on a tail where
the specialization `Q_x` is separable every real root extends to a smooth branch. -/
lemma eval_derivative_ne_zero_of_separable {p : Polynomial ℝ} (hsep : p.Separable) {y : ℝ}
    (hy : p.IsRoot y) : p.derivative.eval y ≠ 0 := by
  have h := hsep.aeval_derivative_ne_zero (x := y)
    (by simpa [aeval_def, eval_map, IsRoot] using hy)
  simpa [aeval_def, eval_map] using h

/-- **Local branch at a root of a separable specialization.**  If the specialization
`Q_{x₀} = P.map (evalIntPolyReal x₀)` is *separable* and `y₀` is a real root of it, then
`y₀` extends to a local `C^∞` genuine-root branch `φ` of the family near `x₀`.  This packages
the local implicit-function step (`real_branch_at_simple_root`) with the separability ⇒
simple-root bridge (`eval_derivative_ne_zero_of_separable`), which is the natural local input
for the global branch construction on a separable tail. -/
lemma real_branch_at_root_of_separable (P : Polynomial (Polynomial ℤ)) (x₀ y₀ : ℝ)
    (hsep : (P.map (evalIntPolyReal x₀)).Separable)
    (hroot : (P.map (evalIntPolyReal x₀)).eval y₀ = 0) :
    ∃ φ : ℝ → ℝ, φ x₀ = y₀ ∧ ContDiffAt ℝ ⊤ φ x₀ ∧
      ∀ᶠ x : ℝ in nhds x₀, (P.map (evalIntPolyReal x)).eval (φ x) = 0 :=
  real_branch_at_simple_root P x₀ y₀ hroot
    (eval_derivative_ne_zero_of_separable hsep hroot)

/-- **Reduction to a smooth separable family with the same real roots (squarefree part).**

For `P` monic in `Y` of `Y`-degree `≥ 2`, there is a `C^∞` family `R x` of monic real
polynomials of some fixed degree `d ≥ 1` which, on a tail `[T₀, ∞)`, is *separable* and has
*exactly the same real roots* as the specialization `Q_x = P.map (evalIntPolyReal x)`.

This is the elementary algebraic reduction underlying the classical branch construction: `R`
is the *squarefree part* (radical) of `P` in `Y`, whose coefficients are rational functions
of `x` with finitely many poles; past the finitely many real zeros of its discriminant and
those poles it is a smooth separable family with the same (distinct) real roots as `Q_x`.
Passing to the squarefree part is exactly what makes the discriminant nonvanishing on a
tail, so that the analytic core `SmoothRootBranches.smooth_separable_family_root_branches`
applies. -/
lemma exists_smooth_separable_reduction
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree) :
    ∃ (d : ℕ) (R : ℝ → Polynomial ℝ) (T₀ : ℤ), 1 ≤ T₀ ∧ 1 ≤ d ∧
      (∀ x, (R x).Monic) ∧ (∀ x, (R x).natDegree = d) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (R p.1).eval p.2) ∧
      (∀ x : ℝ, (T₀ : ℝ) ≤ x → (R x).Separable) ∧
      (∀ x : ℝ, (T₀ : ℝ) ≤ x → ∀ y : ℝ,
        (R x).eval y = 0 ↔ (P.map (evalIntPolyReal x)).eval y = 0) := by
  -- Push `P` down to a real bivariate polynomial `Fbar ∈ ℝ[x][Y]` and apply the real
  -- squarefree reduction, using `P.map (evalIntPolyReal x) = Fbar.map (evalRingHom x)`.
  set Fbar : Polynomial (Polynomial ℝ) := P.map (Polynomial.mapRingHom (Int.castRingHom ℝ)) with hFbar
  have hFbar_monic : Fbar.Monic := hP_monic.map _
  have hFbar_deg : 2 ≤ Fbar.natDegree := by
    rw [hFbar, hP_monic.natDegree_map]
    exact hP_deg
  have hbridge : ∀ x : ℝ, P.map (evalIntPolyReal x) = Fbar.map (evalRingHom x) := by
    intro x
    rw [hFbar, Polynomial.map_map]
    rfl
  obtain ⟨d, R, T₀r, hT₀r, hd, hRmon, hRdeg, hRsmooth, hRsep, hRroots⟩ :=
    SmoothSeparableReduction.exists_smooth_separable_reduction_real Fbar hFbar_monic hFbar_deg
  refine ⟨d, R, ⌈T₀r⌉, ?_, hd, hRmon, hRdeg, hRsmooth, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (⌈T₀r⌉ : ℝ) := le_trans hT₀r (Int.le_ceil T₀r)
    exact_mod_cast h1
  · intro x hx
    exact hRsep x (le_trans (Int.le_ceil T₀r) hx)
  · intro x hx y
    rw [hbridge x]
    exact hRroots x (le_trans (Int.le_ceil T₀r) hx) y

/-- **Construction of the smooth real root branches covering integer roots.**

For `P` monic in `Y` of `Y`-degree `≥ 2`, there are finitely many `C^∞` branch functions
`g j` on a tail `[T₀, ∞)`, each a genuine real root of `P` there, together covering every
integer root of `P(t, ·)` for integer `t ≥ T₀`. -/
lemma real_root_branches_cover
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree) :
    ∃ (n : ℕ) (T₀ : ℤ) (g : Fin n → ℝ → ℝ),
      1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici (T₀ : ℝ))) ∧
      (∀ j, ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g j x) = 0) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨d, R, T₀, hT₀, hd, hRmon, hRdeg, hRsmooth, hRsep, hRroots⟩ :=
    exists_smooth_separable_reduction P hP_monic hP_deg
  obtain ⟨n, g, hcd, hgroot, hcov, _hinj⟩ :=
    SmoothRootBranches.smooth_separable_family_root_branches R (T₀ : ℝ) d hd hRmon hRdeg
      hRsmooth hRsep
  refine ⟨n, T₀, g, hT₀, hcd, ?_, ?_⟩
  · intro j x hx
    exact (hRroots x hx (g j x)).mp (hgroot j x hx)
  · intro t ht y hy
    have hr : (P.map (evalIntPolyReal (t : ℝ))).eval (y : ℝ) = 0 :=
      isRoot_evalIntPolyReal_of_isRoot_evalRingHom P t y hy
    have hR0 : (R (t : ℝ)).eval (y : ℝ) = 0 :=
      (hRroots (t : ℝ) (by exact_mod_cast ht) (y : ℝ)).mpr hr
    exact hcov (t : ℝ) (by exact_mod_cast ht) (y : ℝ) hR0


end KLOS.HilbertQ

end
