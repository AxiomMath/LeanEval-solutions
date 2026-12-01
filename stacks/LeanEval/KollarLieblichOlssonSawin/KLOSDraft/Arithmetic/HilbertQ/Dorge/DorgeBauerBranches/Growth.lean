/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauerBranches.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/


module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerBranches.RealBranches

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Polynomial growth and ordered branches for the Dörge–Bauer argument

This file proves polynomial growth of real root branches and that a continuous root
selection eventually coincides with an ordered branch (no eventual switching).
-/

open _root_.Polynomial ResolventConstruction

/-
Elementary bound on the absolute value of a real polynomial evaluated at `x`, in terms
of the sum of the absolute values of its coefficients and `(1 + |x|)` raised to the degree.
This is the crude estimate underlying the uniform Cauchy root bound along an algebraic
branch.
-/
lemma real_poly_eval_abs_le (p : Polynomial ℝ) (x : ℝ) :
    |p.eval x| ≤ (∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|) * (1 + |x|) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  norm_num [abs_mul, Finset.sum_mul _ _ _]
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg x]) _ |> le_trans <|
        pow_le_pow_right₀ (by linarith [abs_nonneg x]) <| Finset.mem_range_succ_iff.mp hi)
      (abs_nonneg _)

/-
**Polynomial growth of an algebraic branch.**  A real root `g x` of the monic
specialization `P(x, ·)` grows at most polynomially in `x`: there are constants `C ≥ 0` and
`N` (depending only on `P`) with `|g x| ≤ C · (1 + |x|) ^ N` for all `x ≥ T₀`.  This is the
uniform Cauchy root bound applied along the branch, and is the first step (bounding the
leading Puiseux exponent) toward `real_root_branch_classify`.
-/
lemma real_root_branch_poly_growth
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ x : ℝ, (T₀ : ℝ) ≤ x → |g x| ≤ C * (1 + |x|) ^ N := by
  -- Choose the constant and exponent uniformly.
  set d := P.natDegree
  set N := (Finset.range d).sup (fun i ↦ ((P.coeff i).map (Int.castRingHom ℝ)).natDegree) with hN_def
  set S := (Finset.range d).sup' ⟨_, Finset.mem_range.mpr hP_deg⟩
    (fun i ↦ ∑ j ∈ Finset.range (((P.coeff i).map (Int.castRingHom ℝ)).natDegree + 1),
      |((P.coeff i).map (Int.castRingHom ℝ)).coeff j|) with hS_def
  -- By real_poly_eval_abs_le, for each i, |c_i| ≤ S * (1+|x|)^N.
  have h_coeff_bound : ∀ x : ℝ, ∀ i < d, |((P.map (evalIntPolyReal x)).coeff i)| ≤ S * (1 + |x|) ^ N := by
    intros x i hi
    have h_coeff_bound_i :
        |((P.map (evalIntPolyReal x)).coeff i)| ≤
          (∑ j ∈ Finset.range (((P.coeff i).map (Int.castRingHom ℝ)).natDegree + 1),
            |((P.coeff i).map (Int.castRingHom ℝ)).coeff j|) *
            (1 + |x|) ^ (((P.coeff i).map (Int.castRingHom ℝ)).natDegree) := by
      convert real_poly_eval_abs_le (Polynomial.map (Int.castRingHom ℝ) (P.coeff i)) x using 1
      unfold evalIntPolyReal
      simp
    refine le_trans h_coeff_bound_i ?_
    gcongr
    · exact le_trans (by positivity)
        (Finset.le_sup'
          (fun i ↦ ∑ j ∈ Finset.range ((map (Int.castRingHom ℝ) (P.coeff i)).natDegree + 1),
            |(map (Int.castRingHom ℝ) (P.coeff i)).coeff j|) (Finset.mem_range.mpr hi))
    · exact Finset.le_sup'
        (fun i ↦ ∑ j ∈ Finset.range ((map (Int.castRingHom ℝ) (P.coeff i) |> Polynomial.natDegree) + 1),
          |(map (Int.castRingHom ℝ) (P.coeff i) |> Polynomial.coeff) j|) (Finset.mem_range.mpr hi)
    · linarith [abs_nonneg x]
    · exact Finset.le_sup (f := fun i ↦ Polynomial.natDegree (Polynomial.map (Int.castRingHom ℝ) (P.coeff i)))
        (Finset.mem_range.mpr hi)
  -- Apply cauchy_root_bound_max to qc with the bound B(x): ‖(g x : ℂ)‖ ≤ 1 + d * B(x).
  have h_cauchy_bound : ∀ x : ℝ, ↑T₀ ≤ x → ‖(g x : ℂ)‖ ≤ 1 + d * S * (1 + |x|) ^ N := by
    intro x hx
    set qc := (P.map (evalIntPolyReal x)).map (algebraMap ℝ ℂ) with hqc_def
    have hqc_root : qc.IsRoot (g x : ℂ) := by
      rw [hqc_def, Polynomial.IsRoot.def, Polynomial.eval_map]
      have h2 : ((g x : ℝ) : ℂ) = algebraMap ℝ ℂ (g x) := rfl
      rw [h2, Polynomial.eval₂_hom, hroot x hx, map_zero]
    have hqc_monic : qc.Monic :=
      Polynomial.Monic.map _ (evalIntPolyReal_map_monic _ hP_monic _)
    have hqc_deg : qc.natDegree = d := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero, Polynomial.natDegree_map_of_leadingCoeff_ne_zero] <;>
        norm_num [hP_monic, hP_deg]
      intro h
      simp_all [Polynomial.Monic.def]
    have hqc_coeff_bound : ∀ i < d, ‖qc.coeff i‖ ≤ S * (1 + |x|) ^ N := by
      intro i hi
      specialize h_coeff_bound x i hi
      simp_all [Polynomial.coeff_map]
    have := cauchy_root_bound_max hqc_monic hqc_root (by linarith)
      (fun i hi ↦ hqc_coeff_bound i (by linarith [hqc_deg ▸ hi]))
    simp_all [mul_assoc]
  refine ⟨1 + d * S, N, ?_, ?_⟩
  · have hS_nonneg : (0 : ℝ) ≤ S :=
      le_trans (by norm_num)
        (Finset.le_sup'
          (fun i ↦ ∑ j ∈ Finset.range ((map (Int.castRingHom ℝ) (P.coeff i) |> Polynomial.natDegree) + 1),
            |(map (Int.castRingHom ℝ) (P.coeff i) |> Polynomial.coeff) j|)
          (Finset.mem_range.mpr hP_deg) |> le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hS_nonneg)
  · intro x hx
    specialize h_cauchy_bound x hx
    norm_num at h_cauchy_bound ⊢
    have h1x : (1 : ℝ) ≤ 1 + |x| := by linarith [abs_nonneg x]
    have := pow_le_pow_right₀ h1x (Nat.zero_le N)
    nlinarith

/-
**A continuous real root selection eventually coincides with a single smooth branch.**

For `P` monic in `Y` of `Y`-degree `≥ 2`, let `g` be *any* continuous function on a tail
`[T₀, ∞)` that is a genuine real root of the specialization `P(x, ·)` there.  Then there is a
tail `[T₁, ∞)` and a finite family of `C^∞` root branches `b i` (the ordered real-root
branches of the squarefree family, from `SmoothRootBranches`) such that `g` agrees on
`[T₁, ∞)` with a *single* branch `b j`.

This is the elementary "no branch switching" step: the ordered branches are pairwise
distinct on the tail, so the closed sets `{x | g x = b i x}` are disjoint and cover the
connected tail; hence exactly one of them is the whole tail.  It reduces the classification
of an arbitrary smooth real root selection to that of one of the finitely many constructed
branches.
-/
lemma real_root_branch_eq_ordered_branch
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0) :
    ∃ (n : ℕ) (b : Fin n → ℝ → ℝ) (T₁ : ℝ) (j : Fin n),
      (T₀ : ℝ) ≤ T₁ ∧
      (∀ i, ContDiffOn ℝ ⊤ (b i) (Set.Ici T₁)) ∧
      (∀ i x, T₁ ≤ x → (P.map (evalIntPolyReal x)).eval (b i x) = 0) ∧
      (∀ x, T₁ ≤ x → g x = b j x) := by
  obtain ⟨d, R, Tr, hTr, hd, hRmon, hRdeg, hRsmooth, hRsep, hRroots⟩ :=
    exists_smooth_separable_reduction P hP_monic hP_deg
  -- Apply `SmoothRootBranches.smooth_separable_family_root_branches` to get the branches `b`.
  obtain ⟨n, b, hb⟩ :=
    SmoothRootBranches.smooth_separable_family_root_branches R (Tr : ℝ) d hd hRmon hRdeg hRsmooth hRsep
  -- Define the index function `f : S → Fin n` by `f x = the unique i with g x = b i x`.
  obtain ⟨f, hf⟩ : ∃ f : ℝ → Fin n, ∀ x : ℝ, (max T₀ Tr : ℝ) ≤ x → g x = b (f x) x := by
    have hf_exists : ∀ x : ℝ, (max T₀ Tr : ℝ) ≤ x → ∃ j : Fin n, g x = b j x := by
      intro x hx
      obtain ⟨j, hj⟩ := hb.2.2.1 x (le_trans (le_max_right _ _) hx) (g x)
        (hRroots x (le_trans (le_max_right _ _) hx) _ |>.2 (hroot x (le_trans (le_max_left _ _) hx)))
      exact ⟨j, hj.symm⟩
    refine ⟨fun x ↦ if hx : max (T₀ : ℝ) Tr ≤ x then Classical.choose (hf_exists x hx) else ⟨0, ?_⟩, ?_⟩
    · cases n <;> norm_num at *
      linarith [hf_exists (Max.max (T₀ : ℝ) Tr) (le_max_left _ _), le_max_right (T₀ : ℝ) Tr]
    · exact fun x hx ↦ by simpa [hx] using Classical.choose_spec (hf_exists x hx)
  -- Show that `f` is locally constant on `S`.
  have hf_loc_const :
      ∀ x : ℝ, (max T₀ Tr : ℝ) ≤ x → ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, (max T₀ Tr : ℝ) ≤ y → f y = f x := by
    intro x hx
    have h_cont_exists :
        ∀ i : Fin n, i ≠ f x → ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, (max T₀ Tr : ℝ) ≤ y → b i y ≠ g y := by
      intro i hi_ne_fx
      have h_cont_bg : ContinuousOn (fun y ↦ b i y - g y) (Set.Ici (max T₀ Tr : ℝ)) :=
        ContinuousOn.sub
          ((hb.1 i).continuousOn.mono <| Set.Ici_subset_Ici.mpr <| by norm_num)
          (hg.mono <| Set.Ici_subset_Ici.mpr <| by norm_num)
      have := Metric.continuousOn_iff.mp h_cont_bg x hx
      have hne : b i x ≠ g x := by
        intro h
        have := hb.2.2.2 x (by linarith [le_max_right (T₀ : ℝ) Tr])
        exact hi_ne_fx <| this <| by simp_all
      obtain ⟨δ, δ_pos, H⟩ := this (|b i x - g x|) (abs_pos.mpr (sub_ne_zero.mpr hne))
      refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self δ_pos, fun y hy₁ hy₂ hy₃ ↦ ?_⟩
      have := H y hy₂ hy₁
      cases abs_cases (b i x - g x) <;> linarith [abs_lt.mp this]
    choose! U hU₁ hU₂ hU₃ using h_cont_exists
    use ⋂ i ∈ Finset.univ.erase (f x), U i
    simp_all [Finset.mem_erase, Finset.mem_univ, Set.mem_iInter]
    constructor
    · exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun hi ↦ hU₁ i hi
    · grind
  -- Since `S` is preconnected and `f` is locally constant on `S`, `f` is constant on `S`.
  have hf_const : ∀ x y : ℝ, (max T₀ Tr : ℝ) ≤ x → (max T₀ Tr : ℝ) ≤ y → f x = f y := by
    intros x y hx hy
    have h_preconn : IsPreconnected (Set.Ici (max T₀ Tr : ℝ)) := isPreconnected_Ici
    have h_const : IsLocallyConstant (fun x : Set.Ici (max T₀ Tr : ℝ) ↦ f x) := by
      intro x
      rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨U, hU₁, hU₂, hU₃⟩ := hf_loc_const y y.2
      filter_upwards
        [IsOpen.mem_nhds (show IsOpen (Subtype.val ⁻¹' U) from hU₁.preimage continuous_subtype_val) hU₂]
        with z hz using by rename_i hy_1; simp_all only [sup_le_iff, and_imp, Set.mem_preimage]; obtain ⟨val, property⟩ := y; obtain ⟨val_1, property_1⟩ := z; obtain ⟨left, right⟩ := hb; obtain ⟨left_1, right_1⟩ := hx; obtain ⟨left_2, right_2⟩ := hy_1; obtain ⟨left_3, right⟩ := right; obtain ⟨left_4, right⟩ := right; simp_all only; simp_all only [Set.mem_Ici, sup_le_iff]
    have huniv : IsPreconnected (Set.univ : Set (Set.Ici (max (T₀ : ℝ) Tr))) := by
      convert ‹IsPreconnected (Set.Ici (max (T₀ : ℝ) Tr)) ›.image
        (fun x : ℝ ↦ (⟨Max.max (T₀ : ℝ) Tr + Max.max (0 : ℝ) (x - Max.max (T₀ : ℝ) Tr), by norm_num⟩ :
          ↥(Set.Ici (max (T₀ : ℝ) Tr))))
        (by fun_prop)
      grind
    have := h_const.apply_eq_of_isPreconnected huniv (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨y, hy⟩)
    trivial
  refine ⟨n, b, max T₀ Tr, f (max T₀ Tr), ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact fun i ↦ (hb.1 i).mono <| Set.Ici_subset_Ici.mpr <| le_max_right _ _
  · exact fun i x hx₁ hx₂ ↦ hRroots x hx₂ _ |>.1 (hb.2.1 i x hx₂)
  · intro x hx₁ hx₂
    have hmx : max (T₀ : ℝ) Tr ≤ x := by cases max_cases (T₀ : ℝ) Tr <;> linarith
    rw [hf x hmx, hf_const x (max (T₀ : ℝ) Tr) hmx le_rfl]




end KLOS.HilbertQ

end
