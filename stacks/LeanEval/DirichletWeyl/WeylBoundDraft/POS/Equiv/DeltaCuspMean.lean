module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Period.RayEigen
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ParamIntegralDeriv

set_option maxSynthPendingDepth 3

/-!
# Horocycle means of `ΔF`

If `F` is smooth, `Γ₀(N)`-invariant and all its horocycle means `∫₀^N F(σ•(x+iy)) dx` vanish, then so do those of `ΔF`
(`Delta_horocycle_mean_zero`): the mean of `F ∘ σ` over a period vanishes identically on `ℍ`, and `Δ` commutes with the
parameter integral (`hypLap_integral`) and with `σ` (`Delta_comp_smul`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup HyperbolicQuotient Set Filter Metric
open CompactEuclideanGreen CompactPoincareSeries
open scoped ContDiff Topology MatrixGroups

/-- `σ T^N σ⁻¹ ∈ Γ₀(N)`. -/
lemma conj_T_pow_mem_Gamma0 (N : ℕ) [NeZero N] (σ : SL(2, ℤ)) :
    σ * ModularGroup.T ^ (N : ℤ) * σ⁻¹ ∈ Gamma0 N := by
  rw [Gamma0_mem]
  have h1 : ((σ * ModularGroup.T ^ (N : ℤ) * σ⁻¹ : SL(2, ℤ)) 1 0 : ℤ) = -(σ 1 0)^2 * N := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      ModularGroup.coe_T_zpow, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  rw [h1]
  push_cast
  simp

/-- Translation by `N` and `σ`: `σ • (N +ᵥ z) = γ • (σ • z)` with `γ ∈ Γ₀(N)`. -/
lemma smul_add_nat_eq (N : ℕ) [NeZero N] (σ : SL(2, ℤ)) (z : ℍ) :
    ∃ γ ∈ Gamma0 N, σ • (((N : ℤ) : ℝ) +ᵥ z) = γ • (σ • z) := by
  refine ⟨_, conj_T_pow_mem_Gamma0 N σ, ?_⟩
  rw [← UpperHalfPlane.modular_T_zpow_smul]
  simp [mul_smul]

open TernaryThetaKernelCoefficient in
/-- **Horocycle means of `ΔF` vanish.** -/
theorem Delta_horocycle_mean_zero (N : ℕ) [NeZero N] {F : ℍ → ℂ}
    (hsm : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord F) upper)
    (hinv : ∀ γ ∈ Gamma0 N, ∀ z, F (γ • z) = F z) (σ : SL(2, ℤ))
    (hmean : ∀ (y : ℝ) (hy : 0 < y),
      (∫ x in Ico (0 : ℝ) (N : ℝ), F (σ • horizontal y hy x)) = 0)
    (y : ℝ) (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) (N : ℝ), CompactQuotientGreen.Delta F (σ • horizontal y hy x)) = 0 := by
  set G : ℍ → ℂ := fun w => F (σ • w) with hG
  have hGsm : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord G) upper :=
    Period.contDiffOn_coord_comp_smul σ hsm
  set g := CompactQuotientGreen.coord G with hg
  have hmem : ∀ {z : ℂ} {a : ℝ}, z ∈ upper → z + (a : ℂ) ∈ upper := by
    intro z a hz
    simpa [upper] using hz
  set μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) N) with hμ
  set f : ℂ → ℝ → ℂ := fun z a => g (z + a) with hf
  -- the periodic mean vanishes everywhere on `ℍ`
  have hper : ∀ z : ℂ, z ∈ upper → ∀ a : ℝ, g (z + ((a + N : ℝ) : ℂ)) = g (z + a) := by
    intro z hz a
    have hz' := hmem (a := a) hz
    obtain ⟨γ, hγ, he⟩ := smul_add_nat_eq N σ ⟨z + a, hz'⟩
    have e1 : g (z + ((a + N : ℝ) : ℂ)) = G (((N : ℤ) : ℝ) +ᵥ (⟨z + a, hz'⟩ : ℍ)) := by
      have : z + ((a + N : ℝ) : ℂ) = ((((N : ℤ) : ℝ) +ᵥ (⟨z + a, hz'⟩ : ℍ) : ℍ) : ℂ) := by
        simp [UpperHalfPlane.coe_vadd]; ring
      rw [this, hg, CompactQuotientGreen.coord_coe]
    rw [e1, hg]
    have e2 : G (((N : ℤ) : ℝ) +ᵥ (⟨z + a, hz'⟩ : ℍ)) = G ⟨z + a, hz'⟩ := by
      simp only [hG]; rw [he, hinv γ hγ]
    rw [e2]
    exact (CompactQuotientGreen.coord_coe G ⟨z + a, hz'⟩).symm
  have hH : ∀ z ∈ upper, ∫ a, f z a ∂μ = 0 := by
    intro z hz
    have hy0 : 0 < z.im := hz
    have hp : Function.Periodic (fun a : ℝ => g ((a : ℂ) + (z.im : ℂ) * Complex.I)) (N : ℝ) := by
      intro a
      have := hper ((z.im : ℂ) * Complex.I) (by simpa [upper] using hy0) a
      simpa [add_comm] using this
    have h0 := hmean z.im hy0
    have hlin : ∀ a : ℝ, F (σ • horizontal z.im hy0 a) = g ((a : ℂ) + (z.im : ℂ) * Complex.I) := by
      intro a
      have : (((horizontal z.im hy0 a : ℍ)) : ℂ) = (a : ℂ) + (z.im : ℂ) * Complex.I := by
        simp [horizontal, Complex.ext_iff]
      rw [← this, hg, CompactQuotientGreen.coord_coe]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have e0 : ∫ a in (0:ℝ)..N, g ((a : ℂ) + (z.im : ℂ) * Complex.I) = 0 := by
      rw [intervalIntegral.integral_of_le hN, ← integral_Ico_eq_integral_Ioc, ← h0]
      exact setIntegral_congr_fun measurableSet_Ico (fun a _ => (hlin a).symm)
    have e1 : ∫ a, f z a ∂μ = ∫ a in (0:ℝ)..N, g ((a + z.re : ℝ) + (z.im : ℂ) * Complex.I) := by
      rw [hμ, intervalIntegral.integral_of_le hN, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico (fun a _ => ?_)
      simp only [hf]
      congr 1
      apply Complex.ext <;> simp [add_comm]
    rw [e1]
    have := intervalIntegral.integral_comp_add_right (fun x : ℝ => g ((x : ℂ) + (z.im : ℂ) * Complex.I))
      (a := 0) (b := N) z.re
    rw [this, add_comm (N : ℝ) z.re, zero_add, hp.intervalIntegral_add_eq z.re 0, zero_add, e0]
  have hupper : ∀ x ∈ upper, ∀ a : ℝ, x + (a : ℂ) ∈ upper := fun x hx a => hmem hx
  have hmeas : ∀ x ∈ upper, AEStronglyMeasurable (f x) μ := by
    intro x hx
    refine Continuous.aestronglyMeasurable ?_
    exact hGsm.continuousOn.comp_continuous (continuous_const.add Complex.continuous_ofReal)
      (fun a => hupper x hx a)
  have hC2 : ∀ᵐ a ∂μ, ContDiffOn ℝ 2 (fun x => f x a) upper := by
    refine Filter.Eventually.of_forall fun a => ?_
    exact (hGsm.of_le (by simp)).comp ((contDiff_id.add contDiff_const).contDiffOn)
      (fun x hx => hupper x hx a)
  have hbd : ∀ x₀ ∈ upper, ∃ ε > 0, ball x₀ ε ⊆ upper ∧ ∀ k ≤ 2, ∃ bd : ℝ → ℝ, Integrable bd μ ∧
      ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ ε, ‖iteratedFDeriv ℝ k (fun x => f x a) x‖ ≤ bd a := by
    intro x₀ hx₀
    have hy0 : 0 < x₀.im := hx₀
    refine ⟨x₀.im / 2, by positivity, ?_, ?_⟩
    · intro x hx
      have := abs_im_le_norm (x - x₀)
      rw [mem_ball, dist_eq_norm] at hx
      have h2 : |(x - x₀).im| < x₀.im / 2 := lt_of_le_of_lt this hx
      have h3 := (abs_lt.mp h2).1
      simp only [Complex.sub_im] at h3
      show 0 < x.im
      linarith
    · intro k hk
      set K : Set ℂ := (fun p : ℂ × ℝ => p.1 + (p.2 : ℂ)) '' (closedBall x₀ (x₀.im / 2) ×ˢ Icc (0 : ℝ) N)
        with hK
      have hKc : IsCompact K :=
        (isCompact_closedBall _ _ |>.prod isCompact_Icc).image
          (continuous_fst.add (Complex.continuous_ofReal.comp continuous_snd))
      have hKu : K ⊆ upper := by
        rintro _ ⟨⟨x, a⟩, ⟨hx, -⟩, rfl⟩
        have := abs_im_le_norm (x - x₀)
        rw [mem_closedBall, dist_eq_norm] at hx
        have h2 : |(x - x₀).im| ≤ x₀.im / 2 := this.trans hx
        have h3 := (abs_le.mp h2).1
        simp only [Complex.sub_im] at h3
        show 0 < (x + (a : ℂ)).im
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]
        linarith
      have hcont : ContinuousOn (iteratedFDeriv ℝ k g) upper := by
        have := (hGsm.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast (by simp : (k : ℕ∞ω) ≤ ∞))
          (upper_open.uniqueDiffOn))
        exact this.congr (fun x hx => (iteratedFDerivWithin_of_isOpen k upper_open hx).symm)
      obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hKu)
      refine ⟨fun _ => C, integrable_const _, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ico] with a ha x hx
      have e : iteratedFDeriv ℝ k (fun x => f x a) x = iteratedFDeriv ℝ k g (x + a) := by
        simp only [hf]
        rw [iteratedFDeriv_comp_add_right]
      rw [e]
      refine hC _ ⟨(x, a), ⟨?_, ⟨ha.1, ha.2.le⟩⟩, rfl⟩
      exact ball_subset_closedBall hx
  have hx₀ : ((y : ℂ) * Complex.I) ∈ upper := by simpa [upper] using hy
  obtain ⟨hL, -⟩ := hypLap_integral upper_open hmeas hC2 hbd hx₀
  have hz : (fun x => ∫ a, f x a ∂μ) =ᶠ[𝓝 ((y : ℂ) * Complex.I)] fun _ => (0 : ℂ) := by
    filter_upwards [upper_open.mem_nhds hx₀] with x hx using hH x hx
  rw [MobiusLaplacian.hypLap_congr hz] at hL
  have h0 : hypLap (fun _ : ℂ => (0 : ℂ)) ((y : ℂ) * Complex.I) = 0 := by
    simp [hypLap, LaplacianProduct.lap_const]
  rw [h0] at hL
  have hDt : ∀ (h : ℂ → ℂ) (a : ℝ) (v : ℂ), D (fun x => h (x + (a : ℂ))) v = fun x => D h v (x + a) := by
    intro h a v; funext x; simp only [D]; rw [fderiv_comp_add_right]
  have hpt : ∀ a : ℝ, hypLap (fun x => f x a) ((y : ℂ) * Complex.I) =
      CompactQuotientGreen.Delta F (σ • horizontal y hy a) := by
    intro a
    have e1 : hypLap (fun x => f x a) ((y : ℂ) * Complex.I) = hypLap g (((y : ℂ) * Complex.I) + a) := by
      simp only [hf, hypLap, lap, hDt]
      simp
    have e2 : (((y : ℂ) * Complex.I) + a) = ((horizontal y hy a : ℍ) : ℂ) := by
      apply Complex.ext <;> simp [horizontal]
    have e3 := Period.Delta_comp_smul σ (hsm.of_le (by simp)) (horizontal y hy a)
    rw [e1, e2]
    change CompactQuotientGreen.Delta G (horizontal y hy a) = _
    exact e3
  exact (integral_congr_ae (Filter.Eventually.of_forall hpt)).symm.trans hL.symm

end DirichletWeylBound.POS
