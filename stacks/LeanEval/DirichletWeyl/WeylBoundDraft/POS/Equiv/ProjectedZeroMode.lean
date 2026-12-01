module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ProjectedLiftExpDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ProjectedZeroModeCusp

set_option maxSynthPendingDepth 3

/-!
# Vanishing of the `x`-mean of the rectangular projected lifts

For `F` cuspidal (`Γ₀(N)`-invariant, zero mean on the principal domain, zero horocycle means at
every cusp) and a
component `r` with trivial `T`-phase, the `x`-mean of `θ*F_r` along every horocycle vanishes.

* `xmean_of_zero_sum`: reduction (via `ProjectedLiftExpDecay.lift_series`) to the vanishing of the
*isotropic
  sum* `∑'_{Q=0} wperiod`;
* `zero_sum`: the isotropic sum vanishes (orbit unfolding; `zero_sum_nonzero`, `zero_sum_zero`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ProjectedZeroMode
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup TernaryThetaCosetTranslation
    TernaryThetaFrequency
open TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularVectorKernel TernaryThetaPrincipalDomain TernaryThetaDomainPairing
open ProjectedLiftExpDecay TernaryThetaAffineSourceDual TernaryThetaSelectedDilation
    TernaryTraceZero

variable (N : ℕ) [NeZero N]

/-- Index set of the projected lattice sum: `(h, w)` with `h` in the finite source image. -/
abbrev Idx : Type := image N × (Fin 3 → ℤ)

/-- The quadratic form value at the lattice point `i = (h, w)` of the component `h r`. -/
def Qf (r : Residues (width N) (period N)) (i : Idx N) : ℝ :=
  TernaryTraceZero.quadratic (point _ _ (i.1.1 r) i.2)

/-- The isotropic sum: sum of the Gaussian periods over the lattice points with `Q = 0`. -/
def isoSum (b : Bool) (F : ℍ → ℂ) (r : Residues (width N) (period N)) (v : ℝ) : ℂ :=
  ∑' i : Idx N, if Qf N r i = 0 then wperiod b F N (i.1.1 r) i.2 v else 0

variable {N}

/-- Mean of a series of integral frequencies over a whole number of periods. -/
theorem mean_series {ι : Type*} [Countable ι] (Q : ι → ℝ) (a : ι → ℂ) (hs : Summable (fun i => ‖a
    i‖))
    (hint : ∀ i, ∃ n : ℤ, Q i = n) (P : ℕ) (hP : 0 < P) :
    (∫ x in Ico 0 (P : ℝ), ∑' i, e (Q i * x) * a i) = P * ∑' i, (if Q i = 0 then a i else 0) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hint_i : ∀ i, Integrable (fun y : ℝ => e (Q i * y) * a i) (volume.restrict (Ico 0 (P : ℝ)))
      := by
    intro i
    have : Continuous (fun y : ℝ => e (Q i * y) * a i) := by
      unfold e; fun_prop
    exact this.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hnorm : ∀ i, ∫ y in Ico 0 (P : ℝ), ‖e (Q i * y) * a i‖ = P * ‖a i‖ := by
    intro i
    simp only [norm_mul, norm_e, one_mul]
    simp [setIntegral_const, Real.volume_real_Ico_of_le hP'.le]
  have hex2 := integral_tsum_of_summable_integral_norm hint_i (by simpa only [hnorm] using
      (hs.mul_left (P : ℝ)))
  have hper : ∀ i, ∫ y in Ico 0 (P : ℝ), e (Q i * y) * a i = P * (if Q i = 0 then a i else 0) := by
    intro i
    by_cases hq : Q i = 0
    · simp [hq, e, setIntegral_const, Real.volume_real_Ico_of_le hP'.le]
    · obtain ⟨n, hn⟩ := hint i
      have hn0 : (n : ℝ) ≠ 0 := hn ▸ hq
      have hc : (2 * Real.pi * n : ℂ) * Complex.I ≠ 0 := by
        have : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast hn0)
        simp [Real.pi_ne_zero, this, Complex.I_ne_zero]
      have h1 : ∀ y : ℝ, e (Q i * y) = Complex.exp (((2 * Real.pi * n : ℂ) * Complex.I) * (y : ℂ))
          := by
        intro y; unfold e; rw [hn]; congr 1; push_cast; ring
      have h2 : Complex.exp (((2 * Real.pi * n : ℂ) * Complex.I) * ((P : ℝ) : ℂ)) = 1 := by
        rw [← h1, hn]
        have := e_int (n * P)
        simpa using this
      rw [if_neg hq, mul_zero, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
          hP'.le,
        show (fun y : ℝ => e (Q i * y) * a i) = fun y : ℝ => Complex.exp (((2 * Real.pi * n : ℂ) *
            Complex.I) * (y : ℂ)) * a i from
          funext fun y => by rw [h1 y],
        intervalIntegral.integral_mul_const, integral_exp_mul_complex hc, h2]
      simp
  rw [← hex2]
  simp_rw [hper]
  rw [tsum_mul_left]

/-- Integrality of all the frequencies when the `T`-phase is trivial. -/
theorem qf_int (r : Residues (width N) (period N))
    (hr : TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r = 1) (i : Idx N) :
    ∃ n : ℤ, Qf N r i = n := by
  have h2 : e (Qf N r i) = 1 := by
    have : e (TernaryTraceZero.quadratic (point _ _ (i.1.1 r) i.2)) =
        TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r := by
      rw [TernaryThetaRectangularVectorTranslation.tPhase_point]
      obtain ⟨gg, hgg⟩ := i.1.2
      have : i.1.1 r = TernaryThetaAffineSourceAction.act gg r := by rw [← hgg]; rfl
      rw [this, TernaryThetaAffineSourcePhases.tPhase_act]
    rw [← hr]; exact this
  unfold e at h2
  rw [Complex.exp_eq_one_iff] at h2
  obtain ⟨n, hn⟩ := h2
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  have h3 : (2 * Real.pi * Qf N r i : ℝ) = n * (2 * Real.pi) := by
    simpa using this
  have := Real.pi_pos
  nlinarith [h3]

/-- **Reduction.**  If the isotropic sum vanishes, the `x`-mean of the projected lift vanishes
(for a component with trivial `T`-phase). -/
theorem xmean_of_isoSum (b : Bool) {F : ℍ → ℂ} (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N))
    (hr : TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r = 1)
    (v : ℝ) (hv : 0 < v) (hz : isoSum N b F r v = 0) :
    (∫ x in Set.Ico (0 : ℝ) ((4 * N : ℕ) : ℝ),
      (if b then TernaryThetaAffineProjectedLifts.odd N F r else
          TernaryThetaAffineProjectedLifts.even N F r)
        (TernaryThetaKernelCoefficient.horizontal v hv x)) = 0 := by
  have hsumf : Summable (fun i : Idx N => ‖wperiod b F N (i.1.1 r) i.2 v‖) := by
    have hfib : ∀ h : image N, Summable (fun w : Fin 3 → ℤ => wperiod b F N (h.1 r) w v) := fun h =>
      (summable_wperiod N hF hd (h.1 r) b v hv).of_norm_bounded fun w =>
          norm_integral_le_integral_norm _
    exact (summable_prod_fin (fun i : Idx N => wperiod b F N (i.1.1 r) i.2 v)
      (fun h => hfib h)).1.norm
  have hL : ∀ x : ℝ, (if b then TernaryThetaAffineProjectedLifts.odd N F r else
      TernaryThetaAffineProjectedLifts.even N F r)
        (TernaryThetaKernelCoefficient.horizontal v hv x) =
      ((coveringDegree N : ℂ)⁻¹ * (Fintype.card (image N) : ℂ)⁻¹ * (cf b v : ℂ)) *
        ∑' i : Idx N, e (Qf N r i * x) * wperiod b F N (i.1.1 r) i.2 v := by
    intro x
    have := lift_series N hF hd r b (TernaryThetaKernelCoefficient.horizontal v hv x)
    cases b <;> exact this
  simp_rw [hL]
  rw [integral_const_mul, mean_series (Qf N r) (fun i => wperiod b F N (i.1.1 r) i.2 v) hsumf
    (qf_int r hr) (4 * N) (by have := NeZero.pos N; omega)]
  have : (∑' i : Idx N, if Qf N r i = 0 then wperiod b F N (i.1.1 r) i.2 v else 0) = 0 := hz
  rw [this]; simp

section Main
open TernaryThetaPrincipalDomain OrbitUnfolding

variable (b : Bool) {F : ℍ → ℂ} (hF : Continuous F) (hd : AllCuspDecay F)
  (r : Residues (width N) (period N)) (v : ℝ) (hv : 0 < v)

include hF hd hv in
lemma integrableOn_aFam (i : IdxR N r) :
    IntegrableOn (fun z => star (F z) * aFam b v r i z) (domain N) := by
  unfold aFam
  by_cases h : Good r i.val
  · simp only [if_pos h]
    refine (integrable_wterm N hF hd (i.val.1.1 r) b v hv i.val.2).congr (ae_of_all _ fun z => ?_)
    exact congrArg (fun x : ℝ => star (F z) * (x : ℂ)) (Phi_param_eq b v _ _ z).symm
  · simp [h]

include hF hd hv in
lemma summable_aFam_norm :
    Summable (fun i : IdxR N r => ∫ z in domain N, ‖star (F z) * aFam b v r i z‖) := by
  have hfib : ∀ h : image N, Summable (fun w : Fin 3 → ℤ => ∫ z in domain N,
      ‖star (F z) * ((wt b (halfSource z) (point (width N) (period N) (h.1 r) w) *
        Eg v (halfSource z) (point (width N) (period N) (h.1 r) w) : ℝ) : ℂ)‖) :=
    fun h => summable_wperiod N hF hd (h.1 r) b v hv
  have hsum : Summable (fun i : Idx N => ∫ z in domain N,
      ‖star (F z) * ((wt b (halfSource z) (point (width N) (period N) (i.1.1 r) i.2) *
        Eg v (halfSource z) (point (width N) (period N) (i.1.1 r) i.2) : ℝ) : ℂ)‖) := by
    have := (summable_prod_fin (fun i : Idx N => ((∫ z in domain N,
      ‖star (F z) * ((wt b (halfSource z) (point (width N) (period N) (i.1.1 r) i.2) *
        Eg v (halfSource z) (point (width N) (period N) (i.1.1 r) i.2) : ℝ) : ℂ)‖ : ℝ) : ℂ))
      (fun h => Complex.ofRealCLM.summable (hfib h))).1
    exact Complex.summable_ofReal.mp this
  refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun z => norm_nonneg _) (fun i => ?_)
      hsum
  by_cases h : Good r i.val
  · refine le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))
    beta_reduce
    unfold aFam
    rw [if_pos h]
    exact congrArg (fun x : ℝ => ‖star (F z) * (x : ℂ)‖) (Phi_param_eq b v _ _ z)
  · have : ∀ z, aFam b v r i z = 0 := fun z => by unfold aFam; rw [if_neg h]
    simp only [this, mul_zero, norm_zero, integral_zero]
    exact integral_nonneg fun z => norm_nonneg _

lemma qf_iff (i : image N × (Fin 3 → ℤ)) :
    Qf N r i = 0 ↔ quadratic (parameter N (coord r i)) = 0 := by
  unfold Qf
  have : parameter N (coord r i) = dilateVector (point (width N) (period N) (i.1.1 r) i.2) := rfl
  rw [this, quadratic_dilate]

include hF hd hv in
lemma wperiod_of_zero (hmean : (∫ z in domain N, star (F z)) = 0) (i : image N × (Fin 3 → ℤ))
    (h0 : parameter N (coord r i) = 0) : wperiod b F N (i.1.1 r) i.2 v = 0 := by
  rw [wperiod_eq]
  have e : ∀ z : ℍ, star (F z) * ((Phi b v z (parameter N (coord r i)) : ℝ) : ℂ) =
      star (F z) * (((if b then 0 else 1 : ℝ)) : ℂ) := fun z => by
    rw [h0, Phi_zero]
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  rw [integral_mul_const, hmean, zero_mul]

end Main

/-- **EQ-D2b leaf C(b), analytic core.**  The isotropic sum vanishes for cuspidal `F`
(orbit unfolding of the isotropic lattice points under `Γ(N)`, strips at the attached cusps,
`cusp_mean`;
`w = 0` terms by `mean`). -/
theorem isoSum_eq_zero (b : Bool) {F : ℍ → ℂ} (hF : Continuous F) (hd : AllCuspDecay F)
    (hinv : ∀ g : Gamma0 N, ∀ z : ℍ, F (g.val • z) = F z)
    (hmean : (∫ z in domain N, star (F z)) = 0)
    (hcusp : ∀ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ (y : ℝ) (hy : 0 < y),
      (∫ x in Set.Ico (0 : ℝ) (N : ℝ), F (σ • TernaryThetaKernelCoefficient.horizontal y hy x)) = 0)
    (r : Residues (width N) (period N)) (v : ℝ) (hv : 0 < v) : isoSum N b F r v = 0 := by
  have hFg : ∀ (g : TernaryThetaPrincipalDomain.group N) (z : ℍ), F (g • z) = F z := by
    intro g z
    obtain ⟨a, rfl⟩ := TernaryThetaEffectiveOrbits.projection_surjective N g
    exact hinv (toG0 N a) z
  have hint := integrableOn_aFam b hF hd r v hv
  have hsum := summable_aFam_norm b hF hd r v hv
  have hAUL := OrbitUnfolding.tsum_domain_integral_eq_zero (N := N) (X := IdxR N r) F (aFam b v r)
    hFg (aFam_smul b v r) hint hsum (fun i => by
      by_cases h : Good r i.val
      · exact vanish_stab b v hF hFg hcusp r i h
          ((OrbitUnfolding.stabilizer_period (N := N) F (aFam b v r) hFg (aFam_smul b v r) hint
              hsum i).1)
      · have : ∀ z, aFam b v r i z = 0 := fun z => by unfold aFam; rw [if_neg h]
        simp [this])
  unfold isoSum
  have key : ∀ i : IdxR N r, (if Qf N r i.val = 0 then wperiod b F N (i.val.1.1 r) i.val.2 v else
      0) =
      ∫ z in TernaryThetaPrincipalDomain.domain N, star (F z) * aFam b v r i z := by
    intro i
    by_cases h : Good r i.val
    · rw [if_pos ((qf_iff r i.val).mpr h.1), wperiod_eq]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      beta_reduce
      unfold aFam
      rw [if_pos h]
      rfl
    · have hz : ∀ z, aFam b v r i z = 0 := fun z => by unfold aFam; rw [if_neg h]
      simp only [hz, mul_zero, integral_zero]
      split_ifs with hq
      · have h0 : parameter N (coord r i.val) = 0 := by
          by_contra hne
          exact h ⟨(qf_iff r i.val).mp hq, hne⟩
        exact wperiod_of_zero b hF hd r v hv hmean i.val h0
      · rfl
  exact (tsum_congr key).trans hAUL

end DirichletWeylBound.ProjectedZeroMode
