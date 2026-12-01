module
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitIntervalFourier
import LeanEval.DirichletWeyl.WeylBoundDraft.FourierPartialNorm

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.IntervalFourierL2
open Complex MeasureTheory UnitIntervalFourier CuspFourierPhase Filter
open scoped ENNReal Topology

/-- Literal finite Fourier polynomial on the real unit interval. -/
@[expose] def poly (f : ℝ → ℂ) (s : Finset ℤ) (x : ℝ) : ℂ :=
  ∑ n ∈ s, coeff f n * phase n x

/-- The normalized circle norm is exactly squared scalar mass. -/
theorem norm_sq_integral (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1:ℝ)))) :
    ‖f‖^2 = ∫ t, ‖f t‖^2 ∂AddCircle.haarAddCircle := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (@L2.inner_def (AddCircle (1:ℝ)) ℂ ℂ _ _ _ _ _ f f)
  rw [← integral_re] at h
  · simpa only [← norm_sq_eq_re_inner] using h
  · exact L2.integrable_inner f f

/-- Unit circle Haar integration is literal integration on the chosen unit interval. -/
theorem circle_integral (G : AddCircle (1:ℝ) → ℝ) :
    (∫ t, G t ∂AddCircle.haarAddCircle) = ∫ x in Set.Ico (0:ℝ) 1, G x := by
  rw [AddCircle.integral_haarAddCircle,inv_one,one_smul,
    ← AddCircle.intervalIntegral_preimage (1:ℝ) 0]
  simp only [zero_add,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Ico_eq_integral_Ioc]

/-- The actual periodization belongs to circle L². -/
theorem memLp_lift {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0:ℝ) 1))) :
    MemLp (AddCircle.liftIoc (1:ℝ) 0 f) 2 AddCircle.haarAddCircle := by
  have h : MemLp f 2 (volume.restrict (Set.Ioc (0:ℝ) (0+1))) := by
    simpa only [zero_add,← Measure.restrict_congr_set Ico_ae_eq_Ioc] using hf
  exact h.memLp_liftIoc.haarAddCircle

/-- The lifted L² class has the literal interval coefficients. -/
theorem lift_coeff {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0:ℝ) 1))) (n : ℤ) :
    fourierCoeff ((memLp_lift hf).toLp _) n = coeff f n := by
  rw [fourierCoeff_congr_ae (memLp_lift hf).coeFn_toLp,fourierCoeff_liftIoc_eq]
  simpa only [zero_add] using (coeff_eq_fourierCoeffOn f n).symm

/-- Exact squared-error identity for every literal finite Fourier polynomial. -/
theorem error_identity {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0:ℝ) 1))) (s : Finset ℤ) :
    (∫ x in Set.Ico (0:ℝ) 1, ‖f x - poly f s x‖^2) =
      (∫ x in Set.Ico (0:ℝ) 1, ‖f x‖^2) - ∑ n ∈ s, ‖coeff f n‖^2 := by
  let F := (memLp_lift hf).toLp _
  let P : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1:ℝ))) :=
    ∑ n ∈ s, coeff f n • fourierLp 2 n
  have hp : P =ᵐ[AddCircle.haarAddCircle]
      (fun t => ∑ n ∈ s, coeff f n * fourier n t) := by
    have hall : ∀ᵐ t ∂AddCircle.haarAddCircle, ∀ n : ℤ,
        (fourierLp 2 n : AddCircle (1:ℝ) → ℂ) t = fourier n t :=
      ae_all_iff.mpr (fun n => coeFn_fourierLp 2 n)
    have hsmul : ∀ᵐ t ∂AddCircle.haarAddCircle, ∀ n : ℤ,
        (coeff f n • fourierLp 2 n : Lp ℂ 2 AddCircle.haarAddCircle) t =
          coeff f n * (fourierLp 2 n : AddCircle (1:ℝ) → ℂ) t := by
      apply ae_all_iff.mpr
      intro n
      filter_upwards [Lp.coeFn_smul (coeff f n) (fourierLp 2 n)] with t ht
      simpa only [Pi.smul_apply,smul_eq_mul] using ht
    filter_upwards [Lp.coeFn_finsetSum s (fun n => coeff f n • fourierLp 2 n),hall,hsmul]
      with t ht hall hsmul
    rw [show P t = ∑ n ∈ s, (coeff f n • fourierLp 2 n : Lp ℂ 2 AddCircle.haarAddCircle) t by
      simpa only [Finset.sum_apply] using ht]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hsmul,hall]
  have hid : ‖F-P‖^2 = ‖F‖^2 - ∑ n ∈ s, ‖coeff f n‖^2 := by
    have hi (n : ℤ) : inner ℂ (fourierLp 2 n) F = coeff f n := by
      have hh := (fourierBasis (T := (1:ℝ))).repr_apply_apply F n
      rw [fourierBasis_repr,coe_fourierBasis] at hh
      exact hh.symm.trans (lift_coeff hf n)
    simpa only [hi] using FourierPartialNorm.error_sq (orthonormal_fourier (T := (1:ℝ))) F s
  have hm : MeasurePreserving ((↑) : ℝ → AddCircle (1:ℝ))
      (volume.restrict (Set.Ioc (0:ℝ) 1)) AddCircle.haarAddCircle := by
    simpa only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul]
      using AddCircle.measurePreserving_mk (1:ℝ) 0
  have he : ∀ᵐ (x : ℝ) ∂volume.restrict (Set.Ioc (0:ℝ) 1),
      (F-P) (x : AddCircle (1:ℝ)) = f x - poly f s x ∧ F (x : AddCircle (1:ℝ)) = f x := by
    filter_upwards [hm.quasiMeasurePreserving.ae (Lp.coeFn_sub F P),
      hm.quasiMeasurePreserving.ae (memLp_lift hf).coeFn_toLp,
      hm.quasiMeasurePreserving.ae hp,ae_restrict_mem measurableSet_Ioc] with x hsub hF hP hx
    have hl : F (x : AddCircle (1:ℝ)) = f x := by
      rw [hF,AddCircle.liftIoc_coe_apply (by simpa using hx)]
    refine ⟨?_,hl⟩
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hl,hP]
    simp only [poly,← phase_eq_fourier]
  rw [norm_sq_integral,circle_integral,norm_sq_integral,circle_integral] at hid
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc] at hid ⊢
  convert hid using 1
  · exact (integral_congr_ae (he.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx.1)).symm
  · congr 1
    exact (integral_congr_ae (he.mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx.2)).symm

/-- Uniform squared-mass domination, independent of the finite frequency set. -/
theorem error_le {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0:ℝ) 1))) (s : Finset ℤ) :
    (∫ x in Set.Ico (0:ℝ) 1, ‖f x - poly f s x‖^2) ≤
      ∫ x in Set.Ico (0:ℝ) 1, ‖f x‖^2 := by
  rw [error_identity hf]
  exact sub_le_self _ (Finset.sum_nonneg fun n hn => sq_nonneg _)

/-- Genuine scalar L² convergence along symmetric integer Fourier sums. -/
theorem tendsto_error {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0:ℝ) 1))) :
    Tendsto (fun N : ℕ => ∫ x in Set.Ico (0:ℝ) 1,
      ‖f x - poly f (Finset.Icc (-(N:ℤ)) (N:ℤ)) x‖^2) atTop (𝓝 0) := by
  simp_rw [error_identity hf]
  convert (tendsto_const_nhds (x := ∫ x in Set.Ico (0:ℝ) 1, ‖f x‖^2)).sub
    (FourierPartialNorm.symmetric_hasSum (parseval hf)) using 1
  simp only [sub_self]

end DirichletWeylBound.IntervalFourierL2
