module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCommonSeedBesselIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortIsometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortCommonSeedBessel
open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

lemma profile_energy {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    IntegrableOn (fun y : ℝ => ‖LogSchwartzSeed.seed
      (AdmissibleShortSchwartz.scaledProfile (2*Real.pi) T Δ hΔ hT) y‖^2/y^2) (Ioi 0) := by
  simpa only [←AdmissibleShortSchwartz.original_seed hΔ hT] using
    (AdmissibleShortIsometry.original_isometry hΔ hT).1

lemma measurable_seed {T Δ : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Measurable (OriginalKLAdmissibleShort.seed T Δ) := by
  rw [AdmissibleShortSchwartz.original_seed hΔ hT]
  exact LogSchwartzSeed.measurable (AdmissibleShortSchwartz.scaledProfile _ _ _ hΔ hT).continuous.measurable

/-- The actual original mixed short seeds satisfy the noncompact U/J identity. -/
theorem original {T Δ U Θ X : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hΘ : 1≤Θ) (hU : Θ^2≤U) (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLAdmissibleShort.seed T Δ) (OriginalKLAdmissibleShort.seed U Θ) X=
      (2*I*(X:ℂ)/(Real.pi:ℂ))*∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLAdmissibleShort.seed T Δ)*
        conj (OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLAdmissibleShort.seed U Θ)) := by
  rw [AdmissibleShortSchwartz.original_seed hΔ hT,AdmissibleShortSchwartz.original_seed hΘ hU]
  exact SchwartzCommonSeedBesselIdentity.value _ _ (profile_energy hΔ hT) (profile_energy hΘ hU) hX

theorem roots {T Δ U Θ X : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hΘ : 1≤Θ) (hU : Θ^2≤U) (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLAdmissibleShort.seed T Δ) (OriginalKLAdmissibleShort.seed U Θ) X=
      (2*I*(X:ℂ)/(Real.pi:ℂ))*∫t : ℝ,(t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
        AdmissibleShortRoot.root T Δ (t:ℂ)*conj (AdmissibleShortRoot.root U Θ (t:ℂ)) := by
  simpa only [OriginalKLAdmissibleShort.real_transform hΔ hT,OriginalKLAdmissibleShort.real_transform hΘ hU]
    using original hΔ hT hΘ hU hX

lemma spectral_integrable {T Δ U Θ x : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hΘ : 1≤Θ) (hU : Θ^2≤U) (hx : 0<x) :
    Integrable (fun t : ℝ => (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) x*
      AdmissibleShortRoot.root T Δ (t:ℂ)*conj (AdmissibleShortRoot.root U Θ (t:ℂ))) := by
  have hi := SchwartzCommonSeedBesselIdentity.integrable _ _ (profile_energy hΔ hT) (profile_energy hΘ hU) hx
  simpa only [←AdmissibleShortSchwartz.original_seed hΔ hT,←AdmissibleShortSchwartz.original_seed hΘ hU,
    OriginalKLAdmissibleShort.real_transform hΔ hT,OriginalKLAdmissibleShort.real_transform hΘ hU] using hi

lemma root_product (T Δ t : ℝ) :
    AdmissibleShortRoot.root T Δ (t:ℂ)*conj (AdmissibleShortRoot.root T Δ (t:ℂ))=
      AdmissibleShortTest.test T Δ (t:ℂ)/(Real.cosh (Real.pi*t):ℂ) := by
  have he := AdmissibleShortRoot.normalization T Δ t
  have hr : ((AdmissibleShortTest.test T Δ (t:ℂ)).re:ℂ)=AdmissibleShortTest.test T Δ (t:ℂ) := by
    rw [AdmissibleShortTest.real_eq,SpectralTest.shortTest_real]
    simp only [←ofReal_mul,ofReal_re]
  rw [Complex.mul_conj']
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')).mpr
  rw [←ofReal_pow,←ofReal_mul,←hr]
  exact congrArg Complex.ofReal (by nlinarith [he])

/-- Exact NEW test: its polynomial factor and full paired-sech tails are retained. -/
theorem plus_transform {T Δ X : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hX : 0<X) :
    CommonSeedUniversalKernel.value (OriginalKLAdmissibleShort.seed T Δ) (OriginalKLAdmissibleShort.seed T Δ) X=
      ((X:ℂ)/(Real.pi:ℂ))*PlusBesselTransform.transform
        (fun t : ℝ => AdmissibleShortTest.test T Δ (t:ℂ)) (4*Real.pi*X) := by
  rw [roots hΔ hT hΔ hT hX,PlusBesselTransform.transform]
  have he (t : ℝ) : (t:ℂ)*BesselJ.J (I*(2*t:ℝ)) (4*Real.pi*X)*
      AdmissibleShortRoot.root T Δ (t:ℂ)*conj (AdmissibleShortRoot.root T Δ (t:ℂ))=
      PlusBesselTransform.kernel (fun t : ℝ => AdmissibleShortTest.test T Δ (t:ℂ)) (4*Real.pi*X) t := by
    rw [mul_assoc ((t:ℂ)*BesselJ.J _ _),root_product]
    unfold PlusBesselTransform.kernel
    ring
  simp_rw [he]
  ring

/-- Absolute convergence of the literal plus-transform kernel for the NEW test. -/
lemma plus_integrable {T Δ x : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T) (hx : 0<x) :
    Integrable (PlusBesselTransform.kernel (fun t : ℝ => AdmissibleShortTest.test T Δ (t:ℂ)) x) := by
  apply (spectral_integrable hΔ hT hΔ hT hx).congr
  filter_upwards [] with t
  rw [mul_assoc ((t:ℂ)*BesselJ.J _ _),root_product]
  unfold PlusBesselTransform.kernel
  ring

lemma physical_integrable {T Δ U Θ X : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hΘ : 1≤Θ) (hU : Θ^2≤U) (hX : 0<X) :
    Integrable (Function.uncurry (CommonSeedUniversalKernel.integrand
      (OriginalKLAdmissibleShort.seed T Δ) (OriginalKLAdmissibleShort.seed U Θ) X))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  rw [AdmissibleShortSchwartz.original_seed hΔ hT,AdmissibleShortSchwartz.original_seed hΘ hU]
  exact UniversalLogKernelCoordinates.integrable _ _ hX

lemma tendsto_value {T Δ U Θ X : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hΘ : 1≤Θ) (hU : Θ^2≤U) (hX : 0<X) :
    Tendsto (fun k : ℕ => CommonSeedUniversalKernel.value
      (PositiveSeedApproximation.approximation k (OriginalKLAdmissibleShort.seed T Δ))
      (PositiveSeedApproximation.approximation k (OriginalKLAdmissibleShort.seed U Θ)) X) atTop
      (𝓝 (CommonSeedUniversalKernel.value (OriginalKLAdmissibleShort.seed T Δ)
        (OriginalKLAdmissibleShort.seed U Θ) X)) :=
  UniversalKernelCutoffLimit.tendsto_value (measurable_seed hΔ hT) (measurable_seed hΘ hU) hX
    (physical_integrable hΔ hT hΘ hU hX)

lemma tendsto_L1 {T Δ U Θ X : ℝ} (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hΘ : 1≤Θ) (hU : Θ^2≤U) (hX : 0<X) :
    Tendsto (fun k : ℕ => ∫p : ℝ×ℝ,‖CommonSeedUniversalKernel.integrand
      (PositiveSeedApproximation.approximation k (OriginalKLAdmissibleShort.seed T Δ))
      (PositiveSeedApproximation.approximation k (OriginalKLAdmissibleShort.seed U Θ)) X p.1 p.2-
        CommonSeedUniversalKernel.integrand (OriginalKLAdmissibleShort.seed T Δ)
          (OriginalKLAdmissibleShort.seed U Θ) X p.1 p.2‖
      ∂((volume.restrict (Ioi (0:ℝ))).prod volume)) atTop (𝓝 (0:ℝ)) :=
  UniversalKernelCutoffLimit.tendsto_L1 (measurable_seed hΔ hT) (measurable_seed hΘ hU) hX
    (physical_integrable hΔ hT hΘ hU hX)

end DirichletWeylBound.AdmissibleShortCommonSeedBessel
