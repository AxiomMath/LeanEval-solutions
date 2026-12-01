module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticResidueVolume
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCompactCurve
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticCompactRegularization
open Complex MeasureTheory Set PoincareUnfolding QuadraticConstantPairing
open EisensteinRegularizedContinuation EisensteinCoefficientUniform
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- Actual pole-removed compact incomplete-Eisenstein pairing in the original strip. -/
def pair (χ : DirichletCharacter ℂ q) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ z in cuspStrip, conj (PoincareSeries.seed 0 φ z)*regularizedE χ s (z.re,z.im)

lemma analytic_pair (χ : DirichletCharacter ℂ q) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) :
    AnalyticOnNhd ℂ (pair χ φ) spectralDomain := by
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun s z => conj (PoincareSeries.seed 0 φ z)*regularizedE χ s (z.re,z.im))
    (fun s => ((PoincareSeries.continuous_seed 0 φ hφ).star.mul
      (EisensteinCompactCurve.continuous_regularized χ s)).aestronglyMeasurable) isOpen_spectralDomain
  · exact ae_of_all _ (fun z => (analyticOnNhd_const.mul
      (analyticOnNhd_regularizedE χ z.im_pos)).differentiableOn)
  · intro K hK hKD
    obtain ⟨B,hB,hbound⟩ := EisensteinCompactFull.regularized_bound χ hK hKD (b:=b) ha
    refine ⟨fun z => ‖PoincareSeries.seed 0 φ z‖*B,
      (ContinuedEisensteinCompact.integrable_seed 0 φ hφ ha hs).norm.mul_const B,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_cuspStrip] with z hz s hsz
    rw [norm_mul,norm_conj]
    by_cases hzero : φ z.im=0
    · simp [PoincareSeries.seed,hzero]
    · exact mul_le_mul_of_nonneg_left (hbound s hsz (z.re,z.im) (hs hzero)) (norm_nonneg _)

lemma pair_eq (χ : DirichletCharacter ℂ q) (φ : ℝ → ℂ) {s : ℂ} (hs : s≠1) :
    pair χ φ s=(s-1)*ContinuedEisensteinCompact.pair χ 0 φ s := by
  unfold pair ContinuedEisensteinCompact.pair
  simp_rw [regularizedE_eq χ hs]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by ring)

lemma integral_seed (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ⊆Icc a b) :
    (∫ z in cuspStrip,PoincareSeries.seed 0 φ z)=moment φ := by
  rw [cuspStrip_integral_coordinates _ (ContinuedEisensteinCompact.integrable_seed 0 φ hφ ha hs)]
  unfold moment
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  have he : (fun x : ℝ => complexLift (PoincareSeries.seed 0 φ) (⟨x,y⟩:ℂ))=
      fun _ => φ y/(y:ℂ)^2 := by
    funext x
    simp [complexLift,PoincareSeries.seed,UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨x,y⟩:ℂ)) hy,
      UpperHalfPlane.im,Complex.real_smul,div_eq_mul_inv,inv_pow,mul_comm]
  rw [he]
  simp

/-- The exact compact pairing residue is the same actual rank-one constant correction. -/
theorem pair_one (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ⊆Icc a b) :
    pair χ φ 1=conj (moment φ)/(QuadraticConstantVector.covolume q:ℂ) := by
  unfold pair
  simp_rw [QuadraticResidueVolume.regularized_one q χ hχ]
  rw [integral_mul_const,integral_conj,integral_seed φ hφ ha hs]
  rfl

end DirichletWeylBound.QuadraticCompactRegularization
