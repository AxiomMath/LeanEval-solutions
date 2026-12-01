module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFEConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.InfiniteWeightedAFESpectral
open Complex MeasureTheory CubicAFEIndex OriginalCubicSpectralBasis OriginalWeightedAFETrace
open InfiniteWeightedAFEConvergence
variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The full cusp spectral summand uses the actual LOW harmonic weight and central value. -/
def cuspMoment (B : Basis χ) (k : B.ι) : ℂ :=
  OriginalFiniteCubicMoment.multiplier B (fun lam => (OriginalLowSpectralWeight.weight T lam:ℂ)) k*B.central k^3

/-- The selected sixth integrand retains the actual inverse-character Fricke orientation. -/
def sixth (t : ℝ) : ℂ := SpectralTest.lowTest T (t:ℂ)*(FrickeOrientedMoment.naturalSixth χ t:ℂ)

lemma cusp_sum (B : Basis χ) (hprimitive : χ.IsPrimitive) (k : B.ι) :
    (∑'p,cusp T hT χ B p k)=cuspMoment T χ B k := by
  classical
  simp only [cusp,OriginalBilinearInterchange.cusp,OriginalWeightedAFETrace.cusp_product]
  by_cases he : B.parity k=1
  · simp only [he,ite_true]
    have heq (p:EisensteinAFE.CubicIndex q) : coefficient p*WeightedCubicNormalization.cuspProduct T B p k=
        4*(OriginalFiniteCubicMoment.multiplier B (fun lam => (OriginalLowSpectralWeight.weight T lam:ℂ)) k*
          OriginalFiniteCubicMoment.term B k p) := by
      rw [coefficient,div_mul_eq_mul_div,mul_div_assoc,WeightedCubicNormalization.cusp_afe]
      rfl
    simp_rw [heq]
    rw [tsum_mul_left,tsum_mul_left,cuspMoment,OriginalFiniteCubicMoment.central_cube B hprimitive k he]
    ring
  · rw [cuspMoment,B.central_odd k ((B.sign k).resolve_left he)]
    simp [he]

include hT in
/-- Genuine joint absolute convergence implies absolute convergence of the full central cubic series. -/
lemma summable_cusp (B : Basis χ) (hprimitive : χ.IsPrimitive) : Summable (fun k => ‖cuspMoment T χ B k‖) := by
  have hs := (InfiniteWeightedAFEConvergence.cusp_joint T hT χ B).prod_symm
  apply hs.prod.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro k
  rw [←cusp_sum T hT χ B hprimitive k]
  exact norm_tsum_le_tsum_norm (hs.prod_factor k)

/-- Countably simultaneous coefficient identities and the genuine Eisenstein AFE identify the full density. -/
lemma density_sum_ae (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    (fun t:ℝ => ∑'p,density T hT χ hχ p t)=ᵐ[volume] sixth T χ := by
  have hne : χ≠1 := fun h => hχ (by rw [h,one_pow])
  have hall : ∀ᵐt:ℝ,∀p:EisensteinAFE.CubicIndex q,
      FiniteSpectralCutoffTrace.density χ hχ (rightVector T hT χ p) (leftVector T hT χ p) t=
        WeightedCubicNormalization.continuousProduct T χ p t :=
    ae_all_iff.mpr (OriginalWeightedAFETrace.density_ae T hT χ hχ)
  filter_upwards [hall] with t ht
  have heq (p:EisensteinAFE.CubicIndex q) : density T hT χ hχ p t=
      4*(SpectralTest.lowTest T (t:ℂ)*(ActualFrickeDensity.actualDensity χ t:ℂ)*EisensteinAFE.cubicTerm χ (-t) p) := by
    rw [density,OriginalBilinearInterchange.density,ht p,coefficient,div_mul_eq_mul_div,mul_div_assoc,
      WeightedCubicNormalization.continuous_afe]
  simp_rw [heq]
  rw [tsum_mul_left,tsum_mul_left,EisensteinAFE.tsum_cubicTerm χ hprimitive hne (-t),sixth,
    FrickeOrientedMoment.naturalSixth_eq_reflected]
  push_cast
  ring

include hT in
/-- The full actual selected sixth integral is genuinely integrable on the whole real line. -/
lemma integrable_sixth (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) : Integrable (sixth T χ) :=
  (InfiniteWeightedAFEConvergence.integrable_density_sum T hT χ hχ).congr
    (density_sum_ae T hT χ hprimitive hχ)

end DirichletWeylBound.InfiniteWeightedAFESpectral
