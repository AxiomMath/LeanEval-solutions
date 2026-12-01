module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalWeightedShortAFEVector
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortCubicNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteSpectralCutoffTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.BilinearCoefficientAlgebra

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalWeightedShortAFETrace
open Complex MeasureTheory Set CubicAFEIndex OriginalCubicSpectralBasis
open scoped ComplexConjugate
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Right vector uses n1 and V1(n1/q), separately for each arithmetic index. -/
def rightVector (p : EisensteinAFE.CubicIndex q) : CompactQuotientL2.DomainL2 q :=
  OriginalWeightedShortAFEVector.vector T Δ hΔ hT χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p)
    (right p) (right_pos p)

/-- Left vector uses n2*n3 and V2(d²*n2*n3/q²), separately for each arithmetic index. -/
def leftVector (p : EisensteinAFE.CubicIndex q) : CompactQuotientL2.DomainL2 q :=
  OriginalWeightedShortAFEVector.vector T Δ hΔ hT χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p)
    (left p) (left_pos p)

/-- Actual two-seed cusp product realizes the canonical AFE numerator, including exceptional spectrum. -/
lemma coefficient_product (B : Basis χ) (p : EisensteinAFE.CubicIndex q) (k : B.ι) :
    OriginalPoincareParseval.coefficient χ B.e (rightVector T Δ hΔ hT χ p) k*
      conj (OriginalPoincareParseval.coefficient χ B.e (leftVector T Δ hΔ hT χ p) k)=
      WeightedShortCubicNormalization.cuspProduct T Δ B p k := by
  rw [rightVector,leftVector,OriginalWeightedShortAFEVector.cusp_coefficient,
    OriginalWeightedShortAFEVector.cusp_coefficient]
  have hreal := OriginalCuspCommonCoefficient.conj_coefficient χ (B.vector k) (B.lam k)
    (B.he k) (fun r => B.μ r k) (B.laws k) (left p) (left_pos p)
  have hp := AFEWeightedShortCanonical.product T Δ hΔ hT χ 1 2 (by norm_num) (by norm_num)
    (firstArgument p) (secondArgument p) (firstArgument_pos p) (secondArgument_pos p) (B.positive k)
  calc
    _ = (‖OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1‖^2:ℝ)*
        (OriginalPoincareBessel.transform (Complex.sqrt (1/4-(B.lam k:ℂ))) 1
          (OriginalKLAFEWeightedShort.seed T Δ χ 1 (firstArgument p))*
         conj (OriginalPoincareBessel.transform (Complex.sqrt (1/4-(B.lam k:ℂ))) 1
          (OriginalKLAFEWeightedShort.seed T Δ χ 2 (secondArgument p))))*
        OriginalHeckeNormalization.coefficient χ (B.vector k) (B.lam k) (B.he k) (right p)*
        OriginalHeckeNormalization.coefficient χ (B.vector k) (B.lam k) (B.he k) (left p) := by
      have hρ : ((‖OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1‖^2:ℝ):ℂ)=
          OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1*
            conj (OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1) := by
        rw [Complex.mul_conj'];norm_cast
      simp only [map_mul,starRingEnd_self_apply,hreal,hρ]
      ring
    _ = _ := by rw [hp];rfl

lemma cusp_product (B : Basis χ) (p : EisensteinAFE.CubicIndex q) (k : B.ι) :
    OriginalEvenBilinear.cuspProduct B (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p) k=
      if B.parity k=1 then WeightedShortCubicNormalization.cuspProduct T Δ B p k else 0 := by
  simp only [OriginalEvenBilinear.cuspProduct,coefficient_product]

include hΔ hT
/-- No parity or first-Fourier nonvanishing hypothesis is hidden in the realized cusp series. -/
lemma summable_cusp (B : Basis χ) (p : EisensteinAFE.CubicIndex q) :
    Summable (fun k => ‖if B.parity k=1 then WeightedShortCubicNormalization.cuspProduct T Δ B p k else 0‖) := by
  simpa only [cusp_product] using OriginalEvenBilinear.summable_norm B (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)

/-- Actual selected density equals the literal AFE product at minus t, almost everywhere. -/
lemma density_ae (hχ : χ^2≠1) (p : EisensteinAFE.CubicIndex q) :
    FiniteSpectralCutoffTrace.density χ hχ (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)=ᵐ[volume]
      WeightedShortCubicNormalization.continuousProduct T Δ χ p := by
  have hr := OriginalWeightedShortAFEVector.standard_ae T Δ hΔ hT χ 1 (by norm_num) (firstArgument p)
    (firstArgument_pos p) (right p) (right_pos p) hχ
  have hl := OriginalWeightedShortAFEVector.standard_ae T Δ hΔ hT χ 2 (by norm_num) (secondArgument p)
    (secondArgument_pos p) (left p) (left_pos p) hχ
  filter_upwards [hr,hl] with t ht hu
  unfold FiniteSpectralCutoffTrace.density rightVector leftVector
  rw [ht,hu,RCLike.inner_apply]
  simp only [OriginalKLAFEWeightedShort.real_transform χ 1 (by norm_num) (firstArgument p) (firstArgument_pos p) hΔ hT,
    OriginalKLAFEWeightedShort.real_transform χ 2 (by norm_num) (secondArgument p) (secondArgument_pos p) hΔ hT]
  rw [BilinearCoefficientAlgebra.common_factor,norm_conj]
  simp only [map_mul,starRingEnd_self_apply]
  calc
    _ = (‖FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t)‖^2:ℝ)*
        (AFEWeightedShortPacket.packet T Δ χ 1 (firstArgument p) t*
          conj (AFEWeightedShortPacket.packet T Δ χ 2 (secondArgument p) t))*
        conj (EisensteinHecke.coefficient q χ (-t) (right p))*
        EisensteinHecke.coefficient q χ (-t) (left p) := by ring
    _ = _ := by
      rw [AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p)]
      unfold WeightedShortCubicNormalization.continuousProduct ActualFrickeDensity.actualDensity
      rw [Complex.ofReal_div]
      ring

lemma integrable_continuous (hχ : χ^2≠1) (p : EisensteinAFE.CubicIndex q) :
    Integrable (WeightedShortCubicNormalization.continuousProduct T Δ χ p) :=
  (FiniteSpectralCutoffTrace.integrable_density χ hχ (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)).congr
    (density_ae T Δ hΔ hT χ hχ p)

lemma finite_cusp (B : Basis χ) (L : ℝ) (hL : 0≤L) (p : EisensteinAFE.CubicIndex q) :
    FiniteSpectralCutoffTrace.cusp B L hL (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)=
      ∑k∈B.evenCutoff L hL,WeightedShortCubicNormalization.cuspProduct T Δ B p k := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [cusp_product,ite_eq_left ((B.mem_evenCutoff L hL k).mp hk).2]

lemma compact_continuous (hχ : χ^2≠1) (A Z : ℝ) (p : EisensteinAFE.CubicIndex q) :
    FiniteSpectralCutoffTrace.continuous χ hχ A Z (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)=
      (2*Real.pi)⁻¹ • ∫t in Icc A Z,WeightedShortCubicNormalization.continuousProduct T Δ χ p t := by
  unfold FiniteSpectralCutoffTrace.continuous
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (density_ae T Δ hΔ hT χ hχ p))

end DirichletWeylBound.OriginalWeightedShortAFETrace
