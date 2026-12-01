module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedCubicAlgebra
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicAFEIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCoefficientReality
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowBilinearConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedCubicNormalization
open Real Complex CubicAFEIndex OriginalCubicSpectralBasis
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The literal AFE-weighted low harmonic factor, before any seed realization is claimed. -/
def cuspWeight (T : ℝ) (χ : DirichletCharacter ℂ q) (p : EisensteinAFE.CubicIndex q) (lam : ℝ) : ℂ :=
  (OriginalLowSpectralWeight.weight T lam:ℂ)*
    OriginalUnifiedCubicAFE.weight χ 1 lam (firstArgument p)*
    OriginalUnifiedCubicAFE.weight χ 2 lam (secondArgument p)

/-- The exact numerator demanded of the eventual actual cusp transform product. -/
def cuspProduct (T : ℝ) (B : Basis χ) (p : EisensteinAFE.CubicIndex q) (j : B.ι) : ℂ :=
  (‖OriginalHeckeCoefficients.coefficient χ (B.vector j) (B.lam j) (B.he j) 1‖^2:ℝ)*
    cuspWeight T χ p (B.lam j)*
    OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) (right p)*
    OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) (left p)

/-- Exact actual cusp AFE indexing and denominator, with no rho(1) nonvanishing premise. -/
lemma cusp_afe (T : ℝ) (B : Basis χ) (p : EisensteinAFE.CubicIndex q) (j : B.ι) :
    cuspProduct T B p j/(denominator p:ℂ)=
      OriginalFiniteCubicMoment.multiplier B (fun lam => (OriginalLowSpectralWeight.weight T lam:ℂ)) j*
        OriginalUnifiedCubicAFE.cubicTerm χ (B.vector j) (B.lam j) (B.he j) p := by
  simp only [cuspProduct,cuspWeight,denominator,right,left,firstArgument,secondArgument,
    OriginalFiniteCubicMoment.multiplier,OriginalUnifiedCubicAFE.cubicTerm,ofReal_mul,ofReal_natCast]
  exact WeightedCubicAlgebra.normalized_cusp _ _ _ _ _ _ _

/-- Reality gives the exact sesquilinear canonical product at the positive AFE indices. -/
lemma cusp_real_product (B : Basis χ) (p : EisensteinAFE.CubicIndex q) (j : B.ι) :
    conj (OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) (right p))*
      OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) (left p)=
    OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) (right p)*
      OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) (left p) := by
  rw [OriginalCuspCommonCoefficient.conj_coefficient χ (B.vector j) (B.lam j) (B.he j)
    (fun r => B.μ r j) (B.laws j) (right p) (right_pos p)]

lemma cusp_zero_first (T : ℝ) (B : Basis χ) (p : EisensteinAFE.CubicIndex q) (j : B.ι)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector j) (B.lam j) (B.he j) 1=0) :
    cuspProduct T B p j=0 := by simp [cuspProduct,hρ]

/-- Literal selected continuous numerator; the parameter in the Hecke factors remains minus t. -/
def continuousProduct (T : ℝ) (χ : DirichletCharacter ℂ q) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  (ActualFrickeDensity.actualDensity χ t:ℂ)*(SpectralTest.lowTest T (t:ℂ))*
    GL2AFEWeight.weight χ 1 t (firstArgument p)*GL2AFEWeight.weight χ 2 t (secondArgument p)*
    conj (EisensteinHecke.coefficient q χ (-t) (right p))*
    EisensteinHecke.coefficient q χ (-t) (left p)

/-- Genuine coefficient reality and even AFE weights identify the selected cubic term at minus t. -/
lemma continuous_afe (T : ℝ) (χ : DirichletCharacter ℂ q) (p : EisensteinAFE.CubicIndex q) (t : ℝ) :
    continuousProduct T χ p t/(denominator p:ℂ)=
      SpectralTest.lowTest T (t:ℂ)*(ActualFrickeDensity.actualDensity χ t:ℂ)*EisensteinAFE.cubicTerm χ (-t) p := by
  rw [EisensteinAFE.cubicTerm_eq]
  simp only [continuousProduct,EisensteinCoefficientReality.coefficient_conj,GL2AFEWeight.weight_neg,
    denominator,right,left,firstArgument,secondArgument,ofReal_mul,ofReal_natCast]
  exact WeightedCubicAlgebra.normalized_selected _ _ _ _ _ _ _

/-- A finite spectral cutoff is only an arithmetic sum here; no geometric commutation is asserted. -/
lemma finite_cusp_afe (T : ℝ) (B : Basis χ) (L : ℝ) (hL : 0≤L) (p : EisensteinAFE.CubicIndex q) :
    (∑j∈B.evenCutoff L hL,cuspProduct T B p j/(denominator p:ℂ))=
      OriginalFiniteCubicMoment.seriesTerm B L hL (fun lam => (OriginalLowSpectralWeight.weight T lam:ℂ)) p := by
  simp only [cusp_afe,OriginalFiniteCubicMoment.seriesTerm,OriginalFiniteCubicMoment.term]

end DirichletWeylBound.WeightedCubicNormalization
