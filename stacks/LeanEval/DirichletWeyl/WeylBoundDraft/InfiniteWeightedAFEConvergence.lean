module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalBilinearInterchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFENormSummability
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedAFECutoffTrace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.InfiniteWeightedAFEConvergence
open Complex MeasureTheory CubicAFEIndex OriginalCubicSpectralBasis OriginalWeightedAFETrace
variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The literal cubic factor four divided by the original four-index denominator. -/
def coefficient (p : EisensteinAFE.CubicIndex q) : ℂ := 4/(denominator p:ℂ)

def cusp (B : Basis χ) (p : EisensteinAFE.CubicIndex q) (k : B.ι) : ℂ :=
  OriginalBilinearInterchange.cusp coefficient (rightVector T hT χ) (leftVector T hT χ) B p k

def density (hχ : χ^2≠1) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  OriginalBilinearInterchange.density coefficient (rightVector T hT χ) (leftVector T hT χ) hχ p t

/-- Actual complex geometric term; arithmetic indices remain separate. -/
def geometry (p : EisensteinAFE.CubicIndex q) : ℂ :=
  4*(WeightedAFEGeometry.geometry T χ p/(denominator p:ℂ))

/-- Actual complex residual is retained, with its original arithmetic normalization. -/
def residual (hχ : χ^2≠1) (p : EisensteinAFE.CubicIndex q) : ℂ :=
  4*WeightedAFECutoffTrace.residual T hT hχ p

/-- Quantitative LOW vector bounds discharge the generic criterion without a majorant premise. -/
lemma norm_criterion : Summable (fun p : EisensteinAFE.CubicIndex q =>
    ‖coefficient p‖*‖rightVector T hT χ p‖*‖leftVector T hT χ p‖) :=
  WeightedAFENormSummability.summable_coefficient T hT χ

lemma geometry_eq (p : EisensteinAFE.CubicIndex q) :
    OriginalBilinearInterchange.geometry (χ:=χ) coefficient (rightVector T hT χ) (leftVector T hT χ) p=
      geometry T χ p := by
  rw [OriginalBilinearInterchange.geometry,WeightedAFEGeometry.half_inner T hT χ p]
  unfold coefficient geometry
  ring

lemma residual_eq (hχ : χ^2≠1) (p : EisensteinAFE.CubicIndex q) :
    OriginalBilinearInterchange.residual coefficient (rightVector T hT χ) (leftVector T hT χ) hχ p=
      residual T hT χ hχ p := by
  unfold OriginalBilinearInterchange.residual coefficient residual WeightedAFECutoffTrace.residual
  ring

lemma cusp_joint (B : Basis χ) : Summable (fun z:EisensteinAFE.CubicIndex q×B.ι => ‖cusp T hT χ B z.1 z.2‖) :=
  OriginalBilinearInterchange.cusp_joint _ _ _ (norm_criterion T hT χ) B

lemma ae_density_norm (hχ : χ^2≠1) : ∀ᵐt:ℝ,Summable (fun p => ‖density T hT χ hχ p t‖) :=
  OriginalBilinearInterchange.ae_density_norm _ _ _ (norm_criterion T hT χ) hχ

lemma integrable_density_norm_sum (hχ : χ^2≠1) : Integrable (fun t:ℝ => ∑'p,‖density T hT χ hχ p t‖) :=
  OriginalBilinearInterchange.integrable_density_norm_sum _ _ _ (norm_criterion T hT χ) hχ

lemma integrable_density_sum (hχ : χ^2≠1) : Integrable (fun t:ℝ => ∑'p,density T hT χ hχ p t) :=
  OriginalBilinearInterchange.integrable_density_sum _ _ _ (norm_criterion T hT χ) hχ

include hT in
lemma summable_geometry : Summable (fun p => ‖geometry T χ p‖) := by
  simpa only [geometry_eq] using
    OriginalBilinearInterchange.geometry_sum (χ:=χ) _ _ _ (norm_criterion T hT χ)

lemma summable_residual (B : Basis χ) (hχ : χ^2≠1) : Summable (fun p => ‖residual T hT χ hχ p‖) := by
  simpa only [residual_eq] using
    OriginalBilinearInterchange.residual_sum _ _ _ (norm_criterion T hT χ) B hχ

/-- Full actual weighted trace before identifying the two convergent spectral expressions. -/
theorem identity (B : Basis χ) (hχ : χ^2≠1) :
    (∑'p,geometry T χ p)=(∑'k,∑'p,cusp T hT χ B p k)+
      (2*Real.pi)⁻¹ • (∫t:ℝ,∑'p,density T hT χ hχ p t)+(∑'p,residual T hT χ hχ p) := by
  simpa only [geometry_eq,residual_eq,cusp,density] using
    OriginalBilinearInterchange.identity _ _ _ (norm_criterion T hT χ) B hχ

end DirichletWeylBound.InfiniteWeightedAFEConvergence
