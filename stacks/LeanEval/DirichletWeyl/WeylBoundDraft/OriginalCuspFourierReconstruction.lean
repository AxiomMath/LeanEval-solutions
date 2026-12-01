module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductFourierL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspWeightedBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspFourierReconstruction
open MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction CuspFourierMode CuspFourierPhase
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]

/-- The actual finite Fourier polynomial of the original quotient vector. -/
def polynomial (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    (s : Finset ℤ) (p : ℝ × ℝ) : ℂ := ∑ n ∈ s, mode χ f σ n p.2 * phase n p.1

theorem polynomial_eq (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    (s : Finset ℤ) : polynomial χ f σ s =
      ProductFourierL2.poly (pull (q := q) (representative χ f) σ) s := by
  rfl

/-- Every actual original Fourier polynomial belongs to hyperbolic local L². -/
theorem polynomial_memLp (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : Finset ℤ) :
    MemLp (polynomial χ f σ s) 2 (CuspWeightedBand.band a b) := by
  have := CuspWeightedBand.finite_height (b := b) ha
  rw [polynomial_eq]
  exact ProductFourierL2.poly_memLp _ (measurable_pull (measurable_representative χ f) σ)
    (CuspWeightedBand.memLp_pull χ f σ ha hab) s

/-- Genuine original Fourier reconstruction in weighted L² squared mass on every positive band. -/
theorem tendsto_error (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Filter.Tendsto (fun N : ℕ => ∫ p,
      ‖pull (q := q) (representative χ f) σ p - polynomial χ f σ (Finset.Icc (-(N:ℤ)) (N:ℤ)) p‖^2
      ∂CuspWeightedBand.band a b) Filter.atTop (𝓝 0) := by
  have := CuspWeightedBand.finite_height (b := b) ha
  simp_rw [polynomial_eq]
  exact ProductFourierL2.tendsto_error _ (measurable_pull (measurable_representative χ f) σ)
    (CuspWeightedBand.memLp_pull χ f σ ha hab)

/-- Actual L²-class convergence to the original quotient cusp pullback, without smoothness premises. -/
theorem tendsto_L2 (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Filter.Tendsto (fun N : ℕ => (polynomial_memLp χ f σ ha hab (Finset.Icc (-(N:ℤ)) (N:ℤ))).toLp _)
      Filter.atTop (𝓝 ((CuspWeightedBand.memLp_pull χ f σ ha hab).toLp _)) := by
  have := CuspWeightedBand.finite_height (b := b) ha
  exact ProductFourierL2.tendsto_L2 (CuspWeightedBand.height a b)
    (measurable_pull (measurable_representative χ f) σ)
    (CuspWeightedBand.memLp_pull χ f σ ha hab)

end DirichletWeylBound.OriginalCuspFourierReconstruction
