module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenCuspSmoothBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicStripAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspMeanEquation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeakEigenCuspSmoothRepresentative
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus WeakEigenCuspBesselSeries
open scoped ENNReal Topology ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (lam : ℝ)
  (hw : ClassicalSeedEigenEquation.Equation χ f lam)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- The actual original K synthesis has genuine horizontal period one at every positive height. -/
theorem periodic (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x => WeakEigenCuspBesselSmooth.function χ f lam hw i hs (x,y)) 1 := by
  intro x
  change WeakEigenCuspBesselSmooth.function χ f lam hw i hs (x+1,y) =
    WeakEigenCuspBesselSmooth.function χ f lam hw i hs (x,y)
  rw [WeakEigenCuspBesselSmooth.function_eq_tsum χ f lam hw i hs hy,
    WeakEigenCuspBesselSmooth.function_eq_tsum χ f lam hw i hs hy]
  apply tsum_congr
  intro n
  rw [CuspFourierPhase.periodic n x]

/-- The derived smooth Fourier–Bessel synthesis equals the ORIGINAL cusp pullback AE on the entire upper half-plane. -/
theorem ae_eq (hc : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    pull (q := q) (representative χ f) (RationalCuspAtlas.matrix i)
      =ᵐ[volume.restrict {p : ℝ × ℝ | 0 < p.2}] WeakEigenCuspBesselSmooth.function χ f lam hw i hs :=
  PeriodicStripAE.ae_eq
    (OriginalCuspMeanEquation.representative_periodic χ f (RationalCuspAtlas.matrix i) hs)
    (periodic χ f lam hw i hs)
    (WeakEigenCuspSmoothBand.strip_ae χ f lam hw i hs hc)

/-- Genuine smooth representative of each original cuspidal eigenvector in every singular cusp,
with the exact original Fourier–Bessel series and no restriction on the real eigenvalue. -/
theorem exists_smooth_representative (hc : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ F : ℝ × ℝ → ℂ,
      ContDiffOn ℝ ∞ F {p : ℝ × ℝ | 0 < p.2} ∧
      (pull (q := q) (representative χ f) (RationalCuspAtlas.matrix i)
        =ᵐ[volume.restrict {p : ℝ × ℝ | 0 < p.2}] F) ∧
      (∀ p : ℝ × ℝ, 0 < p.2 → F p =
        ∑' n : ℤ, profile χ f lam hw i hs n p.2 * CuspFourierPhase.phase n p.1) :=
  ⟨WeakEigenCuspBesselSmooth.function χ f lam hw i hs,
    WeakEigenCuspBesselSmooth.contDiffOn_function χ f lam hw i hs,
    ae_eq χ f lam hw i hs hc,fun _p hp => WeakEigenCuspBesselSmooth.function_eq_tsum χ f lam hw i hs hp⟩

end DirichletWeylBound.WeakEigenCuspSmoothRepresentative
