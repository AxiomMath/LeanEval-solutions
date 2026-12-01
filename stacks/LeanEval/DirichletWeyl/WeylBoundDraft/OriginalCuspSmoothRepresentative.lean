module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspSmoothBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicStripAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspMeanEquation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspSmoothRepresentative
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus OriginalCuspBesselSeries
open scoped ENNReal Topology ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- The actual original K synthesis has genuine horizontal period one at every positive height. -/
theorem periodic (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x => OriginalCuspBesselSmooth.function χ u lam he i hs (x,y)) 1 := by
  intro x
  change OriginalCuspBesselSmooth.function χ u lam he i hs (x+1,y) =
    OriginalCuspBesselSmooth.function χ u lam he i hs (x,y)
  rw [OriginalCuspBesselSmooth.function_eq_tsum χ u lam he i hs hy,
    OriginalCuspBesselSmooth.function_eq_tsum χ u lam he i hs hy]
  apply tsum_congr
  intro n
  rw [CuspFourierPhase.periodic n x]

/-- The derived smooth Fourier–Bessel synthesis equals the ORIGINAL cusp pullback AE on the entire upper half-plane. -/
theorem ae_eq (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    pull (q := q) (representative χ u.val) (RationalCuspAtlas.matrix i)
      =ᵐ[volume.restrict {p : ℝ × ℝ | 0 < p.2}] OriginalCuspBesselSmooth.function χ u lam he i hs :=
  PeriodicStripAE.ae_eq
    (OriginalCuspMeanEquation.representative_periodic χ u.val (RationalCuspAtlas.matrix i) hs)
    (periodic χ u lam he i hs)
    (OriginalCuspSmoothBand.strip_ae χ u lam he i hs hc)

/-- Genuine smooth representative of each original cuspidal eigenvector in every singular cusp,
with the exact original Fourier–Bessel series and no restriction on the real eigenvalue. -/
theorem exists_smooth_representative (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∃ F : ℝ × ℝ → ℂ,
      ContDiffOn ℝ ∞ F {p : ℝ × ℝ | 0 < p.2} ∧
      (pull (q := q) (representative χ u.val) (RationalCuspAtlas.matrix i)
        =ᵐ[volume.restrict {p : ℝ × ℝ | 0 < p.2}] F) ∧
      (∀ p : ℝ × ℝ, 0 < p.2 → F p =
        ∑' n : ℤ, profile χ u lam he i hs n p.2 * CuspFourierPhase.phase n p.1) :=
  ⟨OriginalCuspBesselSmooth.function χ u lam he i hs,
    OriginalCuspBesselSmooth.contDiffOn_function χ u lam he i hs,
    ae_eq χ u lam he i hs hc,fun _p hp => OriginalCuspBesselSmooth.function_eq_tsum χ u lam he i hs hp⟩

end DirichletWeylBound.OriginalCuspSmoothRepresentative
