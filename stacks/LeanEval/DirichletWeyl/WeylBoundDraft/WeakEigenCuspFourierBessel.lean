module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenCuspBesselSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeakEigenCuspFourierBessel
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus WeakEigenCuspBesselSeries
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (lam : ℝ)
  (hw : ClassicalSeedEigenEquation.Equation χ f lam)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))
  (hc : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
include hc

/-- Every actual finite original Fourier–Bessel polynomial lies in weighted local L². -/
theorem polynomial_memLp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : Finset ℤ) :
    MemLp (polynomial χ f lam hw i hs s) 2 (CuspWeightedBand.band a b) :=
  (memLp_congr_ae (polynomial_eq χ f lam hw i hs hc ha s)).mpr
    (OriginalCuspFourierReconstruction.polynomial_memLp χ f (RationalCuspAtlas.matrix i) ha hab s)

/-- Genuine local weighted L² Fourier–Bessel expansion of an ORIGINAL cuspidal eigenvector. -/
theorem tendsto_error {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Filter.Tendsto (fun N : ℕ => ∫ p,
      ‖pull (q := q) (representative χ f) (RationalCuspAtlas.matrix i) p -
        polynomial χ f lam hw i hs (Finset.Icc (-(N:ℤ)) (N:ℤ)) p‖^2
      ∂CuspWeightedBand.band a b) Filter.atTop (𝓝 0) := by
  have heq (N : ℕ) :
      (∫ p, ‖pull (q := q) (representative χ f) (RationalCuspAtlas.matrix i) p -
        polynomial χ f lam hw i hs (Finset.Icc (-(N:ℤ)) (N:ℤ)) p‖^2 ∂CuspWeightedBand.band a b) =
      ∫ p, ‖pull (q := q) (representative χ f) (RationalCuspAtlas.matrix i) p -
        OriginalCuspFourierReconstruction.polynomial χ f (RationalCuspAtlas.matrix i)
          (Finset.Icc (-(N:ℤ)) (N:ℤ)) p‖^2 ∂CuspWeightedBand.band a b := by
    apply integral_congr_ae
    filter_upwards [polynomial_eq χ f lam hw i hs hc ha (Finset.Icc (-(N:ℤ)) (N:ℤ))] with p hp
    rw [hp]
  simp_rw [heq]
  exact OriginalCuspFourierReconstruction.tendsto_error χ f (RationalCuspAtlas.matrix i) ha hab

/-- Actual weighted L²-class convergence, with canonical order sqrt(1/4−λ) for every real λ. -/
theorem tendsto_L2 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Filter.Tendsto (fun N : ℕ =>
      (polynomial_memLp χ f lam hw i hs hc ha hab (Finset.Icc (-(N:ℤ)) (N:ℤ))).toLp _)
      Filter.atTop (𝓝 ((CuspWeightedBand.memLp_pull χ f (RationalCuspAtlas.matrix i) ha hab).toLp _)) := by
  have heq (N : ℕ) :
      (polynomial_memLp χ f lam hw i hs hc ha hab (Finset.Icc (-(N:ℤ)) (N:ℤ))).toLp _ =
      (OriginalCuspFourierReconstruction.polynomial_memLp χ f (RationalCuspAtlas.matrix i)
        ha hab (Finset.Icc (-(N:ℤ)) (N:ℤ))).toLp _ := by
    apply Lp.ext
    exact ((polynomial_memLp χ f lam hw i hs hc ha hab _).coeFn_toLp).trans
      ((polynomial_eq χ f lam hw i hs hc ha _).trans
        (OriginalCuspFourierReconstruction.polynomial_memLp χ f (RationalCuspAtlas.matrix i)
          ha hab _).coeFn_toLp.symm)
  simp_rw [heq]
  exact OriginalCuspFourierReconstruction.tendsto_L2 χ f (RationalCuspAtlas.matrix i) ha hab

end DirichletWeylBound.WeakEigenCuspFourierBessel
