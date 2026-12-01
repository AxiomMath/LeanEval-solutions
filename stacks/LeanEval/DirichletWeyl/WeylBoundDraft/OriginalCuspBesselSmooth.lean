module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspBesselMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselCoefficientBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspBesselSmooth

open Complex EffectiveNebentypus AutomorphicLaplacian CuspNebentypus
open OriginalCuspBesselSeries FourierBesselSmoothSynthesis
open scoped ContDiff

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- The actual chosen coefficients satisfy all subexponential bounds, including exceptional orders. -/
theorem coefficient_subexponential : Subexponential (coefficient χ u lam he i hs) := by
  apply FourierBesselCoefficientBounds.subexponential_of_bandMass
  simpa only [FourierBesselCoefficientBounds.bandMass,FourierBesselSpatialJets.frequency]
    using OriginalCuspBesselMass.exists_band_mass χ u lam he i hs

/-- The original canonical Fourier–Bessel synthesis at a singular cusp. -/
def function : (ℝ × ℝ) → ℂ :=
  synthesis (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ u lam he i hs)

/-- Genuine smoothness of the original infinite cusp synthesis. -/
theorem contDiffOn_function :
    ContDiffOn ℝ ∞ (function χ u lam he i hs) {p : ℝ × ℝ | 0 < p.2} :=
  contDiffOn_synthesis _ (coefficient_subexponential χ u lam he i hs)

lemma weightedJet_eq_profile_phase {p : ℝ × ℝ} (hp : 0 < p.2) (n : ℤ) :
    weightedJet (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ u lam he i hs) n 0 0 p =
      profile χ u lam he i hs n p.2 * CuspFourierPhase.phase n p.1 := by
  have hphase : PoincareFourier.phase ((n : ℝ)*p.1) = CuspFourierPhase.phase n p.1 := by
    simp only [PoincareFourier.phase,CuspFourierPhase.phase,CuspFourierPhase.frequency,
      Complex.ofReal_mul,Complex.ofReal_intCast]
    congr 1
    ring
  by_cases hn : n=0
  · subst n
    simp [weightedJet,profile,coefficient_zero]
  · simp only [weightedJet,if_neg hn,FourierBesselAllJets.mixedJet_zero,
      BesselKSpatialJets.radial_eq _ _ hp,profile]
    rw [hphase]
    simp only [FourierBesselSpatialJets.frequency]
    ring

/-- The normalization and Fourier phase agree with the original chosen profiles. -/
theorem function_eq_tsum {p : ℝ × ℝ} (hp : 0 < p.2) :
    function χ u lam he i hs p =
      ∑' n : ℤ, profile χ u lam he i hs n p.2 * CuspFourierPhase.phase n p.1 :=
  tsum_congr fun n => weightedJet_eq_profile_phase χ u lam he i hs hp n

end DirichletWeylBound.OriginalCuspBesselSmooth
