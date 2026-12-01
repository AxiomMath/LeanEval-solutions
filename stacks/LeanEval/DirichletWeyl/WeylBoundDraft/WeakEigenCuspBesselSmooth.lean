module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenCuspBesselMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselCoefficientBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeakEigenCuspBesselSmooth

open Complex CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian CuspNebentypus
open WeakEigenCuspBesselSeries FourierBesselSmoothSynthesis
open scoped ContDiff

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (lam : ℝ)
  (hw : ClassicalSeedEigenEquation.Equation χ f lam)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- The actual chosen coefficients satisfy all subexponential bounds, including exceptional orders. -/
theorem coefficient_subexponential : Subexponential (coefficient χ f lam hw i hs) := by
  apply FourierBesselCoefficientBounds.subexponential_of_bandMass
  simpa only [FourierBesselCoefficientBounds.bandMass,FourierBesselSpatialJets.frequency]
    using WeakEigenCuspBesselMass.exists_band_mass χ f lam hw i hs

/-- The original canonical Fourier–Bessel synthesis at a singular cusp. -/
def function : (ℝ × ℝ) → ℂ :=
  synthesis (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ f lam hw i hs)

/-- Genuine smoothness of the original infinite cusp synthesis. -/
theorem contDiffOn_function :
    ContDiffOn ℝ ∞ (function χ f lam hw i hs) {p : ℝ × ℝ | 0 < p.2} :=
  contDiffOn_synthesis _ (coefficient_subexponential χ f lam hw i hs)

lemma weightedJet_eq_profile_phase {p : ℝ × ℝ} (hp : 0 < p.2) (n : ℤ) :
    weightedJet (Complex.sqrt (1/4-(lam:ℂ))) (coefficient χ f lam hw i hs) n 0 0 p =
      profile χ f lam hw i hs n p.2 * CuspFourierPhase.phase n p.1 := by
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
    function χ f lam hw i hs p =
      ∑' n : ℤ, profile χ f lam hw i hs n p.2 * CuspFourierPhase.phase n p.1 :=
  tsum_congr fun n => weightedJet_eq_profile_phase χ f lam hw i hs hp n

end DirichletWeylBound.WeakEigenCuspBesselSmooth
