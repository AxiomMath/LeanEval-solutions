module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalBesselFourierModes
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroModeClosed
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspFourierReconstruction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspBesselSeries
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction CuspFourierMode
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u = (lam:ℂ) • u.val)
  (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))

/-- Canonical choice of the actual original K-profile coefficients; the zero coefficient is zero. -/
def coefficient (n : ℤ) : ℂ :=
  if hn : n = 0 then 0 else Classical.choose (OriginalBesselFourierModes.classify_sqrt χ u lam he i hs n hn)

/-- The genuine canonical-order Bessel profile, including possible exceptional eigenvalues. -/
def profile (n : ℤ) (y : ℝ) : ℂ := coefficient χ u lam he i hs n *
  ((Real.sqrt y:ℂ) * BesselK.K (Complex.sqrt (1/4-(lam:ℂ))) (2*Real.pi*|(n:ℝ)| * y))

theorem coefficient_zero : coefficient χ u lam he i hs 0 = 0 := by simp [coefficient]

/-- Each nonzero literal coefficient equals its original K profile almost everywhere. -/
theorem coefficient_spec (n : ℤ) (hn : n ≠ 0) :
    mode χ u.val (RationalCuspAtlas.matrix i) n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      profile χ u lam he i hs n := by
  unfold profile coefficient
  simp only [dite_eq_right hn]
  exact Classical.choose_spec (OriginalBesselFourierModes.classify_sqrt χ u lam he i hs n hn)

include hs in
/-- The zero Fourier mode vanishes by the original cuspidality predicate. -/
theorem zero_mode (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    mode χ u.val (RationalCuspAtlas.matrix i) 0 =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 := by
  have hz := (CuspidalZeroModeClosed.mem_closed_iff χ u.val).mp hc i hs
  filter_upwards [hz] with y hy
  simpa only [mode,weightedPull,CuspFourierPhase.phase,CuspFourierPhase.frequency,
    neg_zero,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul,pull,CuspTailEnergy.slice,
    Pi.zero_apply] using hy.2

/-- Countable simultaneous a.e. identification of every actual original Fourier mode. -/
theorem modes_eq (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), ∀ n : ℤ,
      mode χ u.val (RationalCuspAtlas.matrix i) n y = profile χ u lam he i hs n y := by
  apply ae_all_iff.mpr
  intro n
  by_cases hn : n = 0
  · subst n
    filter_upwards [zero_mode χ u i hs hc] with y hy
    simpa only [profile,coefficient_zero,zero_mul,Pi.zero_apply] using hy
  · exact coefficient_spec χ u lam he i hs n hn

/-- Every literal finite Bessel polynomial uses the actual positive Fourier phase. -/
def polynomial (s : Finset ℤ) (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ s, profile χ u lam he i hs n p.2 * CuspFourierPhase.phase n p.1

/-- On each positive hyperbolic band the finite Bessel polynomial is the actual Fourier polynomial AE. -/
theorem polynomial_eq (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    {a b : ℝ} (ha : 0 < a) (s : Finset ℤ) :
    polynomial χ u lam he i hs s =ᵐ[CuspWeightedBand.band a b]
      OriginalCuspFourierReconstruction.polynomial χ u.val (RationalCuspAtlas.matrix i) s := by
  have hh : ∀ᵐ y ∂CuspWeightedBand.height a b, ∀ n : ℤ,
      mode χ u.val (RationalCuspAtlas.matrix i) n y = profile χ u lam he i hs n y :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((modes_eq χ u lam he i hs hc).filter_mono
        (ae_mono (Measure.restrict_mono (fun y hy => ha.trans_le hy.1) le_rfl)))
  have := CuspWeightedBand.finite_height (b := b) ha
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hh] with p hp
  apply Finset.sum_congr rfl
  intro n hn
  rw [hp n]

end DirichletWeylBound.OriginalCuspBesselSeries
