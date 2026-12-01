module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFullGradientEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalClosedBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspL2TailComparison

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalClosedTail
open MeasureTheory CuspBandFormBound CuspHorizontalPoincare CuspL2TailComparison
open CompactQuotientL2 EffectiveNebentypus AutomorphicClosedForm
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- All unweighted cusp mass is bounded by the ORIGINAL closed Dirichlet gradient.
The monotone exhaustion is taken only after the genuine finite-band graph-limit theorem. -/
theorem flat_mass_bound (χ : DirichletCharacter ℂ q)
    (u : FormDomain (character χ) (norm_character χ))
    (hu : inclusion (character χ) (norm_character χ) u ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    flatMass χ (inclusion (character χ) (norm_character χ) u) ≤
      ENNReal.ofReal ((2 * atlasConstant χ) * ‖closedGradient (character χ) (norm_character χ) u‖ ^ 2) := by
  rw [flatMass_eq_iSup]
  apply iSup_le
  intro n
  exact ENNReal.ofReal_le_ofReal (CuspidalClosedBand.band_bound χ u hu (band_upper n))

/-- Exact nonnegative Y⁻² cusp-tail estimate on the ORIGINAL closed-gradient form domain.
The quotient mass, singular and nonsingular cusps, cusp widths, and AEZeroMode subspace
are the original ones. The constant depends only on the original character atlas. -/
theorem tail_bound (χ : DirichletCharacter ℂ q)
    (u : FormDomain (character χ) (norm_character χ))
    (hu : inclusion (character χ) (norm_character χ) u ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    {Y : ℝ} (hY : 1 ≤ Y) :
    CuspChartMass.quotientTail (inclusion (character χ) (norm_character χ) u) Y ≤
      ENNReal.ofReal ((2 * atlasConstant χ) / Y ^ 2 *
        ‖closedGradient (character χ) (norm_character χ) u‖ ^ 2) := by
  apply (quotient_tail_le χ _ hY).trans
  calc
    _ ≤ ENNReal.ofReal (1 / Y ^ 2) *
        ENNReal.ofReal ((2 * atlasConstant χ) * ‖closedGradient (character χ) (norm_character χ) u‖ ^ 2) :=
      mul_le_mul' le_rfl (flat_mass_bound χ u hu)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1 / Y ^ 2)]
      congr 1
      ring

/-- The same bound expressed through the real part of the original closed energy form. -/
theorem tail_bound_energy (χ : DirichletCharacter ℂ q)
    (u : FormDomain (character χ) (norm_character χ))
    (hu : inclusion (character χ) (norm_character χ) u ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    {Y : ℝ} (hY : 1 ≤ Y) :
    CuspChartMass.quotientTail (inclusion (character χ) (norm_character χ) u) Y ≤
      ENNReal.ofReal ((2 * atlasConstant χ) / Y ^ 2 *
        (closedEnergy (character χ) (norm_character χ) u u).re) := by
  rw [energy_self, Complex.ofReal_re]
  exact tail_bound χ u hu hY

/-- A single explicit nonnegative constant works for every original form vector and Y ≥ 1. -/
theorem exists_tail_constant (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : FormDomain (character χ) (norm_character χ)),
      inclusion (character χ) (norm_character χ) u ∈ CuspidalZeroModeClosed.closedSubmodule χ →
      ∀ Y : ℝ, 1 ≤ Y →
        CuspChartMass.quotientTail (inclusion (character χ) (norm_character χ) u) Y ≤
          ENNReal.ofReal (C / Y ^ 2 * ‖closedGradient (character χ) (norm_character χ) u‖ ^ 2) :=
  ⟨2 * atlasConstant χ, mul_nonneg (by norm_num) (atlasConstant_nonneg χ),
    fun u hu Y hY => tail_bound χ u hu hY⟩

end DirichletWeylBound.CuspidalClosedTail
