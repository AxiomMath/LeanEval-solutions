module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspChartDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspHorizontalPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspEndDisjointness
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspChartMass
open MeasureTheory CuspCoordinateMeasure CuspChartDomain CuspTailEnergy CuspHorizontalPoincare
open HyperbolicQuotient CompactQuotientL2 CuspCompactCore CuspScaling CuspEndDisjointness
open RationalCuspAtlas KloostermanCosets CongruenceSubgroup
open scoped ENNReal Pointwise
variable {q : ℕ} [NeZero q]

/-- The actual squared L² tail mass on the original hyperbolic quotient domain. -/
def actualTail (F : UpperHalfPlane → ℂ) (Y : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in gamma0Domain q ∩ ends (q := q) Y, ENNReal.ofReal (‖F z‖^2)

/-- The same quantity is defined directly on the original quotient Hilbert class. -/
def quotientTail (f : DomainL2 q) (Y : ℝ) : ℝ≥0∞ := actualTail (q := q) f Y

/-- No chosen equivariant representative can affect the actual quotient tail mass. -/
theorem actualTail_congr {F G : UpperHalfPlane → ℂ}
    (h : F =ᵐ[volume.restrict (gamma0Domain q)] G) (Y : ℝ) :
    actualTail (q := q) F Y = actualTail (q := q) G Y := by
  apply lintegral_congr_ae
  have he : F =ᵐ[volume.restrict (gamma0Domain q ∩ ends (q := q) Y)] G := h.filter_mono (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))
  filter_upwards [he] with z hz
  rw [hz]

theorem quotientTail_representative (F : UpperHalfPlane → ℂ)
    (hF : MemLp F 2 (volume.restrict (gamma0Domain q))) (Y : ℝ) :
    quotientTail (hF.toLp F) Y = actualTail (q := q) F Y :=
  actualTail_congr hF.coeFn_toLp Y

omit [NeZero q] in
/-- True original nebentypus implies invariant squared norm under the effective group. -/
theorem norm_sq_invariant (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    ENNReal.ofReal (‖F (g • z)‖^2) = ENNReal.ofReal (‖F z‖^2) := by
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  rw [gamma0Projection_smul,hF,norm_mul,norm_nebentypus,one_mul]

/-- Exact equality between original quotient tail mass and the sum of all normalized cusp masses. -/
theorem actualTail_eq_sum (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hs : ∀ i : Orbits q, ∀ y > Y, ContDiff ℝ 1 (slice (q := q) F (matrix i) y)) :
    actualTail (q := q) F Y = ∑ i : Orbits q, tailMass (q := q) F (matrix i) Y := by
  rw [actualTail,tail_lintegral_eq hY _ (norm_sq_invariant χ F hF)]
  rw [charts,lintegral_iUnion (fun i => CuspStripMeasure.scaled_strip_measurable (matrix i) Y)
    (charts_pairwise hY),tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  exact (tailMass_eq_scaled_strip F hFm (matrix i) (le_trans zero_le_one hY) (hs i)).symm

theorem tailEnergy_mono (F : UpperHalfPlane → ℂ) (σ : KloostermanCosets.SL2)
    {Y Z : ℝ} (h : Z ≤ Y) : tailEnergy (q := q) F σ Y ≤ tailEnergy (q := q) F σ Z :=
  lintegral_mono_set (Set.Ioi_subset_Ioi h)

/-- Actual smooth cuspidal quotient L² tail control by one fixed horizontal Dirichlet energy. -/
theorem actual_tail_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hm : ZeroMode χ F)
    (hs : ∀ i : Orbits q, ∀ y > (1:ℝ), ContDiff ℝ 1 (slice (q := q) F (matrix i) y))
    {Y : ℝ} (hY : 1 ≤ Y) :
    actualTail (q := q) F Y ≤ ENNReal.ofReal (atlasConstant χ / Y^2) *
      ∑ i : Orbits q, tailEnergy (q := q) F (matrix i) 1 := by
  have hYs (i : Orbits q) (y : ℝ) (hy : Y < y) := hs i y (hY.trans_lt hy)
  rw [actualTail_eq_sum χ F hFm hF hY hYs]
  apply (total_tail_bound χ F hF hm (lt_of_lt_of_le zero_lt_one hY) hYs).trans
  exact mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ => tailEnergy_mono F (matrix i) hY))

/-- The same estimate for the original quotient Hilbert class represented by F. -/
theorem quotient_tail_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (gamma0Domain q))) (hm : ZeroMode χ F)
    (hs : ∀ i : Orbits q, ∀ y > (1:ℝ), ContDiff ℝ 1 (slice (q := q) F (matrix i) y))
    {Y : ℝ} (hY : 1 ≤ Y) :
    quotientTail (hFL.toLp F) Y ≤ ENNReal.ofReal (atlasConstant χ / Y^2) *
      ∑ i : Orbits q, tailEnergy (q := q) F (matrix i) 1 := by
  rw [quotientTail_representative]
  exact actual_tail_bound χ F hFm hF hm hs hY

end DirichletWeylBound.CuspChartMass
