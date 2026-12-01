module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.Rellich.L2Mass
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCompactCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffSeed
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrbitL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalCutoffL2Mass
open MeasureTheory Complex CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open HyperbolicQuotient CompactOrbitMass CompactQuotientL2 CuspidalZeroMode
open LocalCutoffCalculus LocalCutoffSeed
open scoped ENNReal Topology
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The literal cutoff of the canonical original equivariant representative. -/
def function (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (f : DomainL2 q) : ℂ → ℝ :=
  cut c.η ℓ (coord (representative χ f))

theorem measurable_function (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (f : DomainL2 q) :
    Measurable (function χ c ℓ f) :=
  c.smooth.continuous.measurable.mul (ℓ.continuous.measurable.comp
    ((measurable_representative χ f).comp CuspCoordinateMeasure.measurable_ofComplex))

/-- Uniform flat cutoff mass bound for every original quotient L2 vector. -/
theorem mass_bound (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : DomainL2 q,
      (∫⁻ z, ENNReal.ofReal (‖function χ c ℓ f z‖^2)) ≤ ENNReal.ofReal (C * ‖f‖^2) := by
  obtain ⟨M,hM,hMbound⟩ := LocalCutoffBounds.exists_bound c.smooth c.compact
  obtain ⟨b,hb,hheight⟩ := c.exists_height
  let n : ℝ := (transporters (q := q) c.chart c.compact_chart).card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨(M^2 * ‖ℓ‖^2) * (b^2*n), by positivity, fun f => ?_⟩
  have hm := ((measurable_representative χ f).norm.pow_const 2).ennreal_ofReal
  have hflat := LocalCompactCoordinates.flat_lintegral_le _ hm
    c.compact_chart.isClosed.measurableSet hb hheight
  have hlocal := CompactOrbitL2.local_mass_le χ f c.chart c.compact_chart
  rw [L2MassControl.lintegral_sq_norm] at hlocal
  calc
    _ ≤ ENNReal.ofReal (M^2 * ‖ℓ‖^2) *
        ∫⁻ z : ℂ in UpperHalfPlane.coe '' c.chart, ENNReal.ofReal (‖coord (representative χ f) z‖^2) :=
      LocalCutoffMass.value_le ℓ _ c.compact_chart.isClosed.measurableSet c.coe_chart.symm.subset
        hM (fun z => (hMbound z).1)
    _ ≤ ENNReal.ofReal (M^2 * ‖ℓ‖^2) *
        (ENNReal.ofReal (b^2) * ((transporters (q := q) c.chart c.compact_chart).card * ENNReal.ofReal (‖f‖^2))) :=
      mul_le_mul' le_rfl (hflat.trans (mul_le_mul' le_rfl hlocal))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (M^2 * ‖ℓ‖^2) * (b^2*n)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ M^2 * ‖ℓ‖^2),
        ENNReal.ofReal_mul (sq_nonneg b)]
      simp only [n, ENNReal.ofReal_natCast, mul_assoc]

/-- The literal canonical cutoff is an actual Euclidean L2 function. -/
theorem memLp_function (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (f : DomainL2 q) :
    MemLp (function χ c ℓ f) 2 (volume : Measure ℂ) := by
  obtain ⟨C,_,hC⟩ := mass_bound χ c ℓ
  exact EuclideanRellich.L2Mass.memLp_of_mass_le (measurable_function χ c ℓ f).aestronglyMeasurable (hC f)

/-- The canonical cutoff representative with its actual L2 class. -/
def toL2 (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (f : DomainL2 q) : Lp ℝ 2 (volume : Measure ℂ) :=
  (memLp_function χ c ℓ f).toLp (function χ c ℓ f)

theorem toL2_ae (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (f : DomainL2 q) :
    toL2 χ c ℓ f =ᵐ[volume] function χ c ℓ f := (memLp_function χ c ℓ f).coeFn_toLp

theorem exists_norm_bound (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ C : ℝ, ∀ f : DomainL2 q, ‖toL2 χ c ℓ f‖ ≤ C * ‖f‖ := by
  obtain ⟨C,hC,h⟩ := mass_bound χ c ℓ
  exact ⟨C+1,fun f => EuclideanRellich.L2Mass.norm_le_of_mass_le
    (memLp_function χ c ℓ f) hC (norm_nonneg f) (h f)⟩

end DirichletWeylBound.LocalCutoffL2Mass
