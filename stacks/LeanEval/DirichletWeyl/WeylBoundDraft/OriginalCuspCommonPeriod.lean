module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalAllCuspZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuasiPeriodicZeroMean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspCommonPeriod
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspNebentypus
open CuspTailEnergy CuspScaling KloostermanCosets CongruenceSubgroup
open EffectiveNebentypus HyperbolicQuotient
variable {q : ℕ} [NeZero q]

/-- One positive common period exponent from the actual finite unit group modulo q. -/
def period (q : ℕ) [NeZero q] : ℕ := Fintype.card (ZMod q)ˣ

theorem period_pos : 0 < period q := Fintype.card_pos

/-- Every original cusp multiplier has this proved finite order, including nonsingular cusps. -/
theorem multiplier_pow (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2) :
    multiplier χ σ ^ period q = 1 := by
  let ψ : DirichletCharacter ℂ q := (χ⁻¹)^2
  have hh := congrArg (fun η : DirichletCharacter ℂ q => η (Gamma0Map q (CuspStabilizer.generator q σ)))
    ψ.pow_card_eq_one
  change (ψ ^ period q) _ = (1 : DirichletCharacter ℂ q) _ at hh
  rw [MulChar.pow_apply' ψ (period_pos (q := q)).ne',
    MulChar.one_apply (Gamma0Map_isUnit (CuspStabilizer.generator q σ))] at hh
  exact hh

/-- The actual unit shift law for the original representative at every integral cusp. -/
theorem shift (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    slice (q := q) (representative χ f) σ y (x+1) =
      multiplier χ σ * slice (q := q) (representative χ f) σ y x := by
  have hF : ∀ g : Gamma0 q, ∀ z, representative χ f (g • z) = nebentypus χ g * representative χ f z := by
    intro g z
    rw [← gamma0Projection_smul,representative_automorphic,character_projection]
  have he : UpperHalfPlane.ofComplex (⟨x+1,y⟩:ℂ) = (1:ℝ) +ᵥ UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ) := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x+1,y⟩:ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy,Complex.ext_iff,add_comm]
  unfold slice
  rw [he]
  exact CuspCoordinateAutomorphy.quasiperiodic χ hF σ _

/-- Actual horizontal slices are measurable. -/
theorem measurable_slice (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (y : ℝ) : Measurable (slice (q := q) (representative χ f) σ y) := by
  unfold slice
  apply (measurable_representative χ f).comp
  apply (measurable_const_smul (scaling q σ)).comp
  apply CuspCoordinateMeasure.measurable_ofComplex.comp
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    (show Measurable (fun x : ℝ => (x,y)) from measurable_id.prodMk measurable_const)

/-- Every original cuspidal vector has locally integrable, zero-mean common-period slices at ALL integral cusps,
including genuinely nonsingular image cusps. -/
theorem ae_period_zero (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) (σ : KloostermanCosets.SL2) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      Function.Periodic (slice (q := q) (representative χ f) σ y) (period q:ℝ) ∧
      (∀ a b, IntervalIntegrable (slice (q := q) (representative χ f) σ y) volume a b) ∧
      (∫ x in (0:ℝ)..(period q:ℝ), slice (q := q) (representative χ f) σ y x) = 0 := by
  have hm : ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), Singular χ σ →
      (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) (representative χ f) σ y x) = 0 := by
    by_cases hs : Singular χ σ
    · filter_upwards [OriginalAllCuspZeroMode.original χ f hf σ hs] with y hy
      exact fun _ => hy.2
    · exact Filter.Eventually.of_forall (fun _ hy => (hs hy).elim)
  filter_upwards [hm,CuspidalZeroModeClosed.slices_integrable_all χ f σ,
    ae_restrict_mem measurableSet_Ioi] with y hm hi hy
  have hq := shift χ f σ hy
  have hI := QuasiPeriodicZeroMean.intervalIntegrable hq (norm_multiplier χ σ) (measurable_slice χ f σ y) hi
  refine ⟨QuasiPeriodicZeroMean.periodic hq _ (multiplier_pow χ σ),hI,?_⟩
  by_cases hs : Singular χ σ
  · have hp := OriginalAllCuspZeroMode.slice_periodic χ (F := representative χ f) (fun g z => by
      rw [← gamma0Projection_smul,representative_automorphic,character_projection]) σ hs hy
    have hz : (∫ x in (0:ℝ)..1, slice (q := q) (representative χ f) σ y x) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← integral_Ico_eq_integral_Ioc]
      exact hm hs
    simpa only [zero_add,mul_one] using QuasiPeriodicZeroMean.integral_nat_mul_zero hp hI hz (period q) 0
  · exact QuasiPeriodicZeroMean.nontrivial_integral_zero hq ((nonsingular_iff χ σ).mp hs) _ (multiplier_pow χ σ)

end DirichletWeylBound.OriginalCuspCommonPeriod
