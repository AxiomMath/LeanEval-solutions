module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMeanClassification
public import LeanEval.DirichletWeyl.WeylBoundDraft.EulerSmallUniqueness
public import LeanEval.DirichletWeyl.WeylBoundDraft.EulerLargeUniqueness
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSmallMeanMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspLargeMeanMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalResolventParameter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspidalInvariance
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus AutomorphicVariationalResolvent CuspScaling CuspNebentypus
open HorizontalMeanPairing WeakEulerClassification
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The literal mean of the original full R6 vanishes at every singular atlas cusp. -/
theorem mean_zero_six (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (i : RationalCuspAtlas.Orbits q) (hi : Singular χ (RationalCuspAtlas.matrix i)) :
    mean (fun z => representative χ (resolvent (character χ) (norm_character χ) 6 (by norm_num) f)
      (scaling q (RationalCuspAtlas.matrix i) • z))
      =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 := by
  let u := resolvent (character χ) (norm_character χ) 6 (by norm_num) f
  let σ := RationalCuspAtlas.matrix i
  let m := mean (fun z => representative χ u (scaling q σ • z))
  obtain ⟨A,B,hmodel⟩ := OriginalMeanClassification.classify_six χ f hf i hi
  change m =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] model A B at hmodel
  have hband (a : ℝ) (ha : 0 < a) : m =ᵐ[volume.restrict (Set.Icc a (2*a))] model A B :=
    hmodel.filter_mono (ae_mono (Measure.restrict_mono (fun _ hy => ha.trans_le hy.1) le_rfl))
  obtain ⟨C,hC,hsmall⟩ := CuspSmallMeanMass.exists_mean_mass_bound (q := q) σ
  have hB : B = 0 := EulerSmallUniqueness.negative_coefficient_zero A B
    (K := C*‖u‖^2) (mul_nonneg hC.le (sq_nonneg _)) (by
      intro a ha ha1
      calc
        _ = ∫⁻ y in Set.Icc a (2*a), ENNReal.ofReal (‖m y‖^2) :=
          lintegral_congr_ae ((hband a ha).symm.mono fun _ h => congrArg (fun v : ℂ => ENNReal.ofReal (‖v‖^2)) h)
        _ ≤ ENNReal.ofReal (C/a^2*‖u‖^2) := hsmall a ha ha1 χ u
        _ = ENNReal.ofReal ((C*‖u‖^2)/a^2) := congrArg ENNReal.ofReal (by ring))
  subst B
  obtain ⟨D,hD,hlarge⟩ := CuspLargeMeanMass.exists_mean_mass_bound (q := q) σ
  have hA : A = 0 := EulerLargeUniqueness.positive_coefficient_zero A
    (K := D*‖u‖^2) (mul_nonneg hD.le (sq_nonneg _)) (by
      intro a ha1
      calc
        _ = ∫⁻ y in Set.Icc a (2*a), ENNReal.ofReal (‖m y‖^2) :=
          lintegral_congr_ae ((hband a (zero_lt_one.trans_le ha1)).symm.mono
            fun _ h => congrArg (fun v : ℂ => ENNReal.ofReal (‖v‖^2)) h)
        _ ≤ ENNReal.ofReal (D*a^6*‖u‖^2) := hlarge a ha1 χ u
        _ = ENNReal.ofReal ((D*‖u‖^2)*a^6) := congrArg ENNReal.ofReal (by ring))
  subst A
  filter_upwards [hmodel] with y hy
  change m y = 0
  exact hy.trans (by simp [model])

/-- The ORIGINAL full R6 preserves exactly the unchanged original AEZeroMode subspace. -/
theorem resolvent_six (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    resolvent (character χ) (norm_character χ) 6 (by norm_num) f ∈
      CuspidalZeroModeClosed.closedSubmodule χ := by
  let u := resolvent (character χ) (norm_character χ) 6 (by norm_num) f
  change AEZeroMode χ (representative χ u)
  intro i hi
  filter_upwards [mean_zero_six χ f hf i hi,
    CuspidalZeroModeClosed.slices_integrable_all χ u (RationalCuspAtlas.matrix i)] with y hy hint
  refine ⟨hint,?_⟩
  have he := OriginalMeanLocal.mean_eq χ u (RationalCuspAtlas.matrix i) y
  have hz : conj (∫ x in Set.Ico (0:ℝ) 1,
      CuspTailEnergy.slice (q := q) (representative χ u) (RationalCuspAtlas.matrix i) y x) = 0 :=
    he.symm.trans hy
  simpa only [map_eq_zero] using hz

/-- The ORIGINAL full R1 preserves the unchanged original cuspidal Hilbert subspace. -/
theorem resolvent_one (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    resolvent (character χ) (norm_character χ) 1 zero_lt_one f ∈
      CuspidalZeroModeClosed.closedSubmodule χ :=
  OriginalResolventParameter.cuspidal_one_of_six χ (resolvent_six χ) f hf

end DirichletWeylBound.OriginalCuspidalInvariance
