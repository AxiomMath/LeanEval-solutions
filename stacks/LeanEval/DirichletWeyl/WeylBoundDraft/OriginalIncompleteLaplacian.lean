module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteEisenstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacianTests

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalIncompleteLaplacian
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 WeightedGradientL2
open EffectiveNebentypus CuspidalZeroMode CuspScaling CuspNebentypus
open HorizontalMeanPairing HorizontalMeanLaplacianPairing HorizontalSecondSeed CompactPositiveTest
open OriginalIncompleteEisenstein CompactEuclideanGreen
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q]

/-- The true differential operator on the compact height tests in the density-cancelled convention. -/
def lapTest (φ : PositiveTestSpace.space) : PositiveTestSpace.space := by
  let f : ℝ → ℝ := fun y => y^2*φ.val y
  have hf : Good f := pow_mul_good φ.property 2
  refine ⟨fun y => -deriv (deriv f) y,?_,hf.2.1.deriv.deriv.neg,?_⟩
  · exact ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2).neg
  · change tsupport (-deriv (deriv f)) ⊆ _
    rw [tsupport_neg]
    exact tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hf.2.2)

lemma lapTest_cast (φ : PositiveTestSpace.space) (y : ℝ) :
    ((lapTest φ).val y:ℂ) = -deriv (deriv (heightTest φ)) y := by
  let f : ℝ → ℝ := fun y => y^2*φ.val y
  have hf : ContDiff ℝ ∞ f := (pow_mul_good φ.property 2).1
  have hd : deriv (heightTest φ) = fun y => ((deriv f y:ℝ):ℂ) := by
    funext y
    exact (hf.differentiable (by simp) y).hasDerivAt.ofReal_comp.deriv
  rw [hd]
  have he := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) y).hasDerivAt.ofReal_comp.deriv
  rw [he]
  exact Complex.ofReal_neg _

/-- Actual unfolding of the literal Laplacian of an incomplete series against arbitrary original L². -/
theorem inner_lap (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (φ : PositiveTestSpace.space) :
    inner ℂ F (lapValue (character χ) (norm_character χ) (OriginalIncompleteEisenstein.seed (q:=q) σ φ))=
      inner ℂ F (OriginalIncompleteEisenstein.value χ σ (lapTest φ)) := by
  rw [← OriginalResolventDistribution.value_lapSeed,OriginalL2Unfolding.inner_value]
  have ht := TransportedSmoothSeed.lap_pair_integral (scaling q σ)⁻¹
    (OriginalResolventCuspDistribution.scaling_inv_pos σ)
    (HorizontalMeanSeed.seed (heightTest φ) (heightTest_properties φ).1
      (heightTest_properties φ).2.1 (heightTest_properties φ).2.2) (representative χ F)
  simp only [inv_inv] at ht
  refine ht.trans ?_
  obtain ⟨hsc,hsp⟩ := heightSq_support (heightTest_properties φ).1 (heightTest_properties φ).2.1
  have hiX := OriginalResolventCuspDistribution.seed_pair_integrable χ F σ
    (HorizontalSecondSeed.seed (heightSq (heightTest φ)) hsc hsp
      (heightSq_smooth (heightTest_properties φ).2.2))
  obtain ⟨hdc,hdp⟩ := vertical_second_support (heightTest_properties φ).1 (heightTest_properties φ).2.1
  obtain ⟨hdsq,hdsqp⟩ := heightSq_support hdc hdp
  have hiY := OriginalResolventCuspDistribution.seed_pair_integrable χ F σ
    (HorizontalMeanSeed.seed (heightSq (deriv (deriv (heightTest φ)))) hdsq hdsqp
      (heightSq_smooth (vertical_second_smooth (heightTest_properties φ).2.2)))
  refine (integral_lap_tensor _ (heightTest_properties φ).2.2 _
    (OriginalCuspMeanEquation.representative_periodic χ F σ hs) hiX hiY).trans ?_
  rw [inner_eq_mean χ F σ hs,← integral_neg]
  calc
    _ = ∫y in Set.Ioi (0:ℝ),(lapTest φ).val y •
        mean (fun z => representative χ F (scaling q σ • z)) y := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [Complex.real_smul,lapTest_cast,neg_mul]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy ((lapTest φ).property.2.2 h)),zero_smul])

/-- The actual original L² Laplacian value is again a literal incomplete series. -/
theorem lapValue_eq (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2)
    (hs : Singular χ σ) (φ : PositiveTestSpace.space) :
    lapValue (character χ) (norm_character χ) (OriginalIncompleteEisenstein.seed (q:=q) σ φ)=
      OriginalIncompleteEisenstein.value χ σ (lapTest φ) :=
  ext_inner_left ℂ fun F => inner_lap χ F σ hs φ

/-- Original unbounded-domain membership and exact differential intertwining, without a spectral premise. -/
theorem laplacian_value (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2)
    (hs : Singular χ σ) (φ : PositiveTestSpace.space) :
    ∃hd : OriginalIncompleteEisenstein.value χ σ φ∈AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨OriginalIncompleteEisenstein.value χ σ φ,hd⟩=OriginalIncompleteEisenstein.value χ σ (lapTest φ) := by
  obtain ⟨hd,he⟩ := AutomorphicLaplacianTests.test_domain (character χ) (norm_character χ)
    (OriginalIncompleteEisenstein.seed (q:=q) σ φ)
  exact ⟨hd,he.trans (lapValue_eq χ σ hs φ)⟩

end DirichletWeylBound.OriginalIncompleteLaplacian
