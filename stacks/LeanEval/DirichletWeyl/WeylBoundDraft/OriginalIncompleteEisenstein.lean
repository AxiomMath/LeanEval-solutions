module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspMeanEquation
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMeanLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveTestSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalIncompleteEisenstein
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 WeightedGradientL2
open EffectiveNebentypus CuspidalZeroMode CuspScaling CuspNebentypus
open HorizontalMeanPairing CompactPositiveTest
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q]

/-- The y² factor cancels the original hyperbolic measure in the mean pairing. -/
def heightTest (φ : PositiveTestSpace.space) (y : ℝ) : ℂ := ((y^2*φ.val y:ℝ):ℂ)

lemma heightTest_properties (φ : PositiveTestSpace.space) :
    HasCompactSupport (heightTest φ) ∧ tsupport (heightTest φ)⊆Set.Ioi (0:ℝ) ∧
      ContDiff ℝ ∞ (heightTest φ) := by
  have hg := pow_mul_good φ.property 2
  have he : tsupport (heightTest φ)=tsupport (fun y => y^2*φ.val y) := by
    change closure {y | ((y^2*φ.val y:ℝ):ℂ)≠0}=closure {y | y^2*φ.val y≠0}
    congr 1
    ext y
    simp
  refine ⟨?_,he ▸ hg.2.2,Complex.ofRealCLM.contDiff.comp hg.1⟩
  change IsCompact (tsupport (heightTest φ))
  rw [he]
  exact hg.2.1

/-- A literal original compact smooth cusp seed, transported by the normalized scaling. -/
def seed (σ : KloostermanCosets.SL2) (φ : PositiveTestSpace.space) : SmoothSeed :=
  TransportedSmoothSeed.seed (scaling q σ)⁻¹ (OriginalResolventCuspDistribution.scaling_inv_pos σ)
    (HorizontalMeanSeed.seed (heightTest φ) (heightTest_properties φ).1
      (heightTest_properties φ).2.1 (heightTest_properties φ).2.2)

/-- The actual incomplete Eisenstein vector is a genuine full-group compact Poincare sum. -/
def value (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2)
    (φ : PositiveTestSpace.space) : DomainL2 q :=
  WeightedGradientL2.value (character χ) (norm_character χ) (seed (q:=q) σ φ)

lemma weight_heightTest (φ : PositiveTestSpace.space) {y : ℝ} (hy : 0<y) :
    weight (heightTest φ) y=(φ.val y:ℂ) := by
  unfold weight heightTest
  push_cast
  have hyC : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp

/-- Exact convergent pairing of the actual incomplete series with every original L² vector. -/
theorem inner_eq_mean (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (φ : PositiveTestSpace.space) :
    inner ℂ F (value χ σ φ)=∫y : ℝ,φ.val y •
      mean (fun z => representative χ F (scaling q σ • z)) y := by
  unfold value seed
  rw [OriginalL2Unfolding.inner_value]
  have htransport := TransportedSmoothSeed.pair_integral (scaling q σ)⁻¹
    (OriginalResolventCuspDistribution.scaling_inv_pos σ)
    (HorizontalMeanSeed.seed (heightTest φ) (heightTest_properties φ).1
      (heightTest_properties φ).2.1 (heightTest_properties φ).2.2)
    (representative χ F)
  simp only [inv_inv] at htransport
  refine htransport.trans ?_
  have hi := OriginalResolventCuspDistribution.seed_pair_integrable χ F σ
    (HorizontalMeanSeed.seed (heightTest φ) (heightTest_properties φ).1
      (heightTest_properties φ).2.1 (heightTest_properties φ).2.2)
  refine (HorizontalMeanPairing.integral_tensor _ _
    (OriginalCuspMeanEquation.representative_periodic χ F σ hs) hi).trans ?_
  calc
    _ = ∫y in Set.Ioi (0:ℝ),φ.val y • mean (fun z => representative χ F (scaling q σ • z)) y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [weight_heightTest φ hy,Complex.real_smul]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (φ.property.2.2 h)),zero_smul])

lemma integrable_mean_pair (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (σ : KloostermanCosets.SL2) (φ : PositiveTestSpace.space) :
    Integrable (fun y => φ.val y • mean (fun z => representative χ F (scaling q σ • z)) y) :=
  PositiveTestSpace.integrable_pair (OriginalMeanLocal.locallyIntegrableOn χ F σ) φ.property

/-- Cuspidal vectors annihilate every actual incomplete series at singular atlas cusps. -/
theorem inner_eq_zero (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) (i : RationalCuspAtlas.Orbits q)
    (hi : Singular χ (RationalCuspAtlas.matrix i)) (φ : PositiveTestSpace.space) :
    inner ℂ F (value χ (RationalCuspAtlas.matrix i) φ)=0 := by
  rw [inner_eq_mean χ F _ hi φ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Ioi (0:ℝ)) (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (φ.property.2.2 h)),zero_smul])]
  apply integral_eq_zero_of_ae
  filter_upwards [OriginalCuspMeanEquation.mean_eq_zero_ae χ F hF i hi] with y hy
  simp only [hy,Pi.zero_apply,smul_zero]

end DirichletWeylBound.OriginalIncompleteEisenstein
