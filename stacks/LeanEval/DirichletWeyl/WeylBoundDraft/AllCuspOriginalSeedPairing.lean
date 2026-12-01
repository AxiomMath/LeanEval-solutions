module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnIntegralPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactColumnSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspStrictPositiveData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspOriginalSeedPairing
open Classical Complex Set MeasureTheory AllCuspLogPackets WeightedGradientL2 EffectiveNebentypus
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The existing original compact full-group Poincare vector. -/
abbrev original (φ : SmoothSeed) : CompactQuotientL2.DomainL2 q :=
  WeightedGradientL2.value (character χ) (norm_character χ) φ

omit [NeZero q] in
lemma original_ae (φ : SmoothSeed) :
    (original χ φ : UpperHalfPlane→ℂ)=ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
      WeightedCompactPoincare.wseries (character χ) φ.val :=
  (CompactQuotientL2.wseries_memLp (character χ) (norm_character χ) φ.property.1 φ.property.2.continuous).coeFn_toLp

lemma support_ne_zero (a : StrictPositiveSmoothL2.space) : 0∉tsupport a.val.val := by
  intro h
  exact (lt_irrefl (0:ℝ)) (a.property h)

lemma inner_wave (hχ : χ^2≠1) (φ : SmoothSeed)
    (a : SingularCusp χ→StrictPositiveSmoothL2.space) :
    inner ℂ (original χ φ) (AllCuspCompactFrequency.wave χ (AllCuspStrictPositiveData.positive χ a))=
      (2*Real.pi:ℂ)⁻¹*∑j : SingularCusp χ,∫t : ℝ,(a j).val.val t*
        AllCuspColumnSeedPair.pair χ j φ (EisensteinCriticalDomain.criticalPoint t) := by
  rw [L2.inner_def]
  calc
    _=∫z in HyperbolicQuotient.gamma0Domain q,
      ∑j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*(conj (WeightedCompactPoincare.wseries (character χ) φ.val z)*
        AllCuspColumnCompactIntegral.value χ j (a j).val z) := by
      apply integral_congr_ae
      filter_upwards [original_ae χ φ,AllCuspCompactColumnSynthesis.wave_ae χ hχ (fun j=>(a j).val)] with z hz hw
      change inner ℂ ((original χ φ) z) ((AllCuspSchwartzSynthesis.wave χ (fun j=>AllCuspCompactFrequency.seed (a j).val)) z)=_
      rw [hz,hw,RCLike.inner_apply,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _=>by ring)
    _=∑j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*∫z in HyperbolicQuotient.gamma0Domain q,
      conj (WeightedCompactPoincare.wseries (character χ) φ.val z)*AllCuspColumnCompactIntegral.value χ j (a j).val z := by
      rw [integral_finsetSum _ (fun j _=>(AllCuspColumnIntegralPair.original_pair χ j (a j).val (support_ne_zero (a j)) φ).1.const_mul _)]
      simp_rw [integral_const_mul]
    _=_ := by
      simp_rw [(AllCuspColumnIntegralPair.original_pair χ _ _ (support_ne_zero _) φ).2]
      rw [Finset.mul_sum]

lemma inner_isometry (hχ : χ^2≠1) (φ : SmoothSeed)
    (a : SingularCusp χ→StrictPositiveSmoothL2.space) :
    inner ℂ (original χ φ) (AllCuspPositiveL2Isometry.isometry χ hχ (AllCuspStrictPositiveData.data χ a))=
      (Real.sqrt (2*Real.pi):ℂ)⁻¹*∑j : SingularCusp χ,∫t : ℝ,(a j).val.val t*
        AllCuspColumnSeedPair.pair χ j φ (EisensteinCriticalDomain.criticalPoint t) := by
  rw [AllCuspStrictPositiveData.data,AllCuspPositiveL2Isometry.isometry_compact,inner_smul_right,inner_wave χ hχ]
  rw [←mul_assoc]
  have hn := AllCuspNegativeProjection.sqrt_angular_identity
  push_cast at hn
  rw [hn]

end DirichletWeylBound.AllCuspOriginalSeedPairing
