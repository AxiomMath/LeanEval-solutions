module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspParabolicIntegralPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOriginalSeedPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticCompactColumnSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticParabolicPairing
open Classical Complex Set MeasureTheory AllCuspLogPackets WeightedGradientL2 EffectiveNebentypus
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma inner_wave (hχ : χ^2=1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi)
    (a : SingularCusp χ→StrictPositiveSmoothL2.space) :
    inner ℂ (PoincareDomainL2.value χ n φ hφ hlo hs) (AllCuspQuadraticSchwartzSynthesis.wave χ (fun j=>AllCuspCompactFrequency.seed (a j).val))=
      (2*Real.pi:ℂ)⁻¹*∑j : SingularCusp χ,∫t : ℝ,(a j).val.val t*
        AllCuspParabolicColumnPair.pair χ j n φ (EisensteinCriticalDomain.criticalPoint t) := by
  rw [L2.inner_def]
  calc
    _=∫z in HyperbolicQuotient.gamma0Domain q,
      ∑j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*(conj (PoincareSeries.series χ n φ z)*
        AllCuspColumnCompactIntegral.value χ j (a j).val z) := by
      apply integral_congr_ae
      filter_upwards [PoincareDomainL2.value_ae χ n φ hφ hlo hs,AllCuspQuadraticCompactColumnSynthesis.wave_ae χ hχ (fun j=>(a j).val)] with z hz hw
      change inner ℂ ((PoincareDomainL2.value χ n φ hφ hlo hs) z) ((AllCuspQuadraticSchwartzSynthesis.wave χ (fun j=>AllCuspCompactFrequency.seed (a j).val)) z)=_
      rw [hz,hw,RCLike.inner_apply,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _=>by ring)
    _=∑j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*∫z in HyperbolicQuotient.gamma0Domain q,
      conj (PoincareSeries.series χ n φ z)*AllCuspColumnCompactIntegral.value χ j (a j).val z := by
      rw [integral_finsetSum _ (fun j _=>(AllCuspParabolicIntegralPair.original_pair χ j (a j).val (AllCuspOriginalSeedPairing.support_ne_zero (a j)) n φ hφ hlo hs).1.const_mul _)]
      simp_rw [integral_const_mul]
    _=_ := by
      simp_rw [(AllCuspParabolicIntegralPair.original_pair χ _ _ (AllCuspOriginalSeedPairing.support_ne_zero _) n φ hφ hlo hs).2]
      rw [Finset.mul_sum]

lemma inner_isometry (hχ : χ^2=1) (n : ℤ) (φ : ℝ→ℂ) (hφ : Continuous φ)
    {lo hi : ℝ} (hlo : 0<lo) (hs : Function.support φ⊆Icc lo hi)
    (a : SingularCusp χ→StrictPositiveSmoothL2.space) :
    inner ℂ (PoincareDomainL2.value χ n φ hφ hlo hs) (AllCuspQuadraticPositiveIsometry.isometry χ hχ (AllCuspStrictPositiveData.data χ a))=
      (Real.sqrt (2*Real.pi):ℂ)⁻¹*∑j : SingularCusp χ,∫t : ℝ,(a j).val.val t*
        AllCuspParabolicColumnPair.pair χ j n φ (EisensteinCriticalDomain.criticalPoint t) := by
  rw [AllCuspStrictPositiveData.data,AllCuspQuadraticPositiveIsometry.isometry_compact,inner_smul_right]
  change (Real.sqrt (2*Real.pi):ℂ)*inner ℂ (PoincareDomainL2.value χ n φ hφ hlo hs)
    (AllCuspQuadraticSchwartzSynthesis.wave χ (fun j=>AllCuspCompactFrequency.seed (a j).val))=_
  rw [inner_wave χ hχ n φ hφ hlo hs a]
  rw [←mul_assoc]
  have hn := AllCuspNegativeProjection.sqrt_angular_identity
  push_cast at hn
  rw [hn]

end DirichletWeylBound.AllCuspQuadraticParabolicPairing
