module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteEisenstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.InfinityIncompleteSeries
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspScaling
open CuspNebentypus OriginalIncompleteEisenstein HorizontalMeanPairing
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

lemma singular_one (χ : DirichletCharacter ℂ q) : Singular χ (1:KloostermanCosets.SL2) := by
  rw [singular_iff,multiplier_formula]
  simp

/-- The zero-th coefficient is exactly the conjugate horizontal mean, for every actual L² vector. -/
lemma conj_mode_zero (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (σ : KloostermanCosets.SL2) (y : ℝ) :
    conj (CuspFourierMode.mode χ F σ 0 y)=
      mean (fun z => representative χ F (scaling q σ • z)) y := by
  simp only [CuspFourierMode.mode,CuspFourierMode.weightedPull,CuspFourierPhase.phase,
    CuspFourierPhase.frequency,neg_zero,Int.cast_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
  rw [mean,intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_conj,
    ← integral_Ico_eq_integral_Ioc]
  rfl

/-- The actual full-group compact seed and the actual stabilizer-coset incomplete series coincide. -/
theorem value_eq_poincare (χ : DirichletCharacter ℂ q) (φ : PositiveTestSpace.space)
    {a b : ℝ} (ha : 0<a) (hs : Function.support (heightTest φ)⊆Set.Icc a b) :
    OriginalIncompleteEisenstein.value χ 1 φ=
      PoincareDomainL2.value χ 0 (heightTest φ) (heightTest_properties φ).2.2.continuous ha hs := by
  apply ext_inner_left ℂ
  intro F
  rw [inner_eq_mean χ F _ (singular_one χ),OriginalPoincareCoefficient.inner_eq_mode]
  symm
  calc
    _ = ∫y in Set.Ioi (0:ℝ),φ.val y • mean (fun z => representative χ F (scaling q 1 • z)) y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hn : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
      have hw : heightTest φ y/(y:ℂ)^2=(φ.val y:ℂ) := by
        unfold heightTest
        push_cast
        field_simp
      rw [hw,conj_mode_zero,Complex.real_smul]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (φ.property.2.2 h)),zero_smul])

end DirichletWeylBound.InfinityIncompleteSeries
