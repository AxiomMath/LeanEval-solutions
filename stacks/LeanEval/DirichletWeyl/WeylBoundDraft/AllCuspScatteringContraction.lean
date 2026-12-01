module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNegativeChannel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteringContraction
open Classical Complex MeasureTheory AllCuspLogPackets
open AllCuspPositiveL2Projection AllCuspNegativeProjection
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

/-- The scattering operator obtained from the actual negative channel and positive adjoint. -/
def operator : AllCuspPositiveL2Data.H χ→L[ℂ] AllCuspPositiveL2Data.H χ :=
  (restriction χ hχ).comp (AllCuspNegativeChannel.isometry χ hχ).toContinuousLinearMap

lemma restriction_norm_le (F : CompactQuotientL2.DomainL2 q) : ‖restriction χ hχ F‖≤‖F‖ := by
  have he := residual_norm_identity χ hχ F
  nlinarith [sq_nonneg ‖F-projection χ hχ F‖,norm_nonneg F,norm_nonneg (restriction χ hχ F)]

lemma norm_operator_le (F : AllCuspPositiveL2Data.H χ) : ‖operator χ hχ F‖≤‖F‖ := by
  exact (restriction_norm_le χ hχ _).trans_eq ((AllCuspNegativeChannel.isometry χ hχ).norm_map F)

lemma opNorm_le : ‖operator χ hχ‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  simpa only [one_mul] using norm_operator_le χ hχ F

/-- Exact literal scattering-matrix agreement for every original negative Schwartz wave. -/
lemma operator_original_negative (h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hh : ∀ j,AllCuspNegativeSchwartz.Negative (h j)) :
    operator χ hχ (AllCuspPositiveSchwartzData.data χ (AllCuspNegativeChannel.positiveSeed χ h hh))=
      AllCuspScatteringL2Coefficients.data χ h hh := by
  change restriction χ hχ (AllCuspNegativeChannel.isometry χ hχ _) = _
  rw [AllCuspNegativeChannel.isometry_original_negative,map_smul,restriction_wave χ hχ h hh,
    smul_smul,mul_inv_cancel₀ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'),one_smul]

lemma operator_schwartz (g : AllCuspPositiveSchwartzData.seeds χ) :
    operator χ hχ (AllCuspPositiveSchwartzData.data χ g)=
      AllCuspScatteringL2Coefficients.data χ (AllCuspNegativeChannel.reflectedSeeds χ g)
        (AllCuspNegativeChannel.reflectedSeeds_negative χ g) := by
  change restriction χ hχ (AllCuspNegativeChannel.isometry χ hχ _) = _
  rw [AllCuspNegativeChannel.isometry_schwartz,map_smul,
    restriction_wave χ hχ _ (AllCuspNegativeChannel.reflectedSeeds_negative χ g),
    smul_smul,mul_inv_cancel₀ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'),one_smul]

lemma operator_schwartz_ae (g : AllCuspPositiveSchwartzData.seeds χ) (i : SingularCusp χ) :
    ((operator χ hχ (AllCuspPositiveSchwartzData.data χ g) i).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>∑ j,AllCuspBoundaryMatrix.matrix χ (-t) i j * SchwartzAngularEnergy.transform (g.val j) t := by
  rw [operator_schwartz]
  filter_upwards [AllCuspScatteringL2Coefficients.data_ae χ _
    (AllCuspNegativeChannel.reflectedSeeds_negative χ g) i] with t ht
  exact ht.trans (by
    unfold AllCuspScatteringL2Coefficients.matrixData AllCuspScatteringL2Coefficients.term
    simp only [AllCuspNegativeChannel.reflectedSeeds,LinearMap.coe_mk,AddHom.coe_mk,
      SchwartzFrequencyReflection.transform_reflect,neg_neg])

/-- The extended negative channel's defect is exactly the loss of norm under genuine scattering. -/
lemma defect_norm_sq (F : AllCuspPositiveL2Data.H χ) :
    ‖AllCuspNegativeChannel.isometry χ hχ F-
      projection χ hχ (AllCuspNegativeChannel.isometry χ hχ F)‖^2=
        ‖F‖^2-‖operator χ hχ F‖^2 := by
  rw [residual_norm_identity,(AllCuspNegativeChannel.isometry χ hχ).norm_map]
  rfl

lemma norm_preserved_iff (F : AllCuspPositiveL2Data.H χ) :
    ‖operator χ hχ F‖=‖F‖ ↔
      AllCuspNegativeChannel.isometry χ hχ F∈range χ hχ := by
  have he := defect_norm_sq χ hχ F
  rw [←projection_self_iff]
  constructor
  · intro hn
    rw [hn,sub_self] at he
    have hz : AllCuspNegativeChannel.isometry χ hχ F-
        projection χ hχ (AllCuspNegativeChannel.isometry χ hχ F)=0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp he)
    exact (sub_eq_zero.mp hz).symm
  · intro hp
    rw [hp,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at he
    nlinarith [norm_nonneg (operator χ hχ F),norm_nonneg F]

end DirichletWeylBound.AllCuspScatteringContraction
