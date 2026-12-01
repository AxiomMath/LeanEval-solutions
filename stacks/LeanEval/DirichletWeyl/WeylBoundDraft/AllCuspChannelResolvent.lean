module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactFrequencyResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNegativeChannel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspChannelResolvent
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspPositiveL2Data
open CompactFrequencyResolvent AllCuspCompactFrequency AllCuspPositiveSchwartzData
open AllCuspSchwartzResolvent EffectiveNebentypus ScalarSchwartzOperator
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The genuine diagonal base-resolvent multiplier on the full original cusp-indexed L2 space. -/
def multiplier : H χ→L[ℂ] H χ :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : SingularCusp χ=>PositiveHalfLineL2.space)
  e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi (fun i=>
    AngularBaseMultiplier.operator.comp (ContinuousLinearMap.proj i))).comp e.toContinuousLinearMap)

lemma multiplier_apply (F : H χ) (i : SingularCusp χ) :
    multiplier χ F i=AngularBaseMultiplier.operator (F i) := rfl

lemma multiplier_ae (F : H χ) (i : SingularCusp χ) :
    ((multiplier χ F i).val : ℝ→ℂ)=ᵐ[volume] fun t=>AngularBaseMultiplier.weight t*(F i).val t :=
  AngularBaseMultiplier.operator_ae (F i)

lemma multiplier_compact (g : SingularCusp χ→positiveSpace) :
    multiplier χ (AllCuspPositiveL2Data.data χ g)=
      AllCuspPositiveL2Data.data χ (fun i=>positive (g i)) := by
  apply WithLp.ofLp_injective 2
  funext i
  exact positive_data (g i)

lemma positive_compact (hχ : χ^2≠1) (g : SingularCusp χ→positiveSpace) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (AllCuspPositiveL2Isometry.isometry χ hχ (AllCuspPositiveL2Data.data χ g))=
    AllCuspPositiveL2Isometry.isometry χ hχ
      (multiplier χ (AllCuspPositiveL2Data.data χ g)) := by
  rw [multiplier_compact,AllCuspPositiveL2Isometry.isometry_compact,
    AllCuspPositiveL2Isometry.isometry_compact,map_smul]
  congr 1
  have he (i : SingularCusp χ) : lap (5/4) (seed (positive (g i)).val)=seed (g i).val :=
    lap_seed (g i).val
  simpa only [AllCuspCompactFrequency.wave,he] using
    base_wave_shift χ hχ (fun i=>seed (positive (g i)).val)

/-- The original positive L2 channel intertwines the actual quotient base resolvent. -/
lemma positive_intertwining (hχ : χ^2≠1) (F : H χ) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (AllCuspPositiveL2Isometry.isometry χ hχ F)=
    AllCuspPositiveL2Isometry.isometry χ hχ (multiplier χ F) := by
  refine (AllCuspPositiveL2Data.denseRange_data χ).induction_on
    (p:=fun F=>AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (AllCuspPositiveL2Isometry.isometry χ hχ F)=
      AllCuspPositiveL2Isometry.isometry χ hχ (multiplier χ F)) F
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact positive_compact χ hχ

lemma negative_compact (hχ : χ^2≠1) (g : SingularCusp χ→positiveSpace) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (AllCuspNegativeChannel.isometry χ hχ (AllCuspPositiveL2Data.data χ g))=
    AllCuspNegativeChannel.isometry χ hχ
      (multiplier χ (AllCuspPositiveL2Data.data χ g)) := by
  rw [multiplier_compact,←data_compactSeeds χ g,←data_compactSeeds χ (fun i=>positive (g i)),
    AllCuspNegativeChannel.isometry_schwartz,AllCuspNegativeChannel.isometry_schwartz,map_smul]
  congr 1
  have he (i : SingularCusp χ) :
      lap (5/4) (AllCuspNegativeChannel.reflectedSeeds χ (compactSeeds χ (fun i=>positive (g i))) i)=
      AllCuspNegativeChannel.reflectedSeeds χ (compactSeeds χ g) i := by
    change lap (5/4) (SchwartzFrequencyReflection.reflect (seed (positive (g i)).val))=
      SchwartzFrequencyReflection.reflect (seed (g i).val)
    rw [←reflect_lap]
    exact congrArg SchwartzFrequencyReflection.reflect (lap_seed (g i).val)
  simpa only [he] using base_wave_shift χ hχ
    (AllCuspNegativeChannel.reflectedSeeds χ (compactSeeds χ (fun i=>positive (g i))))

/-- The original negative L2 channel obeys the same actual resolvent equation. -/
lemma negative_intertwining (hχ : χ^2≠1) (F : H χ) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (AllCuspNegativeChannel.isometry χ hχ F)=
    AllCuspNegativeChannel.isometry χ hχ (multiplier χ F) := by
  refine (AllCuspPositiveL2Data.denseRange_data χ).induction_on
    (p:=fun F=>AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (AllCuspNegativeChannel.isometry χ hχ F)=
      AllCuspNegativeChannel.isometry χ hχ (multiplier χ F)) F
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  exact negative_compact χ hχ

end DirichletWeylBound.AllCuspChannelResolvent
