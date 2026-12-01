module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveSchwartzData
public import Mathlib.Analysis.Normed.Operator.Extend

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPositiveL2Isometry
open Classical Complex MeasureTheory Filter Topology AllCuspLogPackets
open AllCuspPositiveSchwartzData
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

/-- The actual positive-half-line L2 wave isometry in the original quotient Hilbert space. -/
def isometry : AllCuspPositiveL2Data.H χ→ₗᵢ[ℂ] CompactQuotientL2.DomainL2 q :=
  (normalized χ hχ).extendOfIsometry (denseRange_data χ) (norm_normalized χ hχ)

/-- Exact agreement with every original positive Schwartz wave, not just compact-frequency inputs. -/
lemma isometry_schwartz (g : seeds χ) :
    isometry χ hχ (data χ g)=
      (Real.sqrt (2*Real.pi):ℂ) • AllCuspSchwartzSynthesis.wave χ g.val :=
  LinearMap.extendOfIsometry_eq (normalized χ hχ) (denseRange_data χ) (norm_normalized χ hχ) g

lemma isometry_compact (g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) :
    isometry χ hχ (AllCuspPositiveL2Data.data χ g)=
      (Real.sqrt (2*Real.pi):ℂ) • AllCuspCompactFrequency.wave χ g := by
  rw [←data_compactSeeds χ g,isometry_schwartz]
  rfl

lemma isometry_compactRange (g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) :
    isometry χ hχ (AllCuspPositiveL2Data.data χ g)=
      AllCuspFrequencyIsometry.isometry χ hχ (AllCuspFrequencyIsometry.dataEquiv χ g) := by
  rw [isometry_compact,AllCuspFrequencyIsometry.isometry_data]

/-- Actual smooth compact positive-frequency wave approximants converge to the full L2 wave. -/
lemma tendsto_compact_waves (F : AllCuspPositiveL2Data.H χ) :
    Tendsto (fun n=>(Real.sqrt (2*Real.pi):ℂ) •
      AllCuspCompactFrequency.wave χ (AllCuspPositiveL2Data.approx χ F n)) atTop (𝓝 (isometry χ hχ F)) := by
  have h := (isometry χ hχ).continuous.continuousAt.tendsto.comp
    (AllCuspPositiveL2Data.tendsto_data_approx χ F)
  simpa only [Function.comp_def,isometry_compact] using h

lemma unique (J : AllCuspPositiveL2Data.H χ→ₗᵢ[ℂ] CompactQuotientL2.DomainL2 q)
    (hJ : ∀ g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace,
      J (AllCuspPositiveL2Data.data χ g)=(Real.sqrt (2*Real.pi):ℂ) • AllCuspCompactFrequency.wave χ g) :
    J=isometry χ hχ := by
  apply DFunLike.ext
  intro F
  refine (AllCuspPositiveL2Data.denseRange_data χ).induction_on
    (p:=fun F=>J F=isometry χ hχ F) F
    (isClosed_eq J.continuous (isometry χ hχ).continuous) ?_
  intro g
  rw [hJ,isometry_compact]

lemma inner_map (F G : AllCuspPositiveL2Data.H χ) :
    inner ℂ (isometry χ hχ F) (isometry χ hχ G)=inner ℂ F G :=
  LinearIsometry.inner_map_map (𝕜:=ℂ) (isometry χ hχ) F G

lemma norm_map (F : AllCuspPositiveL2Data.H χ) : ‖isometry χ hχ F‖=‖F‖ :=
  (isometry χ hχ).norm_map F

end DirichletWeylBound.AllCuspPositiveL2Isometry
