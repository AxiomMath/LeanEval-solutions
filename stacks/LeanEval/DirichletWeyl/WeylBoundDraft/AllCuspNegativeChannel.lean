module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNegativeProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzFrequencyReflection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspNegativeChannel
open Classical Complex MeasureTheory AllCuspLogPackets SchwartzAngularEnergy
open AllCuspNegativeSchwartz AllCuspPositiveSchwartzData SchwartzFrequencyReflection
open scoped FourierTransform
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma negative_reflect (g : SchwartzMap ℝ ℂ) (hg : AllCuspPositiveFrequency.Positive g) :
    Negative (reflect g) := by
  intro t ht
  rw [transform_reflect,hg (-t) (by linarith)]

lemma positive_reflect (g : SchwartzMap ℝ ℂ) (hg : Negative g) :
    AllCuspPositiveFrequency.Positive (reflect g) := by
  intro t ht
  rw [transform_reflect,hg (-t) (by linarith)]

/-- Coordinatewise literal reflection into original negative Schwartz seeds. -/
def reflectedSeeds : seeds χ→ₗ[ℂ] (SingularCusp χ→SchwartzMap ℝ ℂ) where
  toFun g i := reflect (g.val i)
  map_add' g h := by funext i; exact reflect.map_add _ _
  map_smul' c g := by funext i; exact reflect.map_smul c _

lemma reflectedSeeds_negative (g : seeds χ) (i : SingularCusp χ) :
    Negative (reflectedSeeds χ g i) := negative_reflect _ (g.property i)

/-- The genuine negative wave, parametrized by positive reflected angular data. -/
def normalized (hχ : χ^2≠1) : seeds χ→ₗ[ℂ] CompactQuotientL2.DomainL2 q :=
  (Real.sqrt (2*Real.pi):ℂ) • ((AllCuspSchwartzExtension.linear χ hχ).comp (reflectedSeeds χ))

lemma normalized_apply (hχ : χ^2≠1) (g : seeds χ) :
    normalized χ hχ g=(Real.sqrt (2*Real.pi):ℂ) • AllCuspSchwartzSynthesis.wave χ (reflectedSeeds χ g) := rfl

lemma norm_normalized (hχ : χ^2≠1) (g : seeds χ) : ‖normalized χ hχ g‖=‖data χ g‖ := by
  have hs : ‖normalized χ hχ g‖^2=‖data χ g‖^2 := by
    rw [normalized_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
      wave_norm_sq χ hχ _ (reflectedSeeds_negative χ g),norm_data_sq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x : ℝ=>x^2) (norm_reflect_L2 (g.val i))
  nlinarith [norm_nonneg (normalized χ hχ g),norm_nonneg (data χ g)]

/-- Isometric extension of the original negative channel, with the same full cusp L2 domain. -/
def isometry (hχ : χ^2≠1) : AllCuspPositiveL2Data.H χ→ₗᵢ[ℂ] CompactQuotientL2.DomainL2 q :=
  (normalized χ hχ).extendOfIsometry (denseRange_data χ) (norm_normalized χ hχ)

lemma isometry_schwartz (hχ : χ^2≠1) (g : seeds χ) :
    isometry χ hχ (data χ g)=
      (Real.sqrt (2*Real.pi):ℂ) • AllCuspSchwartzSynthesis.wave χ (reflectedSeeds χ g) :=
  LinearMap.extendOfIsometry_eq (normalized χ hχ) (denseRange_data χ) (norm_normalized χ hχ) g

/-- Every original negative Schwartz seed is represented, not only a chosen dense family. -/
def positiveSeed (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) : seeds χ :=
  ⟨fun i=>reflect (h i),fun i=>positive_reflect (h i) (hh i)⟩

lemma reflected_positiveSeed (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,Negative (h j)) :
    reflectedSeeds χ (positiveSeed χ h hh)=h := by
  funext i
  exact reflect_reflect (h i)

lemma isometry_original_negative (hχ : χ^2≠1) (h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hh : ∀ j,Negative (h j)) :
    isometry χ hχ (data χ (positiveSeed χ h hh))=
      (Real.sqrt (2*Real.pi):ℂ) • AllCuspSchwartzSynthesis.wave χ h := by
  rw [isometry_schwartz,reflected_positiveSeed]

end DirichletWeylBound.AllCuspNegativeChannel
