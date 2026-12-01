module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveL2Data
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPositiveSchwartzData
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspPositiveFrequency
open SchwartzAngularEnergy
open scoped FourierTransform
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual angular Fourier transform as a Schwartz function, including its frequency scaling. -/
def angularMap : SchwartzMap ℝ ℂ→L[ℂ] SchwartzMap ℝ ℂ :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=ℝ)
      (Units.mk0 ((2*Real.pi)⁻¹) (by positivity)))).comp (SchwartzMap.fourierTransformCLM ℂ)

lemma angularMap_apply (g : SchwartzMap ℝ ℂ) (t : ℝ) : angularMap g t=transform g t := by
  change (𝓕 g) ((2*Real.pi)⁻¹*t)=(𝓕 g) (t/(2*Real.pi))
  rw [mul_comm,←div_eq_mul_inv]

def amplitude : SchwartzMap ℝ ℂ→ₗ[ℂ] PositiveHalfLineL2.H :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp angularMap).toLinearMap

lemma amplitude_ae (g : SchwartzMap ℝ ℂ) : (amplitude g : ℝ→ℂ)=ᵐ[volume] transform g := by
  filter_upwards [(angularMap g).coeFn_toLp 2 volume] with t ht
  exact ht.trans (angularMap_apply g t)

lemma norm_amplitude_sq (g : SchwartzMap ℝ ℂ) :
    ‖amplitude g‖^2=(2*Real.pi)*‖g.toLp 2 volume‖^2 := by
  rw [←integral_norm_sq,←L2MassControl.integral_sq_norm]
  apply integral_congr_ae
  filter_upwards [amplitude_ae g] with t ht
  rw [ht]

/-- Original full-index Schwartz seeds with genuinely positive angular frequency support. -/
def seeds : Submodule ℂ (SingularCusp χ→SchwartzMap ℝ ℂ) where
  carrier := {g | ∀ i,Positive (g i)}
  zero_mem' := by intro i t _; simp [transform]
  add_mem' := by
    intro g h hg hh i t ht
    have he := congrArg (fun f : SchwartzMap ℝ ℂ=>f t) (angularMap.map_add (g i) (h i))
    simp only [add_apply,angularMap_apply] at he
    change transform (g i+h i) t=0
    rw [he,hg i t ht,hh i t ht,zero_add]
  smul_mem' := by
    intro c g hg i t ht
    have he := congrArg (fun f : SchwartzMap ℝ ℂ=>f t) (angularMap.map_smul c (g i))
    simp only [smul_apply,angularMap_apply] at he
    change transform (c•g i) t=0
    rw [he,hg i t ht,smul_zero]

/-- Actual angular Fourier L2 data of positive Schwartz seeds in the original cusp coordinates. -/
def data : seeds χ→ₗ[ℂ] AllCuspPositiveL2Data.H χ where
  toFun g := WithLp.toLp 2 (fun i=>⟨amplitude (g.val i),by
    apply (PositiveHalfLineL2.mem_space_iff _).mpr
    filter_upwards [amplitude_ae (g.val i)] with t ht
    intro hle
    rw [ht]
    exact g.property i t hle⟩)
  map_add' g h := by
    apply WithLp.ofLp_injective 2
    funext i
    apply Subtype.ext
    exact amplitude.map_add (g.val i) (h.val i)
  map_smul' c g := by
    apply WithLp.ofLp_injective 2
    funext i
    apply Subtype.ext
    exact amplitude.map_smul c (g.val i)

lemma data_apply (g : seeds χ) (i : SingularCusp χ) : (data χ g i).val=amplitude (g.val i) := rfl

lemma norm_data_sq (g : seeds χ) :
    ‖data χ g‖^2=(2*Real.pi)*∑ i,‖(g.val i).toLp 2 volume‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ i,‖amplitude (g.val i)‖^2)=_
  simp only [norm_amplitude_sq,Finset.mul_sum]

/-- The original Schwartz wave with the exact ordinary-Lebesgue normalization. -/
def normalized (hχ : χ^2≠1) : seeds χ→ₗ[ℂ] CompactQuotientL2.DomainL2 q :=
  (Real.sqrt (2*Real.pi):ℂ) • ((AllCuspSchwartzExtension.linear χ hχ).comp (seeds χ).subtype)

lemma normalized_apply (hχ : χ^2≠1) (g : seeds χ) :
    normalized χ hχ g=(Real.sqrt (2*Real.pi):ℂ) • AllCuspSchwartzSynthesis.wave χ g.val := rfl

lemma norm_normalized (hχ : χ^2≠1) (g : seeds χ) : ‖normalized χ hχ g‖=‖data χ g‖ := by
  have hs : ‖normalized χ hχ g‖^2=‖data χ g‖^2 := by
    rw [normalized_apply,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
      AllCuspPositiveFrequency.wave_norm_sq χ hχ g.val g.property,norm_data_sq]
  nlinarith [norm_nonneg (normalized χ hχ g),norm_nonneg (data χ g)]

/-- Genuine inverse angular Fourier seeds of the original compact positive amplitudes. -/
def compactSeeds (g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) : seeds χ :=
  ⟨fun i=>AllCuspCompactFrequency.seed (g i).val,fun i=>AllCuspCompactFrequency.positive_seed (g i)⟩

lemma data_compactSeeds (g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) :
    data χ (compactSeeds χ g)=AllCuspPositiveL2Data.data χ g := by
  apply WithLp.ofLp_injective 2
  funext i
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [amplitude_ae (AllCuspCompactFrequency.seed (g i).val),
    CompactSmoothL2Tests.toLp_ae (g i).val] with t ht hg
  exact ht.trans ((AllCuspCompactFrequency.transform_seed (g i).val t).trans hg.symm)

lemma denseRange_data : DenseRange (data χ) := by
  apply (AllCuspPositiveL2Data.denseRange_data χ).mono
  rintro F ⟨g,rfl⟩
  exact ⟨compactSeeds χ g,data_compactSeeds χ g⟩

end DirichletWeylBound.AllCuspPositiveSchwartzData
