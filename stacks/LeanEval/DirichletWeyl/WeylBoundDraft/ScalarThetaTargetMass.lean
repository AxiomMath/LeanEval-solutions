module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelCoefficient
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScalarThetaTargetMass
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaKernelCoefficient TernaryThetaCosetTranslation

lemma restrict_fd_eq_fdo : volume.restrict ModularGroup.fd=volume.restrict ModularGroup.fdo := by
  apply Measure.restrict_congr_set
  apply ae_eq_set.mpr
  exact ⟨HyperbolicQuotient.boundary_null,by simp [sdiff_eq_empty.mpr ModularGroup.fdo_subset_fd]⟩

lemma open_volume_pos {U : Set ℍ} (hU : IsOpen U) (hne : U.Nonempty) : 0<volume U := by
  apply pos_iff_ne_zero.mpr
  intro h
  have hn := (HyperbolicQuotient.volume_null_iff_coe_image U).mp h
  have hp : 0<volume (UpperHalfPlane.coe '' U) :=
    IsOpen.measure_pos volume (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU) (hne.image _)
  exact hp.ne' hn

/-- A nonzero value at an interior target point gives positive genuine hyperbolic mass. -/
lemma mass_pos_of_mem_fdo (ω : ℍ → ℝ) (F : ℍ → ℂ) (hω : Continuous ω) (hωp : ∀τ,0<ω τ)
    (hF : Continuous F) (hi : IntegrableOn (fun τ=>ω τ*‖F τ‖^2) ModularGroup.fdo)
    {τ : ℍ} (hτ : τ∈ModularGroup.fdo) (hne : F τ≠0) :
    0<∫τ in ModularGroup.fdo,ω τ*‖F τ‖^2 := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun τ=>mul_nonneg (hωp τ).le (sq_nonneg _))) hi).mpr
  have hd : Continuous (fun τ=>ω τ*‖F τ‖^2) := hω.mul (hF.norm.pow 2)
  apply open_volume_pos ((isOpen_ne.preimage hd).inter ModularGroup.isOpen_fdo)
  refine ⟨τ,?_,hτ⟩
  exact (mul_pos (hωp τ) (sq_pos_of_pos (norm_pos_iff.mpr hne))).ne'

lemma horizontal_mem_fdo (v : ℝ) (hv : 1<v) {x : ℝ} (hx : x∈Ioo (-1/2:ℝ) (1/2)) :
    horizontal v (by linarith) x∈ModularGroup.fdo := by
  constructor
  · change (1:ℝ)<Complex.normSq (⟨x,v⟩:ℂ)
    simp only [Complex.normSq_apply,Complex.normSq_mk]
    nlinarith [sq_nonneg x]
  · change |x|<1/2
    exact abs_lt.mpr ⟨by linarith [hx.1],hx.2⟩

/-- Continuity and actual unit translation move any nonzero high value into the interior strip. -/
lemma exists_nonzero_fdo (F : ℍ → ℂ) (hF : Continuous F)
    (hT : ∀τ,F (translate τ)=F τ) {τ : ℍ} (hv : 1<τ.im) (hne : F τ≠0) :
    ∃z∈ModularGroup.fdo,F z≠0 := by
  let f : ℝ → ℂ := fun x=>F (horizontal τ.im τ.im_pos x)
  have hf : Continuous f := hF.comp (continuous_horizontal _ _)
  have hp : Function.Periodic f 1 := by
    intro x
    have he : horizontal τ.im τ.im_pos (x+1)=translate (horizontal τ.im τ.im_pos x) := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [horizontal,translate]
    exact (congrArg F he).trans (hT (horizontal τ.im τ.im_pos x))
  obtain ⟨x,hx,he⟩ := hp.exists_mem_Ico (by norm_num : (0:ℝ)<1) τ.re (-1/2)
  have hn : f x≠0 := by
    rw [←he]
    exact hne
  have hexi : ∃y∈Ioo (-1/2:ℝ) (1/2),f y≠0 := by
    by_contra h
    push Not at h
    have hz : EqOn f (fun _=>0) (Ioo (-1/2:ℝ) (1/2)) := h
    have hc := hz.closure hf continuous_const
    rw [closure_Ioo (by norm_num : (-1/2:ℝ)≠1/2)] at hc
    exact hn (hc (by constructor <;> linarith [hx.1,hx.2]))
  obtain ⟨y,hy,hyn⟩ := hexi
  exact ⟨horizontal τ.im τ.im_pos y,horizontal_mem_fdo τ.im hv hy,hyn⟩

/-- Strict positivity from a genuine nonzero value above height one; no scalar modularity is used. -/
lemma mass_pos_of_high_value (ω : ℍ → ℝ) (F : ℍ → ℂ) (hω : Continuous ω) (hωp : ∀τ,0<ω τ)
    (hF : Continuous F) (hT : ∀τ,F (translate τ)=F τ)
    (hi : IntegrableOn (fun τ=>ω τ*‖F τ‖^2) ModularGroup.fdo)
    {τ : ℍ} (hv : 1<τ.im) (hne : F τ≠0) :
    0<∫τ in ModularGroup.fdo,ω τ*‖F τ‖^2 := by
  obtain ⟨z,hz,hn⟩ := exists_nonzero_fdo F hF hT hv hne
  exact mass_pos_of_mem_fdo ω F hω hωp hF hi hz hn

/-- A genuinely nonzero horizontal Fourier coefficient at height v>1 forces positive finite mass. -/
lemma mass_pos_of_coefficient (N : ℕ) (r : TernaryThetaDiscriminant.Residues N) (n : ℤ)
    (ω : ℍ → ℝ) (F : ℍ → ℂ) (hω : Continuous ω) (hωp : ∀τ,0<ω τ)
    (hF : Continuous F) (hT : ∀τ,F (translate τ)=F τ)
    (hi : IntegrableOn (fun τ=>ω τ*‖F τ‖^2) ModularGroup.fdo)
    (v : ℝ) (hv : 1<v) (hne : coefficient N r n F v (by linarith)≠0) :
    0<∫τ in ModularGroup.fdo,ω τ*‖F τ‖^2 := by
  have hx : ∃x : ℝ,F (horizontal v (by linarith) x)≠0 := by
    by_contra h
    push Not at h
    apply hne
    simp only [coefficient,h,mul_zero,integral_zero]
  obtain ⟨x,hx⟩ := hx
  exact mass_pos_of_high_value ω F hω hωp hF hT hi (τ:=horizontal v (by linarith) x) hv hx

end DirichletWeylBound.ScalarThetaTargetMass
