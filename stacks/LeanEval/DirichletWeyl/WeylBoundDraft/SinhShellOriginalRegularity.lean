module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOriginalSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellOriginalRegularity
open ProductMellin CoupledPoissonDomination

/-- The actual uncut original shell is smooth in all H coordinates. Clipping only the phase
outside the genuine shell support proves this without changing the original integral. -/
lemma smooth {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ u R x : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a) := by
  let v : Space 4×ℝ→ℝ := fun p=>r*positiveClip (1/2) p.2
  have hv : ContDiff ℝ ∞ v := contDiff_const.mul ((contDiff_positiveClip (1/2)).comp contDiff_snd)
  have hv0 (p : Space 4×ℝ) : 0<v p := by
    apply mul_pos hr
    have hh := positiveClip_lower (by norm_num : (0:ℝ)<1/2) p.2
    linarith only [hh]
  have hshape : ContDiff ℝ ∞ (fun p=>SinhResidualPhase.shape (v p)) :=
    contDiff_const.add ((hv.sinh.inv (fun p=>(Real.sinh_pos_iff.mpr (hv0 p)).ne')).pow 2)
  have hratio : ContDiff ℝ ∞ (fun p : Space 4×ℝ=>CubicPhaseMellin.ratio (expPoint p.1)) := by
    simp_rw [CubicPhaseMellin.ratio_expPoint]
    unfold CubicPhaseMellin.linearRatio
    fun_prop
  let G : Space 4×ℝ→ℂ := fun p=>SinhResidualPhase.factor (σ*x*CubicPhaseMellin.ratio (expPoint p.1)) (v p)*
    (ShortPacketIdentity.centerPhase (-1) b (r*p.2)*
      AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a p)
  have hG : ContDiff ℝ ∞ G := by
    apply ContDiff.mul
    · unfold SinhResidualPhase.factor
      apply Complex.contDiff_exp.comp
      apply ContDiff.mul contDiff_const
      exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_const.mul hratio)).mul hshape)
    · apply ContDiff.mul
      · unfold ShortPacketIdentity.centerPhase
        exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd))).cexp
      · exact AdmissibleShortSinhTransverseRetained.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r R a
  have hz (z : Space 4)(w : ℝ)(hw : w∉Icc (1/2:ℝ) 2) :
      AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 :=
    image_eq_zero_of_notMem_tsupport (fun hm=>hw (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a hm).2)
  have hint := JointSmoothIntegral.contDiff_integral_uniform_support volume hG (L:=Icc (1/2:ℝ) 2) isCompact_Icc
    (fun z w hw=>by simp only [G,hz z w hw,mul_zero])
  have he : SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a=
      fun z=>(r:ℂ)*(F.value p z*(Real.exp (2*z 3):ℂ))*∫w : ℝ,G (z,w) := by
    funext z
    unfold SinhShellOriginalSeparation.original
    congr 1
    apply integral_congr_ae
    filter_upwards [] with w
    by_cases hw : w∈Icc (1/2:ℝ) 2
    · simp only [G,v,positiveClip_eq (by norm_num : (0:ℝ)<1/2) hw.1]
    · simp only [G,hz z w hw,mul_zero]
  rw [he]
  apply ContDiff.mul _ hint
  apply ContDiff.mul contDiff_const
  apply ContDiff.mul (F.smooth p)
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_coordinate 3)).exp)

lemma support {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R x : ℝ)(a : Fin 3→ℝ) :
    tsupport (SinhShellOriginalSeparation.original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a)⊆F.supportSet := by
  apply closure_minimal _ F.compact.isClosed
  intro z hz
  apply F.support p
  apply subset_closure
  by_contra he
  apply hz
  have he' : F.value p z=0 := not_not.mp he
  simp only [SinhShellOriginalSeparation.original,he',zero_mul,mul_zero]

end DirichletWeylBound.SinhShellOriginalRegularity
