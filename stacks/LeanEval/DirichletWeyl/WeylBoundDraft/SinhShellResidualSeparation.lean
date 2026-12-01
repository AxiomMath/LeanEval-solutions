module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveShapeMellinSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellResidualSeparation
open ProductMellin CubicPhaseMellin ShortMellinSeparation

/-- The original signed MINUS shell integral, retaining the real scalar cutoff, original moving
cutoff, true broad H weight and physical shell measure factor. -/
def raw {P : Type*}(F : UniformLogProfileFamily P)(p : P)(η : ℝ→ℂ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R x U : ℝ)(a : Fin 3→ℝ)(z : Space 4) : ℂ :=
  (r:ℂ)*(F.value p z*(Real.exp (2*z 3):ℂ))*∫w : ℝ,
    phaseProfile η (-2*Real.pi*σ*U) ((x/U)*ratio (expPoint z)*SinhResidualPhase.shape (r*w))*
      (ShortPacketIdentity.centerPhase (-1) b (r*w)*
        AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w))

lemma cutoff_phase (η : ℝ→ℂ)(σ x r w : ℝ){U : ℝ}(hU : U≠0)(z : Space 4) :
    phaseProfile η (-2*Real.pi*σ*U) ((x/U)*ratio (expPoint z)*SinhResidualPhase.shape (r*w))=
      η ((x/U)*ratio (expPoint z)*SinhResidualPhase.shape (r*w))*
        SinhResidualPhase.factor (σ*x*ratio (expPoint z)) (r*w) := by
  unfold phaseProfile SinhResidualPhase.factor
  congr 2
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hU]

/-- Exact scalar-frequency reconstruction of the literal original broad MINUS shell. -/
theorem raw_eq {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {η : ℝ→ℂ}{c d : ℝ}(hη : ContDiff ℝ ∞ η)(hc : 0<c)(heta : Function.support η⊆Icc c d)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u r R : ℝ){x U : ℝ}(hx : 0<x)(hU : 0<U)(a : Fin 3→ℝ)(z : Space 4) :
    raw F p η χ j l m σ s T Δ b Y₁ Y₂ u r R x U a z=
      ∫y : ℝ,character ((x/U)*ratio (expPoint z)) y*
        ((r:ℂ)*ShortExponentialMultiplier.kernel η (-2*Real.pi*σ*U) y*
          (F.value p z*(Real.exp (2*z 3):ℂ)*
            SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z)) := by
  let G : ℝ→ℂ := fun w=>ShortPacketIdentity.centerPhase (-1) b (r*w)*
    AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)
  have hcarr : ContDiff ℝ ∞ (fun w=>ShortPacketIdentity.centerPhase (-1) b (r*w)) := by
    unfold ShortPacketIdentity.centerPhase
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id))).cexp
  have hG : Continuous G := (hcarr.mul ((AdmissibleShortSinhTransverseRetained.smooth χ j l m σ hs hΔ hDT hb
    Y₁ Y₂ u r R a).comp (contDiff_const.prodMk contDiff_id))).continuous
  have hGc : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro w hw
    by_contra hn
    have hz : AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 :=
      image_eq_zero_of_notMem_tsupport (fun hm=>hn (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a hm).2)
    exact hw (by simp only [G,hz,mul_zero])
  have hshape : Measurable (fun w : ℝ=>SinhResidualPhase.shape (r*w)) := by
    unfold SinhResidualPhase.shape
    fun_prop
  have he := PositiveShapeMellinSeparation.integral_eq (μ := volume) (hG.integrable_of_hasCompactSupport hGc) hshape
    (fun w=>SinhResidualPhase.shape_pos (r*w)) hη hc heta
    (mul_pos (div_pos hx hU) (ratio_pos (expPoint_pos z))) (-2*Real.pi*σ*U)
  unfold raw
  change _*(∫w : ℝ,phaseProfile η (-2*Real.pi*σ*U)
    (((x/U)*ratio (expPoint z))*SinhResidualPhase.shape (r*w))*G w)=_
  rw [he,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  have hd : (∫w : ℝ,character (SinhResidualPhase.shape (r*w)) y*G w)=
      SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z := by
    unfold SinhShellTransverseDensity.density
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only [G]
    rw [AdmissibleShortSinhMellin.carrier_factor]
    unfold character
    rw [mul_comm I]
    ring
  rw [hd]
  ring

end DirichletWeylBound.SinhShellResidualSeparation
