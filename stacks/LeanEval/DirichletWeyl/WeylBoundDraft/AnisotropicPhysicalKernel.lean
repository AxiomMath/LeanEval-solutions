module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicFullShear
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicAllYIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortMellinSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPhysicalKernel
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin PhaseIntegralShear

/-- Exact kernel after the physical spectral shear; the original x/U character and
shifted physical Mellin factor remain in the complex integrand. -/
def kernel (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ) (t : Space) (y : ℝ) : ℂ :=
  ShortMellinSeparation.character r y*F (verticalLine ρ t) y*MellinScaling.factor L (shift ρ t y)

/-- Literal physical spectrum before the shear, with its full extra-frequency synthesis. -/
def spectrum (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ) (t : Space) : ℂ :=
  MellinScaling.factor L (verticalLine ρ t)*∫y : ℝ,
    ShortMellinSeparation.character r y*F (CubicPhaseMellin.shift (verticalLine ρ t) (-y)) y

lemma norm_kernel (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude) (ρ : Fin 4 → ℝ)
    (r : ℝ) (t : Space) (y : ℝ) :
    ‖kernel L F ρ r t y‖=‖F (verticalLine ρ t) y‖*(∏i,L i^(ρ i)) := by
  simp only [kernel,norm_mul,ShortMellinSeparation.norm_character,one_mul,shift,
    PhaseSeparatedDual.shift_verticalLine,MellinScaling.norm_factor L hL]

lemma continuous_kernel (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ)
    (hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2)) :
    Continuous (fun p : Space×ℝ=>kernel L F ρ r p.1 p.2) := by
  have hc : Continuous (fun p : Space×ℝ=>ShortMellinSeparation.character r p.2) := by
    unfold ShortMellinSeparation.character;fun_prop
  have hm : Continuous (fun p : Space×ℝ=>MellinScaling.factor L (shift ρ p.1 p.2)) := by
    unfold MellinScaling.factor shift CubicPhaseMellin.shift verticalLine
    fun_prop
  exact (hc.mul hF).mul hm

lemma spectrum_eq (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ) (t : Space) :
    AnisotropicFullShear.spectrum (kernel L F ρ r) 1 t=spectrum L F ρ r t := by
  have hs (y : ℝ) : shift ρ (translate t (-y)) y=verticalLine ρ t := by
    rw [shift,PhaseSeparatedDual.shift_verticalLine,translate_translate]
    simp
  simp only [AnisotropicFullShear.spectrum,ofReal_one,inv_one,one_mul,spectrum]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [kernel,hs,PhaseSeparatedDual.shift_verticalLine]
  ring

/-- Full-y physical kernel bound with exact dilation powers; the oscillatory character
is retained and contributes norm one. -/
theorem exists_integral_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1) :
    ∃C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (ρ : Fin 4 → ℝ),(∀i,a≤ρ i) → ∀L : Fin 4 → ℝ,(∀i,0<L i) →
      ∀F : Amplitude,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2) →
      ∀g : Space → ℝ,(∀t,0≤g t) → ∀B W r : ℝ,1≤W →
      Integrable (fun t : Space=>(1+‖t‖)^2*g t) → (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,‖F (verticalLine ρ t) y‖≤g t/(1+|y|/W)^4) →
      Integrable (fun p : Space×ℝ=>kernel L F ρ r p.1 p.2*SignedHDual.nonprincipal χ w (shift ρ p.1 p.2)) ∧
      (∫p : Space×ℝ,‖kernel L F ρ r p.1 p.2*SignedHDual.nonprincipal χ w (shift ρ p.1 p.2)‖)≤
        C*B*(∏i,L i^(ρ i))*(q:ℝ)^(3/2+ε)*W^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := AnisotropicAllYIntegral.exists_bound hA hprime a ε ha hε hε1
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ w ρ hρ L hL F hF g hg B W r hW hgi hgB hfg
  let D : ℝ := ∏i,L i^(ρ i)
  have hD : 0≤D := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)
  have hgi' : Integrable (fun t : Space=>(1+‖t‖)^2*(g t*D)) := by
    simpa only [mul_assoc] using hgi.mul_const D
  have hB : (∫t : Space,(1+‖t‖)^2*(g t*D))≤B*D := by
    simpa only [←mul_assoc,integral_mul_const] using mul_le_mul_of_nonneg_right hgB hD
  obtain ⟨hi,hm⟩ := hb q hq χ hχ w ρ hρ (fun p=>kernel L F ρ r p.1 p.2)
    (continuous_kernel L F ρ r hF) (fun t=>g t*D) (fun t=>mul_nonneg (hg t) hD)
    (B*D) W hW hgi' hB (by
      intro t y
      rw [norm_kernel L hL]
      exact (mul_le_mul_of_nonneg_right (hfg t y) hD).trans_eq (by ring))
  exact ⟨hi,hm.trans_eq (by dsimp [D];ring)⟩

end DirichletWeylBound.AnisotropicPhysicalKernel
