module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSpectrumRestriction
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalRight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalPrincipalTruncation
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- The full physical principal kernel is absolutely integrable on the right line,
from the actual unweighted joint amplitude mass. -/
lemma integrable_kernel {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (F : Amplitude) (r c : ℝ) (hc : 0<c)
    (hF : Continuous (fun p : Space×ℝ=>F (verticalLine (fun _=>1+c) p.1) p.2))
    (hi : Integrable (fun p : Space×ℝ=>‖F (verticalLine (fun _=>1+c) p.1) p.2‖)) :
    Integrable (fun p : Space×ℝ=>kernel q L (PhysicalPrincipalAmplitude.amplitude q L r F)
      (fun _=>1+c) p.1 p.2*DualAllPrimes.principal χ (shift (fun _=>1+c) p.1 p.2)) := by
  obtain ⟨D,hD,hd⟩ := DualAllPrimes.exists_principal_bound (1+c) 1 (by linarith) (by norm_num)
  have hcont := (AnisotropicPhysicalKernel.continuous_kernel L F (fun _=>1+c) r hF).mul
    (AnisotropicPrincipalRight.continuous_joint hq χ hχ hc)
  simp only [PhysicalPrincipalAmplitude.kernel_eq]
  apply (hi.mul_const ((∏i,L i^(1+c))*(D*(q:ℝ)^1))).mono' hcont.aestronglyMeasurable
  filter_upwards [] with p
  simp only [Pi.mul_apply] 
  rw [norm_mul,AnisotropicPhysicalKernel.norm_kernel L hL]
  have hh := hd q hq χ hχ (shift (fun _=>1+c) p.1 p.2) (fun i=>by rw [shift_re])
  rw [Real.rpow_one] at hh
  exact (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)))).trans_eq (by simp only [pow_one];ring)

/-- Exact principal splitting into the finite-y physical integral and its true
complementary spectrum, with V=1 and the original inverse-Mellin normalization. -/
theorem split {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (F : Amplitude) (r c Y : ℝ) (hc : 0<c)
    (hF : Continuous (fun p : Space×ℝ=>F (verticalLine (fun _=>1+c) p.1) p.2))
    (hi : Integrable (fun p : Space×ℝ=>‖F (verticalLine (fun _=>1+c) p.1) p.2‖))
    (hslice : ∀t : Space,Integrable (fun y : ℝ=>ShortMellinSeparation.character r y*
      F (CubicPhaseMellin.shift (verticalLine (fun _=>1+c) t) (-y)) y)) :
    AnisotropicPrincipalProfile.error χ (AnisotropicPhysicalKernel.spectrum L F (fun _=>1+c) r) (fun _=>1+c)=
      AnisotropicPrincipal.principal χ L (PhysicalPrincipalAmplitude.amplitude q L r F) (fun _=>1+c) 1 Y+
      AnisotropicPrincipalProfile.error χ (PhysicalSpectrumRestriction.spectrum L F (fun _=>1+c) r (Icc (-Y) Y)ᶜ) (fun _=>1+c) := by
  let K := kernel q L (PhysicalPrincipalAmplitude.amplitude q L r F) (fun _=>1+c)
  let H : Space → ℂ := fun t=>DualAllPrimes.principal χ (verticalLine (fun _=>1+c) t)
  have hs (t : Space) (y : ℝ) : verticalLine (fun _=>1+c) (PhaseIntegralShear.translate t y)=shift (fun _=>1+c) t y :=
    (PhaseSeparatedDual.shift_verticalLine _ t y).symm
  have hK : Integrable (fun p : Space×ℝ=>K p.1 p.2*H (PhaseIntegralShear.translate p.1 p.2)) := by
    simpa only [K,H,hs] using integrable_kernel hq χ hχ L hL F r c hc hF hi
  have hKU : Integrable (fun p : Space×ℝ=>K p.1 p.2*H (PhaseIntegralShear.translate p.1 p.2))
      (AnisotropicHExchange.measure Y) :=
    hK.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hKeq : K=AnisotropicPhysicalKernel.kernel L F (fun _=>1+c) r :=
    funext (fun t=>funext (fun y=>PhysicalPrincipalAmplitude.kernel_eq q L r F _ t y))
  have hf := AnisotropicFullShear.integrable_spectrum K H 1 hK
  have hfull : Integrable (fun t : Space=>AnisotropicPhysicalKernel.spectrum L F (fun _=>1+c) r t*H t) := by
    simpa only [hKeq,AnisotropicPhysicalKernel.spectrum_eq] using hf
  have hfinite := AnisotropicShear.integrable_spectrum K H 1 Y hKU
  have hrep (t : Space) : AnisotropicPhysicalKernel.spectrum L F (fun _=>1+c) r t=
      AnisotropicShear.spectrum K 1 Y t+PhysicalSpectrumRestriction.spectrum L F (fun _=>1+c) r (Icc (-Y) Y)ᶜ t := by
    rw [PhysicalSpectrumRestriction.split L F _ r _ measurableSet_Icc t (hslice t),PhysicalSpectrumRestriction.finite_eq q]
  have htail : Integrable (fun t : Space=>PhysicalSpectrumRestriction.spectrum L F (fun _=>1+c) r (Icc (-Y) Y)ᶜ t*H t) := by
    convert hfull.sub hfinite using 1
    funext t
    simp only [Pi.sub_apply,hrep,add_mul,add_sub_cancel_left]
  have he := AnisotropicShear.integral_spectrum K H 1 Y hKU
  simp only [ofReal_one,inv_one,one_mul,H,hs] at he
  unfold AnisotropicPrincipalProfile.error
  simp_rw [hrep,add_mul]
  rw [integral_add hfinite htail,he]
  simp only [AnisotropicPrincipal.principal,ofReal_one,inv_one,one_mul]
  dsimp only [K]
  ring

end DirichletWeylBound.PhysicalPrincipalTruncation
