module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPrincipalAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalPrincipalIntegral
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- Finite-y left-line principal integral of the true physical amplitude, with V=1. -/
def left {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (c r Y : ℝ) : ℂ :=
  AnisotropicPrincipal.principal χ L (PhysicalPrincipalAmplitude.amplitude q L r F) (fun _=>1-c) 1 Y

lemma integral_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (c r Y : ℝ) :
    left χ L F c r Y=((2*Real.pi:ℝ)^4:ℂ)⁻¹*
      ∫p : Space×ℝ,AnisotropicPhysicalKernel.kernel L F (fun _=>1-c) r p.1 p.2*
        DualAllPrimes.principal χ (shift (fun _=>1-c) p.1 p.2) ∂AnisotropicHExchange.measure Y := by
  simp only [left,AnisotropicPrincipal.principal,ofReal_one,inv_one,one_mul,
    PhysicalPrincipalAmplitude.kernel_eq]

/-- A visible transverse mass majorant controls the exact physical left-line integral.
No prime-field hypothesis is required for this principal mean theorem. -/
theorem exists_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) (hε1 : ε≤1) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀L : Fin 4 → ℝ,(∀i,0<L i) → ∀F : Amplitude,
      Continuous (fun p : Space×ℝ=>F (verticalLine (fun _=>1-c) p.1) p.2) →
      ∀g : Space → ℝ,(∀t,0≤g t) → ∀B r Y : ℝ,1≤Y →
      Integrable (fun t : Space=>(1+‖t‖)^2*g t) → (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,y∈Icc (-Y) Y → ‖F (verticalLine (fun _=>1-c) t) y‖≤g t) →
      ‖left χ L F c r Y‖≤C*B*(∏i,L i^(1-c))*(q:ℝ)^(c+ε)*Y^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPrincipalIntegral.exists_bound c ε hc hc2 hε hε1
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F hF g hg B r Y hY hgi hgB hfg
  have h := hb q hq χ hχ L hL (PhysicalPrincipalAmplitude.amplitude q L r F)
    (PhysicalPrincipalAmplitude.continuous q L r F _ hF) g hg B 1 Y (by norm_num) hY hgi hgB
    (by intro t y hy;rw [PhysicalPrincipalAmplitude.norm_amplitude q L hL];exact hfg t y hy)
  simpa only [left,div_one] using h

end DirichletWeylBound.PhysicalPrincipalIntegral
