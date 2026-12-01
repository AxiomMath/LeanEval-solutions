module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPhysicalKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicProfileError

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPhysicalDual
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- The actual nonprincipal error functional of the untruncated physical spectrum. -/
def dual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ) : ℂ :=
  AnisotropicProfileError.error χ w (AnisotropicPhysicalKernel.spectrum L F ρ r) ρ

/-- Genuine full-measure Fubini and shear identify the original nonprincipal functional. -/
lemma integral_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ) (r : ℝ)
    (hi : Integrable (fun p : Space×ℝ=>AnisotropicPhysicalKernel.kernel L F ρ r p.1 p.2*
      SignedHDual.nonprincipal χ w (shift ρ p.1 p.2))) :
    Integrable (fun t : Space=>AnisotropicPhysicalKernel.spectrum L F ρ r t*
      SignedHDual.nonprincipal χ w (verticalLine ρ t)) ∧
    dual χ w L F ρ r=((2*Real.pi:ℝ)^4:ℂ)⁻¹*
      ∫p : Space×ℝ,AnisotropicPhysicalKernel.kernel L F ρ r p.1 p.2*
        SignedHDual.nonprincipal χ w (shift ρ p.1 p.2) := by
  have hs (t : Space) (y : ℝ) : verticalLine ρ (PhaseIntegralShear.translate t y)=shift ρ t y :=
    (PhaseSeparatedDual.shift_verticalLine ρ t y).symm
  have hi' := hi
  simp only [←hs] at hi'
  have hiS := AnisotropicFullShear.integrable_spectrum (AnisotropicPhysicalKernel.kernel L F ρ r)
    (fun t=>SignedHDual.nonprincipal χ w (verticalLine ρ t)) 1 hi'
  have he := AnisotropicFullShear.integral_spectrum (AnisotropicPhysicalKernel.kernel L F ρ r)
    (fun t=>SignedHDual.nonprincipal χ w (verticalLine ρ t)) 1 hi'
  simp only [AnisotropicPhysicalKernel.spectrum_eq,ofReal_one,inv_one,one_mul,hs] at hiS he
  refine ⟨hiS,?_⟩
  simp only [dual,AnisotropicProfileError.error,he]

/-- The original physical functional has the nonprincipal q^(3/2+ε) mean bound,
with its exact dilation powers and an untruncated scalar-frequency integral. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1) :
    ∃C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (ρ : Fin 4 → ℝ),(∀i,a≤ρ i) → ∀L : Fin 4 → ℝ,(∀i,0<L i) →
      ∀F : Amplitude,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2) →
      ∀g : Space → ℝ,(∀t,0≤g t) → ∀B W r : ℝ,1≤W →
      Integrable (fun t : Space=>(1+‖t‖)^2*g t) → (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,‖F (verticalLine ρ t) y‖≤g t/(1+|y|/W)^4) →
      Integrable (fun p : Space×ℝ=>AnisotropicPhysicalKernel.kernel L F ρ r p.1 p.2*
        SignedHDual.nonprincipal χ w (shift ρ p.1 p.2)) ∧
      Integrable (fun t : Space=>AnisotropicPhysicalKernel.spectrum L F ρ r t*
        SignedHDual.nonprincipal χ w (verticalLine ρ t)) ∧
      ‖dual χ w L F ρ r‖≤C*B*(∏i,L i^(ρ i))*(q:ℝ)^(3/2+ε)*W^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPhysicalKernel.exists_integral_bound hA hprime a ε ha hε hε1
  refine ⟨C/(2*Real.pi)^4,by positivity,?_⟩
  intro q _ hq χ hχ w ρ hρ L hL F hF g hg B W r hW hgi hgB hfg
  obtain ⟨hi,hm⟩ := hb q hq χ hχ w ρ hρ L hL F hF g hg B W r hW hgi hgB hfg
  obtain ⟨hiS,he⟩ := integral_eq χ w L F ρ r hi
  refine ⟨hi,hiS,?_⟩
  rw [he,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hm)
    (by positivity : (0:ℝ)≤((2*Real.pi)^4)⁻¹)).trans_eq (by ring)

end DirichletWeylBound.AnisotropicPhysicalDual
