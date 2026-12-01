module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalMixedIntegrable
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalSmallStripMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalMixedJointIntegrable
open ProductMellin AnisotropicHMellin AnisotropicPrincipalCoordinate

/-- The full mixed principal kernel is jointly integrable on every finite scalar strip,
from actual degree-thirteen radial decay. -/
lemma integrable {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {c : ℝ} (hc : 0<c) (hc2 : c<1/2)
    (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (ρ : Fin 4→ℝ) (hρ : ∀i,ρ i=1-c ∨ ρ i=1+c)
    (hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (B Y : ℝ) (hB : 0≤B) (hY : 0≤Y)
    (hb : ∀t : Space,∀y : ℝ,(1+‖t‖)^13*‖F (verticalLine ρ t) y‖≤B) :
    Integrable (fun p : Space×ℝ=>integrand χ L F p.2 ρ p.1) (AnisotropicHExchange.measure Y) := by
  obtain ⟨Cv,hCv,hv⟩ := RapidVerticalPolynomialMass.exists_bound ρ 8
  have hw := (VerticalSmallStripMass.bound ρ 8 (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2) hF
    hY (mul_nonneg hCv.le hB) (by
      intro y _
      exact hv _ ((hF.comp (continuous_id.prodMk (continuous_const (y:=y)))).aestronglyMeasurable) B hB (fun t=>hb t y))).1
  have hi : Integrable (fun p : Space×ℝ=>AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ p.1) p.2)
      (AnisotropicHExchange.measure Y) := by
    change Integrable _ (volume.prod (volume.restrict (Icc (-Y) Y)))
    have h := hw.const_mul (∏i,L i^(ρ i))
    convert h using 1
    funext p
    simp only [AnisotropicPrincipalEnvelope.weight,verticalLine,Complex.add_re,
      Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    ring
  obtain ⟨C,hC,he⟩ := AnisotropicPrincipalEnvelope.exists_integrand_bound c 1 hc hc2 (by norm_num)
  have hm := (AnisotropicDualIntegral.continuous_kernel q L F ρ hF).mul
    (PrincipalMixedIntegrable.continuous_principal hq χ hχ hc hc2 ρ hρ)
  exact (hi.const_mul (C*(q:ℝ)^(c+1)/c^4)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p=>he q hq χ hχ L hL F ρ hρ p.1 p.2))

end DirichletWeylBound.PrincipalMixedJointIntegrable
