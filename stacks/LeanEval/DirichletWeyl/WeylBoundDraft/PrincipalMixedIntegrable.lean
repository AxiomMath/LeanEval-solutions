module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalWeightRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalErrorData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalMixedIntegrable
open ProductMellin AnisotropicHMellin AnisotropicPrincipalCoordinate

/-- Every actual mixed endpoint line stays away from all four principal poles. -/
lemma continuous_principal {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {c : ℝ} (hc : 0<c) (hc2 : c<1/2)
    (ρ : Fin 4→ℝ) (hρ : ∀i,ρ i=1-c ∨ ρ i=1+c) :
    Continuous (fun p : Space×ℝ=>DualAllPrimes.principal χ (shift ρ p.1 p.2)) := by
  have hv : Continuous (fun p : Space×ℝ=>shift ρ p.1 p.2) := by
    simp only [shift_slice,DualLProduct.verticalSlice]
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  apply (DualAllPrimes.differentiableAt_principal hq χ hχ _ ?_ ?_).continuousAt.comp hv.continuousAt
  · intro i
    rw [shift_re]
    rcases hρ i with h|h <;> rw [h] <;> linarith
  · intro i he
    have h := congrArg Complex.re he
    simp only [shift_re,one_re] at h
    rcases hρ i with h'|h' <;> rw [h'] at h <;> linarith

lemma integrable {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {c : ℝ} (hc : 0<c) (hc2 : c<1/2)
    (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (ρ : Fin 4→ℝ) (hρ : ∀i,ρ i=1-c ∨ ρ i=1+c)
    (hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2)) (y : ℝ)
    (hi : Integrable (fun t : Space=>AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ t) y)) :
    Integrable (integrand χ L F y ρ) := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPrincipalEnvelope.exists_integrand_bound c 1 hc hc2 (by norm_num)
  have hm := ((AnisotropicDualIntegral.continuous_kernel q L F ρ hF).mul
    (continuous_principal hq χ hχ hc hc2 ρ hρ)).comp (continuous_id.prodMk (continuous_const (y:=y)))
  exact (hi.const_mul (C*(q:ℝ)^(c+1)/c^4)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t=>hb q hq χ hχ L hL F ρ hρ t y))

end DirichletWeylBound.PrincipalMixedIntegrable
