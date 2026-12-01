module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicDualBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicShear

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicProfileConsumer
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- An exact spectrum representation of the actual profile suffices; this is a transform
identity premise, not a bound on the resulting arithmetic sum. -/
theorem profile_eq_dual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (P : Space → ℂ) (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ) (V U : ℝ)
    (hrep : ∀t,verticalSpectrum P σ t=AnisotropicShear.spectrum (kernel q L F σ) V U t)
    (hi : Integrable (fun p : Space×ℝ => kernel q L F σ p.1 p.2*
      SignedHDual.nonprincipal χ w (shift σ p.1 p.2)) (AnisotropicHExchange.measure U)) :
    ((2*π:ℝ)^4:ℂ)⁻¹*(∫t : Space,verticalSpectrum P σ t*
      SignedHDual.nonprincipal χ w (verticalLine σ t))=AnisotropicDualIntegral.dual χ w L F σ V U := by
  have hs (t : Space) (y : ℝ) : verticalLine σ (PhaseIntegralShear.translate t y)=shift σ t y :=
    (PhaseSeparatedDual.shift_verticalLine σ t y).symm
  have h := AnisotropicShear.integral_spectrum (kernel q L F σ)
    (fun t => SignedHDual.nonprincipal χ w (verticalLine σ t)) V U (by simpa only [hs] using hi)
  simp_rw [←hrep,hs] at h
  rw [h,AnisotropicDualIntegral.dual]
  ring

/-- A quantitative bound for the actual left-line profile integral, with its dyadic,
conductor and U/V factors separated and all transform obligations explicit. -/
theorem exists_profile_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (σ : Fin 4 → ℝ),(∀i,a≤σ i) → ∀ (P : Space → ℂ) (L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀ (F : Amplitude),Continuous (fun p : Space×ℝ => F (verticalLine σ p.1) p.2) →
      ∀ (g : Space → ℝ),(∀t,0≤g t) → ∀ (B V U : ℝ),0<V → 1≤U →
      Integrable (fun t : Space => (1+‖t‖)^2*g t) →
      (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine σ t) y‖≤g t) →
      (∀t,verticalSpectrum P σ t=AnisotropicShear.spectrum (kernel q L F σ) V U t) →
      ‖((2*π:ℝ)^4:ℂ)⁻¹*(∫t : Space,verticalSpectrum P σ t*
        SignedHDual.nonprincipal χ w (verticalLine σ t))‖≤
          C*B*(∏i,L i^(σ i))*(q:ℝ)^(3/2+ε)*U^(1+ε)/V := by
  obtain ⟨C,hC,hb⟩ := AnisotropicDualBound.exists_bound hA hprime a ε ha hε hε1
  obtain ⟨D,hD,hi⟩ := AnisotropicDualIntegral.exists_integral_bound hA hprime a ε ha hε hε1
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ w σ hσ P L hL F hF g hg B V U hV hU hgi hgB hfg hrep
  rw [profile_eq_dual χ w P L F σ V U hrep (hi q hq χ hχ w σ hσ L hL F hF g hg B U hU hgi hgB hfg).1]
  exact hb q hq χ hχ w σ hσ L hL F hF g hg B V U hV hU hgi hgB hfg

end DirichletWeylBound.AnisotropicProfileConsumer
