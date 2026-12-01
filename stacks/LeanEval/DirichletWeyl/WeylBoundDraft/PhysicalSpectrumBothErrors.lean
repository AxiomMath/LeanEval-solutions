module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicBothSpectrumErrors
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSpectrumFourthMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PhysicalSpectrumBothErrors
open Complex Real MeasureTheory ProductMellin

/-- Actual physical-normalization consumer: original scalar amplitude, every coordinate scale,
and both principal/nonprincipal spectral errors are retained exactly. -/
theorem exists_bound {B : ℝ} (hB : 2≤B) (hprime : PrimeFieldCharacterSumBound B)
    (c : ℝ) (hc : 0<c) : ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀w : (ZMod q)ˣ,∀σ : Fin 4 → ℝ,
    (∀i,1+c≤σ i) → ∀L : Fin 4 → ℝ,(∀i,0<L i) → ∀A : ℂ,∀R : Space 4 → ℂ,
    Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R t‖) →
    ‖AnisotropicPrincipalProfile.error χ (MellinSpectrumFourthMass.scaled L A σ R) σ‖+
      ‖AnisotropicProfileError.error χ w (MellinSpectrumFourthMass.scaled L A σ R) σ‖≤
      C*(q:ℝ)^6*((∏i,L i^σ i)*‖A‖)*(∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖) := by
  obtain ⟨C,hC,hb⟩ := AnisotropicBothSpectrumErrors.exists_bound hB hprime c hc
  refine ⟨C,hC,?_⟩
  intro q iq hq χ hχ w σ hσ L hL A R hi
  have h := hb q hq χ hχ w σ hσ (MellinSpectrumFourthMass.scaled L A σ R)
    (MellinSpectrumFourthMass.integrable L hL A σ R hi)
  rw [MellinSpectrumFourthMass.mass_eq L hL] at h
  exact h.trans_eq (by ring)

end DirichletWeylBound.PhysicalSpectrumBothErrors
