module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareKLSeed
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCompactIsometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLSynthesisSeed
open Complex MeasureTheory Set PoincareKLSeed

/-- The actual original vertical seed synthesized from a compact KL spectral packet. -/
def seed (h : ℝ → ℂ) : ℝ → ℂ := PoincareKLSeed.seed (2*Real.pi) (KLCompactIsometry.synthesis h)

/-- Exact original vertical energy, including the true spectral factor2/pi². -/
theorem isometry {a b : ℝ} (ha : 0<a) {h : ℝ → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hs : Function.support h⊆Icc a b) :
    IntegrableOn (fun y:ℝ => ‖seed h y‖^2/y^2) (Ioi 0) ∧
    (∫y:ℝ in Ioi 0,‖seed h y‖^2/y^2)=
      (2/Real.pi^2)*(∫t:ℝ in Ioi 0,‖h t‖^2*t*Real.sinh (Real.pi*t)) := by
  obtain ⟨hi,he⟩ := KLCompactIsometry.isometry ha hh hc hs
  have hp : (0:ℝ)<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact ⟨integrable_energy hp _ hi,(energy_eq hp _).trans he⟩

/-- The forward relation is exact; recovering h still requires the adjoint/inversion theorem. -/
theorem transform_eq (h : ℝ → ℂ) (t : ℝ) :
    OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (seed h)=
      forward (KLCompactIsometry.synthesis h) t :=
  PoincareKLSeed.transform_eq _ _

end DirichletWeylBound.OriginalKLSynthesisSeed
