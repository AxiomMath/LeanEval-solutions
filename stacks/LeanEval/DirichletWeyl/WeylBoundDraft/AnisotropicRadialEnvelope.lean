module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinWeightedL1

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicRadialEnvelope
open Complex Real Set MeasureTheory ProductMellin

/-- A fixed ninth-order radial envelope for the actual four-dimensional transverse space. -/
def envelope (B : ℝ) (t : Space 4) : ℝ := B/(1+‖t‖)^9

lemma nonneg {B : ℝ} (hB : 0≤B) (t : Space 4) : 0≤envelope B t := by
  unfold envelope;positivity

lemma tail_bound {B W : ℝ} {F : (Space 4) → ℝ → ℂ}
    (hb : ∀t y,(1+‖t‖)^9*‖F t y‖≤B/(1+|y|/W)^4) (t : Space 4) (y : ℝ) :
    ‖F t y‖≤envelope B t/(1+|y|/W)^4 := by
  calc
    _ ≤ (B/(1+|y|/W)^4)/(1+‖t‖)^9 :=
      (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hb t y)
    _ = _ := by unfold envelope;ring

lemma exists_mass : ∃C : ℝ,0<C ∧ ∀B : ℝ,0≤B →
    Integrable (fun t : Space 4=>(1+‖t‖)^2*envelope B t) ∧
    (∫t : Space 4,(1+‖t‖)^2*envelope B t)≤C*B := by
  let v : Space 4 → ℝ := fun t=>(1+‖t‖)^(-7:ℝ)
  have hv : Integrable v := integrable_one_add_norm (by norm_num : (Module.finrank ℝ (Space 4):ℝ)<7)
  have hn : 0≤∫t : Space 4,v t := integral_nonneg (fun t=>by dsimp [v];positivity)
  refine ⟨1+∫t : Space 4,v t,by positivity,?_⟩
  intro B hB
  have he (t : Space 4) : (1+‖t‖)^2*envelope B t=B*v t := by
    dsimp [envelope,v]
    rw [show (-7:ℝ)=-(7:ℕ) by norm_num,Real.rpow_neg_natCast,zpow_neg,zpow_natCast]
    field_simp
  simp_rw [he]
  refine ⟨hv.const_mul B,?_⟩
  rw [integral_const_mul]
  nlinarith

end DirichletWeylBound.AnisotropicRadialEnvelope
