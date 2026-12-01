module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSlopeBounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SelectedCarrierCoreParameters

def inner (β : ℝ) : ℝ := 1/(1+64*Real.pi+2*CarrierSlopeBounds.upper β)
def outer (α : ℝ) : ℝ := 1+4/CarrierSlopeBounds.lower α

/-- One fixed physical core works simultaneously for the true selected-radius
cap, the lower and upper nonstationary regions, and the main F cutoff. -/
theorem geometry {α β : ℝ} (hα : 0<α) (hβ : 0<β) :
    0 < inner β ∧ 64*Real.pi*inner β≤1 ∧
    2*CarrierSlopeBounds.upper β*inner β≤1 ∧
    1≤outer α ∧ 4≤CarrierSlopeBounds.lower α*outer α ∧ inner β≤outer α := by
  have hl := CarrierSlopeBounds.lower_pos hα
  have hu := CarrierSlopeBounds.upper_pos hβ
  have hd : 0<1+64*Real.pi+2*CarrierSlopeBounds.upper β := by positivity
  have hi : inner β≤1 := by
    unfold inner
    apply (div_le_one hd).mpr
    linarith [Real.pi_pos]
  have ho : 1≤outer α := by
    unfold outer
    have : 0≤4/CarrierSlopeBounds.lower α := by positivity
    linarith
  refine ⟨by unfold inner;positivity,?_,?_,ho,?_,hi.trans ho⟩
  · unfold inner
    rw [←mul_div_assoc,mul_one]
    apply (div_le_one hd).mpr
    linarith
  · unfold inner
    rw [←mul_div_assoc,mul_one]
    apply (div_le_one hd).mpr
    linarith [Real.pi_pos]
  · unfold outer
    have he : CarrierSlopeBounds.lower α*(1+4/CarrierSlopeBounds.lower α)=
        CarrierSlopeBounds.lower α+4 := by field_simp
    rw [he]
    linarith

end DirichletWeylBound.SelectedCarrierCoreParameters
