module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistFricke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussTwistParity
open Complex UpperHalfPlane EffectiveNebentypus HyperbolicQuotient
variable {q : ℕ} [NeZero q]

/-- Reflection reverses the real translation parameter on the actual upper half-plane. -/
lemma translate_reflect (r : ℝ) (z : ℍ) :
    r +ᵥ (UpperHalfPlane.J • z)=UpperHalfPlane.J • ((-r) +ᵥ z) := by
  apply UpperHalfPlane.ext
  simp [coe_vadd,coe_J_smul,add_comm]

variable (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ)
  (hF : ∀ (g : effectiveGamma0 q) z, F (g • z)=character χ g*F z)
  (c : ℂ) (hr : ∀ z, F (UpperHalfPlane.J • z)=c*F z)

include hF hr in
/-- The genuine finite sum has reflection parity chi(-1) times the original parity. -/
lemma sum_parity (z : ℍ) :
    GaussTwist.sum χ F (UpperHalfPlane.J • z)=(χ (-1)*c)*GaussTwist.sum χ F z := by
  unfold GaussTwist.sum
  rw [←Equiv.sum_comp (Equiv.neg (ZMod q))]
  change (∑ a : ZMod q, χ⁻¹ (-a)*F ((((-a).val:ℝ)/(q:ℝ)) +ᵥ (UpperHalfPlane.J • z)))=_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [translate_reflect,hr]
  have hn := GaussTwistUnitSum.negative_translate χ F hF (-a) z
  simp only [neg_neg,neg_div] at hn
  rw [←hn,←neg_one_mul a,map_mul,GaussTwistFricke.inverse_neg_one]
  ring

include hF hr in
lemma apply_parity (z : ℍ) :
    GaussTwist.apply χ F (UpperHalfPlane.J • z)=(χ (-1)*c)*GaussTwist.apply χ F z := by
  unfold GaussTwist.apply
  rw [sum_parity χ F hF c hr]
  ring

end DirichletWeylBound.GaussTwistParity
