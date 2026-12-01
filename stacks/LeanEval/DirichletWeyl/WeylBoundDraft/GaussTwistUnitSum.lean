module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumH

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussTwistUnitSum
open Complex UpperHalfPlane KloostermanCosets EffectiveNebentypus HyperbolicQuotient
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ)

lemma sum_units (z : ℍ) : GaussTwist.sum χ F z=
    ∑ d : (ZMod q)ˣ, χ⁻¹ (d:ZMod q)*F (((d:ZMod q).val:ℝ)/(q:ℝ) +ᵥ z) := by
  symm
  unfold GaussTwist.sum
  apply CompleteCharacterSumH.sum_units_eq_sum (fun a : ZMod q => χ⁻¹ a*F (((a.val:ℝ)/(q:ℝ)) +ᵥ z))
  intro a ha
  rw [MulChar.map_nonunit _ ha,zero_mul]

variable (hF : ∀ (g : effectiveGamma0 q) z, F (g • z)=character χ g*F z)

include hF in
omit [NeZero q] in
lemma gamma0 (g : CongruenceSubgroup.Gamma0 q) (z : ℍ) :
    F (g.val • z)=nebentypus χ g*F z := by
  change F (g • z)=_
  rw [←gamma0Projection_smul,hF,character_projection]

include hF in
omit [NeZero q] in
lemma period_one (z : ℍ) : F ((1:ℝ) +ᵥ z)=F z := by
  have h := gamma0 χ F hF (translationGamma0 q 1) z
  rw [nebentypus_translation,one_mul] at h
  simpa only [translationGamma0,translation_eq_T_zpow,modular_T_zpow_smul,Int.cast_one] using h

include hF in
/-- Canonical representatives of a negative residue differ from the negative real shift by one period.
This includes the zero residue and hence the modulus-one case. -/
lemma negative_translate (a : ZMod q) (z : ℍ) :
    F ((((-a).val:ℝ)/(q:ℝ)) +ᵥ z)=F ((-(a.val:ℝ)/(q:ℝ)) +ᵥ z) := by
  by_cases ha : a=0
  · subst a; simp
  · rw [ZMod.neg_val,ite_eq_right ha,Nat.cast_sub (ZMod.val_lt a).le]
    have hq : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
    have he : ((q:ℝ)-(a.val:ℝ))/(q:ℝ)=1+(-(a.val:ℝ)/(q:ℝ)) := by field_simp; ring
    rw [he,add_vadd,period_one χ F hF]

end DirichletWeylBound.GaussTwistUnitSum
