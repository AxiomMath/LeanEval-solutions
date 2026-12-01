module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistLevelMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistUnitSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussTwistLevel
open Complex UpperHalfPlane KloostermanCosets EffectiveNebentypus HyperbolicQuotient
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ)
  (hF : ∀g : effectiveGamma0 q,∀z,F (g•z)=character χ g*F z)
include hF

omit [NeZero q] in
lemma period_int (n : ℤ) (z : ℍ) : F ((n:ℝ)+ᵥz)=F z := by
  have h := GaussTwistUnitSum.gamma0 χ F hF (translationGamma0 q n) z
  rw [nebentypus_translation,one_mul] at h
  simpa only [translationGamma0,translation_eq_T_zpow,modular_T_zpow_smul] using h

lemma lift_translation (a : ℤ) (b : ZMod q) (hab : (a:ZMod q)=b) (z : ℍ) :
    F (((a:ℝ)/(q:ℝ))+ᵥz)=F (((b.val:ℝ)/(q:ℝ))+ᵥz) := by
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_iff q a b).mp hab
  have hq : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  have he : (a:ℝ)/(q:ℝ)=(l:ℝ)+(b.val:ℝ)/(q:ℝ) := by
    rw [hl]
    push_cast
    field_simp
    ring
  rw [he,add_vadd,period_int χ F hF]

lemma geometric (g : SL(2,ℤ)) (k : ℤ) (hC : g 1 0=(q:ℤ)^2*k)
    (a : ZMod q) (z : ℍ) :
    F (((a.val:ℝ)/(q:ℝ))+ᵥ(g•z))=
      (χ⁻¹ (g 1 1:ZMod q))^2*F ((((a*(g 1 1:ZMod q)^2).val:ℝ)/(q:ℝ))+ᵥz) := by
  have hg := GaussTwistUnitSum.gamma0 χ F hF
    ⟨GaussTwistLevelMatrix.correction q g k hC a.val,
      GaussTwistLevelMatrix.correction_mem q g k hC a.val⟩
    ((((a.val:ℤ)*(g 1 1)^2:ℤ):ℝ)/(q:ℝ)+ᵥz)
  rw [GaussTwistLevelMatrix.point,nebentypus_apply,GaussTwistLevelMatrix.correction_lower_right] at hg
  rw [lift_translation χ F hF ((a.val:ℤ)*(g 1 1)^2) (a*(g 1 1:ZMod q)^2)
    (by simp) z] at hg
  exact hg

lemma sum_invariant (g : Gamma0 (q*q)) (z : ℍ) : GaussTwist.sum χ F (g•z)=GaussTwist.sum χ F z := by
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd (g.val 1 0) (q*q)).mp (Gamma0_mem.mp g.property)
  obtain ⟨k,hk⟩ := hc
  have hC : g.val 1 0=(q:ℤ)^2*k := by simpa [pow_two] using hk
  let gq : Gamma0 q := ⟨g.val,Gamma0_mem.mpr (by rw [hC];push_cast;simp)⟩
  obtain ⟨d,hd⟩ := Gamma0Map_isUnit gq
  have hd' : (d:ZMod q)=(g.val 1 1:ZMod q) := hd
  rw [GaussTwistUnitSum.sum_units,GaussTwistUnitSum.sum_units]
  have hh : (∑a : (ZMod q)ˣ,χ⁻¹ (a:ZMod q)*F ((((a:ZMod q).val:ℝ)/(q:ℝ))+ᵥ(g•z)))=
      ∑a : (ZMod q)ˣ,χ⁻¹ ((a*d^2:(ZMod q)ˣ):ZMod q)*
        F (((((a*d^2:(ZMod q)ˣ):ZMod q).val:ℝ)/(q:ℝ))+ᵥz) := by
    apply Finset.sum_congr rfl
    intro a _
    change χ⁻¹ (a:ZMod q)*F (((((a:ZMod q).val:ℝ)/(q:ℝ)))+ᵥ(g.val•z))=_
    rw [geometric χ F hF g.val k hC]
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,hd',map_mul,map_pow,mul_assoc]
  rw [hh]
  simpa only [Equiv.coe_mulRight] using Equiv.sum_comp (Equiv.mulRight (d^2))
    (fun a : (ZMod q)ˣ => χ⁻¹ (a:ZMod q)*F ((((a:ZMod q).val:ℝ)/(q:ℝ))+ᵥz))

lemma invariant (g : Gamma0 (q*q)) (z : ℍ) : GaussTwist.apply χ F (g•z)=GaussTwist.apply χ F z := by
  simp only [GaussTwist.apply,sum_invariant χ F hF g z]

end DirichletWeylBound.GaussTwistLevel
