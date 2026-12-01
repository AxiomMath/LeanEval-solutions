module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistUnitSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussTwistFricke
open Complex UpperHalfPlane KloostermanCosets EffectiveNebentypus HyperbolicQuotient
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ)
  (hF : ∀ (g : effectiveGamma0 q) z, F (g • z)=character χ g*F z)

include hF in
/-- Actual Gamma0 covariance on the explicit integral Bruhat representative. -/
lemma geometric (d : (ZMod q)ˣ) (z : ℍ) :
    F ((((d⁻¹: (ZMod q)ˣ):ZMod q).val:ℝ)/(q:ℝ) +ᵥ (FrickeMatrix.W (q*q) • z))=
      (χ⁻¹ (d:ZMod q))^2*F ((-((d:ZMod q).val:ℝ)/(q:ℝ)) +ᵥ z) := by
  have h := GaussTwistUnitSum.gamma0 χ F hF (representative (dvd_refl q) d)
    ((-(lowerRight d:ℝ)/(q:ℝ)) +ᵥ z)
  change F (representativeSL d • _)=_ at h
  rw [GaussTwistMatrix.representative_point,nebentypus_apply] at h
  change F (((upperLeft d:ℝ)/(q:ℝ)) +ᵥ (FrickeMatrix.W (q*q) • z))=
    (χ⁻¹ (lowerRight d:ZMod q))^2*F ((-(lowerRight d:ℝ)/(q:ℝ)) +ᵥ z) at h
  rw [lowerRight_cast] at h
  simpa only [upperLeft,lowerRight,Int.cast_natCast] using h

include hF in
lemma summand (d : (ZMod q)ˣ) (z : ℍ) :
    χ⁻¹ ((d⁻¹: (ZMod q)ˣ):ZMod q)*
      F ((((d⁻¹: (ZMod q)ˣ):ZMod q).val:ℝ)/(q:ℝ) +ᵥ (FrickeMatrix.W (q*q) • z))=
      χ⁻¹ (d:ZMod q)*F ((-((d:ZMod q).val:ℝ)/(q:ℝ)) +ᵥ z) := by
  rw [geometric χ F hF]
  have hm : χ⁻¹ ((d⁻¹: (ZMod q)ˣ):ZMod q)*χ⁻¹ (d:ZMod q)=1 := by
    rw [←map_mul,Units.inv_mul,map_one]
  calc
    _=(χ⁻¹ ((d⁻¹: (ZMod q)ˣ):ZMod q)*χ⁻¹ (d:ZMod q))*
      (χ⁻¹ (d:ZMod q)*F ((-((d:ZMod q).val:ℝ)/(q:ℝ)) +ᵥ z)) := by ring
    _=_ := by rw [hm,one_mul]

omit [NeZero q] in
lemma inverse_neg_one : χ⁻¹ (-1)=χ (-1) := by
  rw [MulChar.inv_apply_eq_inv']
  apply inv_eq_of_mul_eq_one_left
  rw [←map_mul]
  norm_num

include hF in
/-- Direct finite-sum Fricke identity, including modulus one and without a Fricke-eigenform premise. -/
theorem sum_fricke (z : ℍ) :
    GaussTwist.sum χ F (FrickeMatrix.W (q*q) • z)=χ (-1)*GaussTwist.sum χ F z := by
  rw [GaussTwistUnitSum.sum_units χ F]
  rw [←Equiv.sum_comp (Equiv.inv (ZMod q)ˣ)]
  change (∑ d : (ZMod q)ˣ, χ⁻¹ ((d⁻¹: (ZMod q)ˣ):ZMod q)*
    F ((((d⁻¹: (ZMod q)ˣ):ZMod q).val:ℝ)/(q:ℝ) +ᵥ (FrickeMatrix.W (q*q) • z)))=_
  calc
    _=∑ d : (ZMod q)ˣ, χ⁻¹ (d:ZMod q)*F ((-((d:ZMod q).val:ℝ)/(q:ℝ)) +ᵥ z) := by
      apply Finset.sum_congr rfl
      intro d _
      exact summand χ F hF d z
    _=∑ d : (ZMod q)ˣ, χ⁻¹ ((-d: (ZMod q)ˣ):ZMod q)*
        F ((-(((-d: (ZMod q)ˣ):ZMod q).val:ℝ)/(q:ℝ)) +ᵥ z) :=
      (Equiv.sum_comp (Equiv.neg (ZMod q)ˣ) _).symm
    _=∑ d : (ZMod q)ˣ, χ (-1)*(χ⁻¹ (d:ZMod q)*F ((((d:ZMod q).val:ℝ)/(q:ℝ)) +ᵥ z)) := by
      apply Finset.sum_congr rfl
      intro d _
      have hn := GaussTwistUnitSum.negative_translate χ F hF (-(d:ZMod q)) z
      simp only [neg_neg] at hn
      simp only [Units.val_neg]
      rw [←hn,←neg_one_mul (d:ZMod q),map_mul,inverse_neg_one]
      ring
    _=_ := by rw [←Finset.mul_sum,GaussTwistUnitSum.sum_units χ F]

include hF in
/-- The actual normalized finite Gauss twist inherits the direct conductor-q² Fricke identity. -/
theorem apply_fricke (z : ℍ) :
    GaussTwist.apply χ F (FrickeMatrix.W (q*q) • z)=χ (-1)*GaussTwist.apply χ F z := by
  unfold GaussTwist.apply
  rw [sum_fricke χ F hF]
  ring

end DirichletWeylBound.GaussTwistFricke
