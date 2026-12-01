module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAction
public import Mathlib.NumberTheory.MulChar.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeAdjointAlgebra
open Matrix Matrix.SpecialLinearGroup OnePoint PrimeHeckeRepresentatives PrimeHeckeCovariance PrimeHeckeAction
open KloostermanCosets CongruenceSubgroup
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime] {q : ℕ}

/-- Inverse branches return to the same double coset. This map need not be a permutation. -/
def inverseIndex (i : Index p) : Index p := i.elim ((0 : ZMod p) : Index p) (fun _ => ∞)

/-- The actual left correction of the inverse branch is an integral translation. -/
def inverseGamma (q : ℕ) (i : Index p) : Gamma0 q :=
  i.elim 1 (fun b => translationGamma0 q (-(b.val:ℤ)))

lemma inverseGamma_character (χ : DirichletCharacter ℂ q) (i : Index p) :
    nebentypus χ (inverseGamma p q i)=1 := by
  induction i using OnePoint.rec <;> simp [inverseGamma,nebentypus_translation]

/-- The inverse finite branch is the actual Gamma0 translation followed by the infinity branch. -/
lemma inverse_finite (b : ZMod p) (z : UpperHalfPlane) :
    (real p (b : Index p))⁻¹ • z=(translationGamma0 q (-(b.val:ℤ))).val • (real p ∞ • z) := by
  apply UpperHalfPlane.ext
  have h := finite_point p b ((real p (b : Index p))⁻¹ • z)
  rw [smul_inv_smul] at h
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he := (eq_div_iff hp).mp h
  change (((real p (b : Index p))⁻¹ • z : UpperHalfPlane) : ℂ)=
    ((translation (-(b.val:ℤ)) • (real p ∞ • z) : UpperHalfPlane) : ℂ)
  rw [translation_eq_T_zpow,UpperHalfPlane.modular_T_zpow_smul]
  simp only [UpperHalfPlane.coe_vadd,infinite_point,Int.cast_neg,Int.cast_natCast,Complex.ofReal_neg,
    Complex.ofReal_natCast]
  linear_combination -he

lemma inverse_infty (z : UpperHalfPlane) :
    (real p ∞)⁻¹ • z=real p ((0 : ZMod p) : Index p) • z := by
  apply UpperHalfPlane.ext
  have h := infinite_point p ((real p ∞)⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [finite_point]
  simp only [ZMod.val_zero,Nat.cast_zero,add_zero]
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply (eq_div_iff hp).mpr
  linear_combination -h

/-- Every genuine inverse branch has the required original Gamma0 correction. -/
lemma inverse_point (i : Index p) (z : UpperHalfPlane) :
    (real p i)⁻¹ • z=(inverseGamma p q i).val • (real p (inverseIndex p i) • z) := by
  induction i using OnePoint.rec with
  | infty => simpa [inverseIndex,inverseGamma] using inverse_infty p z
  | coe b => exact inverse_finite p b z

omit [Fact p.Prime] in
lemma norm_character_prime (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) : ‖χ (p : ZMod q)‖=1 := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime p q).mpr hpq
  rw [← hu]
  exact χ.unit_norm_eq_one u

omit [Fact p.Prime] in
lemma norm_weight (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) (i : Index p) :
    ‖weight p χ i‖=1 := by
  obtain ⟨u,hu⟩ := diagonal_unit hpq i 0
  rw [weight,← hu,norm_pow,DirichletCharacter.unit_norm_eq_one,one_pow]

/-- Exact inverse-conjugate weight identity, the algebraic input to twisted symmetry. -/
lemma inverse_weight (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) (i : Index p) :
    star (weight p χ i)*nebentypus χ (inverseGamma p q i)=
      (χ (p : ZMod q))^2*weight p χ (inverseIndex p i) := by
  rw [inverseGamma_character,mul_one]
  induction i using OnePoint.rec with
  | infty =>
    simp only [weight_infty,inverseIndex,OnePoint.elim_infty,weight_coe,mul_one,
      star_pow,MulChar.star_apply',inv_inv]
  | coe b =>
    simp only [weight_coe,star_one,inverseIndex,OnePoint.elim_some,weight_infty,
      MulChar.inv_apply_eq_inv',← mul_pow]
    have hn : χ (p : ZMod q)≠0 := by
      intro h
      simpa [h] using norm_character_prime p hpq χ
    rw [mul_inv_cancel₀ hn,one_pow]

end DirichletWeylBound.PrimeHeckeAdjointAlgebra
