module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitiveCovariance

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPrimitiveCharacter
open scoped ComplexConjugate
open Complex UpperHalfPlane AllCuspLogPackets AllCuspFiniteRowKernel
open AllCuspPrimitiveCovariance AllCuspFiniteWeightAction BinaryPrimitiveMatrices
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual adjoint row convention giving the original nebentypus.
This is a primitive series; analytic continuation is a separate construction. -/
def correctedRow (i j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  conj (rowHeight χ i j z (conj s))

lemma correctedRow_series (i j : SingularCusp χ) (z : ℍ) (s : ℂ) :
    correctedRow χ i j z s=
      ∑' n : BinaryLatticeGCD.Primitive,conj (rowKernel χ i j (n.val 1:ZMod q) (n.val 0:ZMod q))*
        ((representative n • z).im:ℂ)^s := by
  unfold correctedRow rowHeight
  rw [conj_tsum]
  apply tsum_congr
  intro n
  rw [map_mul]
  congr 1
  have ha : (((representative n • z).im:ℝ):ℂ).arg≠Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (representative n • z).im_pos.le]
    exact Real.pi_ne_zero.symm
  simpa only [conj_ofReal,conj_conj] using
    (Complex.cpow_conj (((representative n • z).im:ℝ):ℂ) (conj s) ha).symm

lemma correctedRow_smul (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q)
    (z : ℍ) (s : ℂ) :
    correctedRow χ i j (cuspRight χ i γ • z) s=
      EffectiveNebentypus.character χ (HyperbolicQuotient.gamma0Projection q γ)*correctedRow χ i j z s := by
  unfold correctedRow
  rw [rowHeight_original_character,map_mul,
    Complex.inv_eq_conj (EffectiveNebentypus.norm_character χ _),conj_conj]

/-- Place the actual adjoint primitive series in original global coordinates, before cusp-width scaling. -/
def globalSeries (i j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  correctedRow χ i j ((RationalCuspAtlas.matrix i.val)⁻¹ • z) s

lemma globalSeries_gamma (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q)
    (z : ℍ) (s : ℂ) :
    globalSeries χ i j (γ.val • z) s=KloostermanCosets.nebentypus χ γ*globalSeries χ i j z s := by
  unfold globalSeries
  have hz : (RationalCuspAtlas.matrix i.val)⁻¹ • (γ.val • z)=
      cuspRight χ i γ • ((RationalCuspAtlas.matrix i.val)⁻¹ • z) := by
    simp only [cuspRight,←mul_smul,mul_assoc,mul_inv_cancel, mul_one]
  rw [hz,correctedRow_smul,EffectiveNebentypus.character_projection]

lemma globalSeries_effective (i j : SingularCusp χ) (g : HyperbolicQuotient.effectiveGamma0 q)
    (z : ℍ) (s : ℂ) :
    globalSeries χ i j (g • z) s=EffectiveNebentypus.character χ g*globalSeries χ i j z s :=
  EffectiveNebentypus.automorphic χ (F:=fun z=>globalSeries χ i j z s) (fun γ z=>globalSeries_gamma χ i j γ z s) g z

end DirichletWeylBound.AllCuspPrimitiveCharacter
