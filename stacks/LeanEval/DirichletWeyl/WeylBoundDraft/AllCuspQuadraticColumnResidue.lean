module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPoleRegularizedColumn
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticColumnResidue
open Classical Complex UpperHalfPlane AllCuspLogPackets AllCuspCellCode
open BinaryThetaDecay BinaryThetaInversion
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma dual_mass (hχ : χ^2=1) (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    zeroTerm q (transform q (AllCuspBinaryEpstein.coefficient χ i j ψ))=
      if ψ=1 then (q:ℂ)*(q.totient:ℂ) else 0 := by
  rw [BinaryThetaModular.zeroTerm_transform,AllCuspColumnPoleCancellation.coefficient_sum]
  exact AllCuspQuadraticResidue.projected_mass χ hχ i j ψ

lemma row_one (hχ : χ^2=1) (i j : SingularCusp χ) (z : ℍ) :
    AllCuspPoleRegularizedColumn.row χ i j z 1=
      (q.totient:ℂ)/(BinaryPrimitiveThresholdExtension.scalar q 1)*
        ((1:DirichletCharacter ℂ q).LFunction 2)⁻¹ := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  unfold AllCuspPoleRegularizedColumn.row BinaryPrimitivePoleRegularization.value
  simp only [BinaryPrimitivePoleRegularization.completed_one,mul_one]
  simp_rw [dual_mass χ hχ,CharacterReciprocalExtension.value_eq q _ (by norm_num : (2:ℂ)≠1)]
  simp only [mul_ite,mul_zero,ite_div,zero_div,ite_mul,zero_mul]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  rw [←mul_assoc,inv_mul_cancel₀ hq,one_mul]

lemma factor_one (j : SingularCusp χ) : AllCuspNormalizedContinuation.factor χ j 1=(2*(q:ℂ))⁻¹ := by
  have hw : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).ne_zero
  rw [AllCuspNormalizedContinuation.factor,cpow_neg_one]
  field_simp

omit [NeZero q] in
lemma scalar_one : BinaryPrimitiveThresholdExtension.scalar q 1=(q:ℂ)/(Real.pi:ℂ) := by
  rw [BinaryPrimitiveThresholdExtension.scalar,cpow_neg_one,Gamma_one,cpow_one]
  ring

lemma gamma_half : (Real.sqrt Real.pi:ℂ)*Gamma (1/2)=(Real.pi:ℂ) := by
  have hp : (Real.pi:ℂ)^(1/2:ℂ)=(Real.sqrt Real.pi:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [Gamma_one_half_eq,hp,←pow_two,←ofReal_pow,Real.sq_sqrt Real.pi_pos.le]

/-- The analytic regularized original column has exactly the true constant residue at one. -/
lemma column_one (hχ : χ^2=1) (j : SingularCusp χ) (z : ℍ) :
    AllCuspPoleRegularizedColumn.column χ j z 1=(QuadraticConstantVector.covolume q:ℂ)⁻¹ := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  calc
    _ = conj (EisensteinContinuation.scatteringFactor χ 1/2) := by
      rw [AllCuspPoleRegularizedColumn.column,map_one,row_one χ hχ,factor_one χ,
        scalar_one,EisensteinContinuation.scatteringFactor,EisensteinScattering.squareIndicator,
        ite_eq_left hχ,one_mul,show (1:ℂ)-1/2=1/2 by ring,Gamma_one,div_one,
        gamma_half,mul_one,cpow_ofNat]
      simp only [map_div₀,map_mul,map_inv₀,map_natCast,conj_ofReal,map_ofNat,map_pow]
      field_simp
    _ = _ := by
      rw [QuadraticResidueVolume.residue_eq q χ hχ,map_inv₀,conj_ofReal]

end DirichletWeylBound.AllCuspQuadraticColumnResidue
