module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteWeightAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPrimitiveCovariance
open Complex UpperHalfPlane AllCuspLogPackets AllCuspFiniteRowKernel AllCuspFiniteWeightAction
open BinaryPrimitiveMatrices BinaryPrimitiveAction FiniteTopRowAction
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma coefficient_act (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q)
    (n : BinaryLatticeGCD.Primitive) :
    rowKernel χ i j ((act (cuspRight χ i γ) n).val 1:ZMod q)
      ((act (cuspRight χ i γ) n).val 0:ZMod q)=
      rowKernel χ i j (n.val 1:ZMod q) (n.val 0:ZMod q)*(χ⁻¹ (γ.val 1 1:ZMod q))^2 := by
  have h := rowKernel_right χ i j γ (n.val 1:ZMod q) (n.val 0:ZMod q)
  simpa [rowMul,act,reduce_entry,add_comm] using h

lemma cuspRight_inv (i : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q) :
    cuspRight χ i γ⁻¹=(cuspRight χ i γ)⁻¹ := by
  unfold cuspRight
  simp only [Subgroup.coe_inv]
  group

/-- The actual unprojected full primitive-height series for the frozen cusp row kernel. -/
def rowHeight (i j : SingularCusp χ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' n : BinaryLatticeGCD.Primitive,rowKernel χ i j (n.val 1:ZMod q) (n.val 0:ZMod q)*
    ((representative n • z).im:ℂ)^s

/-- Exact raw-row covariance. The inverse original nebentypus is explicit; no convention is changed. -/
lemma rowHeight_smul (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q) (z : ℍ) (s : ℂ) :
    rowHeight χ i j (cuspRight χ i γ • z) s=
      (χ⁻¹ ((γ⁻¹).val 1 1:ZMod q))^2*rowHeight χ i j z s := by
  unfold rowHeight
  rw [series_covariance,←cuspRight_inv χ i γ]
  simp_rw [coefficient_act χ i j γ⁻¹]
  simp_rw [mul_right_comm _ ((χ⁻¹ ((γ⁻¹).val 1 1:ZMod q))^2),tsum_mul_right]
  rw [mul_comm]

omit [NeZero q] in
lemma inverse_character (γ : CongruenceSubgroup.Gamma0 q) :
    (χ⁻¹ ((γ⁻¹).val 1 1:ZMod q))^2=
      (EffectiveNebentypus.character χ (HyperbolicQuotient.gamma0Projection q γ))⁻¹ := by
  have h := AllCuspArithmeticWeight.weight_gamma χ γ⁻¹
  simpa only [AllCuspArithmeticWeight.weight,ite_eq_left (γ⁻¹).property,map_inv] using h

lemma rowHeight_original_character (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q)
    (z : ℍ) (s : ℂ) :
    rowHeight χ i j (cuspRight χ i γ • z) s=
      (EffectiveNebentypus.character χ (HyperbolicQuotient.gamma0Projection q γ))⁻¹*
        rowHeight χ i j z s := by
  rw [rowHeight_smul,inverse_character]

end DirichletWeylBound.AllCuspPrimitiveCovariance
