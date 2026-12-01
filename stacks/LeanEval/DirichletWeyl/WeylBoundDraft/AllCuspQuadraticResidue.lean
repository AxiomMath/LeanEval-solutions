module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteTotalMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringPole
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowProjectedTotal
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteBorelMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticResidueVolume

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticResidue
open Classical Complex Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspFiniteRowKernel
open AllCuspCellCode
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
lemma weight (hχ : χ^2=1) (A : SL(2,ZMod q)) :
    finiteWeight χ A.val=if A 1 0=0 then (1:ℂ) else 0 := by
  by_cases hA : A 1 0=0
  · simp only [finiteWeight,hA,ite_true]
    change (χ⁻¹ (FiniteBorelMass.lowerUnit A hA))^2=1
    rw [←MulChar.pow_apply_coe,inv_pow,hχ,inv_one]
    simp
  · simp only [finiteWeight,hA,ite_false]

lemma total_weight (hχ : χ^2=1) :
    (∑ A : SL(2,ZMod q),finiteWeight χ A.val)=(q:ℂ)*(Nat.totient q:ℂ) := by
  simp_rw [weight χ hχ]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,←Fintype.card_subtype]
  rw [←Fintype.card_congr (FiniteBorelMass.upperEquiv (q:=q)),Fintype.card_prod,
    ZMod.card_units_eq_totient,ZMod.card,Nat.cast_mul]
  ring

lemma projected_mass (hχ : χ^2=1) (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    (∑ c : ZMod q,PeriodicRowLFunction.mass ⟨q,NeZero.pos q⟩
      (FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ) c)=
      if ψ=1 then (q:ℂ)*(Nat.totient q:ℂ) else 0 := by
  have H := FiniteRowProjectedTotal.total_eq (⟨q,NeZero.pos q⟩:ℕ+) (rowKernel (q:=q) χ i j) ψ
  exact H.trans (congrArg (fun z : ℂ=>if ψ=1 then z else 0)
    ((AllCuspFiniteTotalMass.total_row_eq χ i j).trans (total_weight χ hχ)))

lemma prefactor_one (i j : SingularCusp χ) :
    AllCuspScatteringPole.prefactor χ i j 1=
      (Real.sqrt Real.pi:ℂ)*Gamma (1/2)/(q:ℂ)^2 := by
  have hs : (AllCuspFiniteCells.scale χ i j:ℂ)^2=(width χ j:ℂ)*(width χ i:ℂ) := by
    rw [AllCuspFiniteCells.scale,ofReal_mul,mul_pow,←ofReal_pow,←ofReal_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    rfl
  have hi : (width χ i:ℂ)≠0 := by exact_mod_cast (width χ i).property.ne'
  have hj : (width χ j:ℂ)≠0 := by exact_mod_cast (width χ j).property.ne'
  rw [AllCuspScatteringPole.prefactor,show (1:ℂ)-1/2=1/2 by ring,Gamma_one,div_one,
    mul_one,cpow_neg,cpow_ofNat,hs,AllCuspPrimitiveRows.multiplicity]
  field_simp

/-- Every actual cusp has the same genuine pole residue, with the original infinity normalization. -/
lemma completed_one_eq (hχ : χ^2=1) (i j : SingularCusp χ) :
    AllCuspScatteringPole.completed χ i j 1=EisensteinContinuation.scatteringFactor χ 1/2 := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  rw [AllCuspScatteringPole.completed_one,prefactor_one]
  simp_rw [projected_mass χ hχ]
  simp only [ite_div,zero_div]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]
  rw [EisensteinContinuation.scatteringFactor,EisensteinScattering.squareIndicator,ite_eq_left hχ,
    one_mul,show (1:ℂ)-1/2=1/2 by ring,Gamma_one,div_one,mul_one,cpow_ofNat]
  field_simp

lemma completed_one (hχ : χ^2=1) (i j : SingularCusp χ) :
    AllCuspScatteringPole.completed χ i j 1=(QuadraticConstantVector.covolume q:ℂ)⁻¹ := by
  rw [completed_one_eq χ hχ,QuadraticResidueVolume.residue_eq q χ hχ]

end DirichletWeylBound.AllCuspQuadraticResidue
