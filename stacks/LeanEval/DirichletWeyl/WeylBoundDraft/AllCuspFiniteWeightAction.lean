module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTopRowAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFiniteWeightAction
open Complex Matrix Matrix.SpecialLinearGroup AllCuspFiniteRowKernel
open AllCuspLogPackets FiniteTopRowAction
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
lemma finiteWeight_right (B : SL(2,ZMod q)) (hB : B 1 0=0)
    (M : Matrix (Fin 2) (Fin 2) (ZMod q)) :
    finiteWeight χ (M*B.val)=finiteWeight χ M*(χ⁻¹ (B 1 1))^2 := by
  have hd : B 0 0*B 1 1=1 := by
    have h := B.property
    rw [Matrix.det_fin_two] at h
    simpa only [hB,mul_zero,sub_zero] using h
  have he : (M*B.val) 1 0=M 1 0*B 0 0 := by simp [Matrix.mul_apply,Fin.sum_univ_two,hB]
  by_cases hM : M 1 0=0
  · have hM' : (M*B.val) 1 0=0 := by rw [he,hM,zero_mul]
    simp only [finiteWeight,ite_eq_left hM,ite_eq_left hM']
    have he' : (M*B.val) 1 1=M 1 1*B 1 1 := by simp [Matrix.mul_apply,Fin.sum_univ_two,hM]
    rw [he',map_mul,mul_pow]
  · have hM' : (M*B.val) 1 0≠0 := by
      rw [he]
      intro hz
      have h := congrArg (fun a : ZMod q=>a*B 1 1) hz
      rw [mul_assoc,hd,mul_one,zero_mul] at h
      exact hM h
    simp only [finiteWeight,ite_eq_right hM,ite_eq_right hM',zero_mul]

/-- The literal original integral conjugation at the input cusp. -/
def cuspRight (i : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q) : SL(2,ℤ) :=
  (RationalCuspAtlas.matrix i.val)⁻¹*γ.val*RationalCuspAtlas.matrix i.val

lemma conjugate_right (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q)
    (M : Matrix (Fin 2) (Fin 2) (ZMod q)) :
    conjugateFinite χ i j (M*(reduce q (cuspRight χ i γ)).val)=
      conjugateFinite χ i j M*(reduce q γ.val).val := by
  have h : cuspRight χ i γ*(RationalCuspAtlas.matrix i.val)⁻¹=
      (RationalCuspAtlas.matrix i.val)⁻¹*γ.val := by unfold cuspRight;group
  have hm := congrArg (fun g : SL(2,ℤ)=>(reduce q g).val) h
  simp only [map_mul,Matrix.SpecialLinearGroup.coe_mul] at hm
  unfold conjugateFinite
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hm]
  simp only [Matrix.mul_assoc]

/-- Exact covariance of the original whole finite top-row kernel, with its unaltered character. -/
lemma rowKernel_right (i j : SingularCusp χ) (γ : CongruenceSubgroup.Gamma0 q) (c d : ZMod q) :
    rowKernel χ i j (rowMul (reduce q (cuspRight χ i γ)) (c,d)).1
      (rowMul (reduce q (cuspRight χ i γ)) (c,d)).2=
      rowKernel χ i j c d*(χ⁻¹ (γ.val 1 1:ZMod q))^2 := by
  have hγ : reduce q γ.val 1 0=0 := by
    change ((γ.val 1 0:ℤ):ZMod q)=0
    exact CongruenceSubgroup.Gamma0_mem.mp γ.property
  calc
    _ = ∑ p : FiniteTopRows.Row c d,finiteWeight χ (conjugateFinite χ i j
        (!![p.val.1,p.val.2;c,d]*(reduce q (cuspRight χ i γ)).val)) :=
      sum_right (fun M=>finiteWeight χ (conjugateFinite χ i j M)) _ c d
    _ = _ := by
      simp_rw [conjugate_right,finiteWeight_right χ _ hγ]
      simp only [rowKernel,Finset.sum_mul,reduce_entry]

end DirichletWeylBound.AllCuspFiniteWeightAction
