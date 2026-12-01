module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTSlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTRight
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomTensor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompositeBoundaryAtomRows
open Complex CharacterCRT BoundaryPartialFourierDecomposition

/-- The original inverse-square axis at every modulus. -/
def axisRow {q : ℕ} (χ : DirichletCharacter ℂ q) : ZMod q×ZMod q→ℂ :=
  fun cd=>axis ((χ⁻¹)^2) cd.1 cd.2

/-- The transverse coordinate character, including its genuine constant row at modulus one. -/
def transverseRow {q : ℕ} (χ : DirichletCharacter ℂ q) : ZMod q×ZMod q→ℂ :=
  fun cd=>(χ^2) cd.1

lemma transverse_original {q : ℕ} (hq : 1<q) (χ : DirichletCharacter ℂ q) :
    transverseRow χ=(fun cd=>transverse ((χ⁻¹)^2) cd.1 cd.2) := by
  funext cd
  rw [BoundaryMixedFourier.transverse_eq hq]
  simp only [transverseRow,inv_pow,inv_inv]

lemma axis_one (χ : DirichletCharacter ℂ 1) : axisRow χ=(fun _=>1) := by
  funext cd
  change axis ((χ⁻¹)^2) cd.1 cd.2=1
  rw [show cd.1=0 from Subsingleton.elim _ _,show cd.2=1 from Subsingleton.elim _ _]
  simp only [axis,ite_true,map_one]

lemma transverse_one (χ : DirichletCharacter ℂ 1) : transverseRow χ=(fun _=>1) := by
  funext cd
  change (χ^2) cd.1=1
  rw [Subsingleton.elim cd.1 1,map_one]

lemma axis_tensor {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    BoundaryAtomTensor.value h (axisRow (leftFactor (ZMod.chineseRemainder h) χ))
      (axisRow (rightFactor (ZMod.chineseRemainder h) χ))=axisRow χ := by
  funext cd
  let e := ZMod.chineseRemainder h
  have he : cd.1=0 ↔ (e cd.1).1=0 ∧ (e cd.1).2=0 := by
    constructor
    · intro hh;rw [hh,map_zero];exact ⟨rfl,rfl⟩
    · intro hh
      apply e.injective
      rw [map_zero]
      exact Prod.ext hh.1 hh.2
  have H := factorization e ((χ⁻¹)^2) cd.2
  rw [BoundaryCRTSlice.inverse_square,BoundaryCRTRight.inverse_square] at H
  change (if (e cd.1).1=0 then _ else 0)*(if (e cd.1).2=0 then _ else 0)=
    if cd.1=0 then _ else 0
  by_cases ha : (e cd.1).1=0 <;> by_cases hb : (e cd.1).2=0
  · rw [ite_eq_left ha,ite_eq_left hb,ite_eq_left (he.mpr ⟨ha,hb⟩)]
    exact H.symm
  · rw [ite_eq_left ha,ite_eq_right hb,mul_zero,ite_eq_right (fun hz=>hb (he.mp hz).2)]
  · rw [ite_eq_right ha,zero_mul,ite_eq_right (fun hz=>ha (he.mp hz).1)]
  · rw [ite_eq_right ha,zero_mul,ite_eq_right (fun hz=>ha (he.mp hz).1)]

lemma transverse_tensor {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    BoundaryAtomTensor.value h (transverseRow (leftFactor (ZMod.chineseRemainder h) χ))
      (transverseRow (rightFactor (ZMod.chineseRemainder h) χ))=transverseRow χ := by
  funext cd
  simp only [BoundaryAtomTensor.value,transverseRow,MulChar.pow_apply' _ (by decide : (2:ℕ)≠0)]
  rw [factorization (ZMod.chineseRemainder h) χ cd.1,mul_pow]

end DirichletWeylBound.CompositeBoundaryAtomRows
