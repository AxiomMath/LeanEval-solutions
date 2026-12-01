module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OddCompositeBoundaryAtoms
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompositeBoundaryAtomMass
open Complex CompositeBoundaryAtomRows OddCompositeBoundaryAtoms BoundaryFiniteNorm
open scoped ComplexConjugate

lemma axis_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    squared (axisRow χ)=(Nat.totient q:ℝ) := by
  apply Complex.ofReal_injective
  rw [←BoundaryFiniteNorm.gram_self]
  exact FiniteRowScalarGram.axis_square ((χ⁻¹)^2)

lemma transverse_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    squared (transverseRow χ)=(q:ℝ)*Nat.totient q := by
  apply Complex.ofReal_injective
  rw [←BoundaryFiniteNorm.gram_self,ofReal_mul,ofReal_natCast,ofReal_natCast]
  have H := BoundarySeparatedNorm.inverse_coordinate ((χ⁻¹)^2)
  simpa only [inv_pow,inv_inv,transverseRow] using H

lemma mixed_separated {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    mixedRow h χ=(fun cd=>BoundarySeparatedRow.row h (MixedInducingPair.axisCharacter h χ)
      (MixedInducingPair.transverseCharacter h χ) cd.1 cd.2) := by
  funext cd
  simp only [mixedRow,BoundaryAtomTensor.value,axisRow,transverseRow,BoundarySeparatedRow.row,
    MixedInducingPair.axisCharacter,MixedInducingPair.transverseCharacter,inv_pow,inv_inv]

lemma mixed_mass {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) : squared (mixedRow h χ)=(b:ℝ)*Nat.totient (a*b) := by
  rw [mixed_separated]
  exact BoundaryCompatibleNorm.original_separated h χ

lemma transverse_point {q : ℕ} (χ : DirichletCharacter ℂ q) : transverseRow χ (1,0)=1 :=
  map_one (χ^2)

lemma axis_point {q : ℕ} (hq : 1<q) (χ : DirichletCharacter ℂ q) : axisRow χ (1,0)=0 := by
  have hn : (1:ZMod q)≠0 := by
    intro hh
    have hd : q∣1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa only [Nat.cast_one] using hh)
    have := Nat.le_of_dvd (by decide : 0<1) hd
    omega
  exact ite_eq_right hn

lemma mixed_point {a b : ℕ} (h : a.Coprime b) (ha : 1<a)
    (χ : DirichletCharacter ℂ (a*b)) : mixedRow h χ (1,0)=0 := by
  change axisRow (CharacterCRT.leftFactor (ZMod.chineseRemainder h) χ)
    (((ZMod.chineseRemainder h) 1).1,((ZMod.chineseRemainder h) 0).1)*_=0
  simp only [map_one,map_zero,Prod.fst_one,Prod.fst_zero]
  rw [axis_point ha,zero_mul]

lemma mixed_left_one {b : ℕ} (h : Nat.Coprime 1 b) (χ : DirichletCharacter ℂ (1*b)) :
    mixedRow h χ=transverseRow χ := by
  rw [mixedRow,axis_one,←transverse_one (CharacterCRT.leftFactor (ZMod.chineseRemainder h) χ),
    transverse_tensor]

lemma mixed_right_one {a : ℕ} (h : a.Coprime 1) (χ : DirichletCharacter ℂ (a*1)) :
    mixedRow h χ=axisRow χ := by
  rw [mixedRow,transverse_one,←axis_one (CharacterCRT.rightFactor (ZMod.chineseRemainder h) χ),
    axis_tensor]

end DirichletWeylBound.CompositeBoundaryAtomMass
