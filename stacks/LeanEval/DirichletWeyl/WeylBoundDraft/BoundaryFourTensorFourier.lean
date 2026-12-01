module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTFourDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourCrossFrequency

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryFourTensorFourier
open Complex CompleteCharacterSumCRT BoundaryFourTensorRows
variable {m : ℕ} [NeZero m]

def factor (h : (4:ℕ).Coprime m) (K : ZMod m×ZMod m→ℂ) (c k : ℤ) : ℂ :=
  BoundaryPartialFourier.value m (fun c d=>K (c,d)) (c:ZMod m)
    ((↑(rightCrossUnit h)⁻¹ : ZMod m)*(-(k:ZMod m)))

lemma tensor (h : (4:ℕ).Coprime m) (A : ZMod 4×ZMod 4→ℂ)
    (K : ZMod m×ZMod m→ℂ) (c k : ℤ) :
    BoundaryPartialFourier.value (4*m) (fun c d=>BoundaryAtomTensor.value h A K (c,d))
      (c:ZMod (4*m)) (-(k:ZMod (4*m)))=
      BoundaryPartialFourier.value 4 (fun c d=>A (c,d)) (c:ZMod 4)
        ((↑(leftCrossUnit h)⁻¹ : ZMod 4)*(-(k:ZMod 4)))*factor h K c k := by
  unfold BoundaryAtomTensor.value
  rw [BoundaryPartialFourierCRT.tensor h (fun c d=>A (c,d)) (fun c d=>K (c,d))]
  simp only [map_intCast,map_neg,Prod.fst_intCast,Prod.snd_intCast,Prod.fst_neg,Prod.snd_neg]
  rfl

lemma zero (h : (4:ℕ).Coprime m) (K : ZMod m×ZMod m→ℂ) (c k : ℤ) :
    BoundaryPartialFourier.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>zeroRow cd.1 cd.2) K (c,d))
      (c:ZMod (4*m)) (-(k:ZMod (4*m)))=
      if (4:ℤ)∣c then BoundaryFourierSums.ramanujan (-(k:ZMod 4))/4*factor h K c k else 0 := by
  rw [tensor,BoundaryCRTFourDecomposition.zeroRow_fourier,BoundaryFourCrossFrequency.ramanujan_unit]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat,ite_mul,zero_mul]

lemma unit (h : (4:ℕ).Coprime m) (K : ZMod m×ZMod m→ℂ) (c k : ℤ) :
    BoundaryPartialFourier.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>unitRow cd.1 cd.2) K (c,d))
      (c:ZMod (4*m)) (-(k:ZMod (4*m)))=
      if ¬(2:ℤ)∣c then if (4:ℤ)∣k then factor h K c k else 0 else 0 := by
  rw [tensor,BoundaryCRTFourDecomposition.unitRow_fourier]
  have he : (↑(leftCrossUnit h)⁻¹ : ZMod 4)*(-(k:ZMod 4))=0 ↔ (4:ℤ)∣k := by
    have hh := (leftCrossUnit h)⁻¹.mul_right_inj (b:=-(k:ZMod 4)) (c:=0)
    simpa only [mul_zero,neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] using hh
  simp only [he,BoundaryTwoAdic.unit_iff,ite_mul,one_mul,zero_mul]

lemma middle (h : (4:ℕ).Coprime m) (K : ZMod m×ZMod m→ℂ) (c k : ℤ) :
    BoundaryPartialFourier.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>middleRow cd.1 cd.2) K (c,d))
      (c:ZMod (4*m)) (-(k:ZMod (4*m)))=
      if (c:ZMod 4)=2 then BoundaryFourierSums.ramanujan (-(k:ZMod 4))/4*factor h K c k else 0 := by
  rw [tensor,BoundaryCRTFourDecomposition.middleRow_fourier,BoundaryFourCrossFrequency.ramanujan_unit]
  simp only [ite_mul,zero_mul]

lemma factor_four (h : (4:ℕ).Coprime m) (K : ZMod m×ZMod m→ℂ) (c k : ℤ) :
    factor h K c (4*k)=BoundaryPartialFourier.value m (fun c d=>K (c,d)) (c:ZMod m) (-(k:ZMod m)) := by
  unfold factor
  rw [BoundaryFourCrossFrequency.frequency_four]

end DirichletWeylBound.BoundaryFourTensorFourier
