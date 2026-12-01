module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourCRTDivisor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryFourCRTTwisted
open Complex BoundaryFourTensorRows
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma multiplier_even (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (n : ℤ) (hn : (2:ℤ)∣n) : conj (χ (n:ZMod (4*m)))=0 := by
  rw [χ.map_nonunit, map_zero]
  intro hu
  have hh := hu.map ((RingHom.fst (ZMod 4) (ZMod m)).comp (ZMod.chineseRemainder h).toRingHom)
  have hu4 : IsUnit (n:ZMod 4) := by
    simpa only [RingHom.comp_apply,map_intCast,Prod.fst_intCast] using hh
  exact (BoundaryTwoAdic.unit_iff n).mp hu4 hn

/-- Original character multiplication removes the even modes. The reflected Fourier mode stays
-n, while the actual character multiplier remains conjugate chi(n). -/
lemma reflected (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (ψ : DirichletCharacter ℂ m) (K : ZMod m×ZMod m→ℂ)
    (hK : BoundaryScalarProjection.HasCharacter ψ K) (s : ℂ) (n : ℤ) (hn : n≠0) :
    (conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>zeroRow cd.1 cd.2) K (c,d))
        s (-n) (neg_ne_zero.mpr hn)=0) ∧
    (conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>unitRow cd.1 cd.2) K (c,d))
        s (-n) (neg_ne_zero.mpr hn)=
      conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value m (fun c d=>K (c,d))
        s (-n) (neg_ne_zero.mpr hn)) ∧
    (conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>middleRow cd.1 cd.2) K (c,d))
        s (-n) (neg_ne_zero.mpr hn)=
      (-(2:ℂ)^(-2*s))*ψ (2:ZMod m)*
        (conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value m (fun c d=>K (c,d))
          s (-n) (neg_ne_zero.mpr hn))) := by
  by_cases ho : ¬(2:ℤ)∣n
  · have hon : ¬(2:ℤ)∣-n := by simpa only [dvd_neg] using ho
    rw [BoundaryFourCRTDivisor.zero h K s (-n) (neg_ne_zero.mpr hn) hon,
      BoundaryFourCRTDivisor.unit h K s (-n) (neg_ne_zero.mpr hn) hon,
      BoundaryFourCRTDivisor.middle h ψ K hK s (-n) (neg_ne_zero.mpr hn) hon]
    simp only [mul_zero,true_and]
    ring
  · have he := multiplier_even h χ n (not_not.mp ho)
    simp only [he,zero_mul,mul_zero,and_self]

end DirichletWeylBound.BoundaryFourCRTTwisted
