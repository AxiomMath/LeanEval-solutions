module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedShiftedDivisor
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryMixedUnramified
open Complex BinaryThetaDivisorCoefficients BoundaryPartialFourierDecomposition
open scoped ComplexConjugate

/-- Actual mixed tensor normalization for an arbitrary axis character at unit frequencies. -/
lemma value_of_unit {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n≠0) (hu : IsUnit (n : ZMod a)) :
    BoundaryDivisorCoefficient.value (a*b)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>axis κ cd.1 cd.2)
        (fun cd=>transverse η cd.1 cd.2) (c,d)) s n hn=
      ((a:ℂ)^(1-2*s)*(gaussSum κ ZMod.stdAddChar/(a:ℂ))*η⁻¹ (a : ZMod b))*
        ∑d∈divisors n hn,(↑|d|:ℂ)^(1-2*s)*κ⁻¹ (n/d : ZMod a)*η⁻¹ (d : ZMod b) := by
  change BoundaryDivisorCoefficient.value (a*b) (BoundaryMixedFourier.row h κ η) s n hn=_
  rw [BoundaryMixedShiftedDivisor.unramified h hb κ η s n hn hu,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [BoundaryMixedNormalization.power]
  simp only [Int.cast_natCast,map_mul]
  ring

lemma value_of_coprime {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n≠0) (hu : n.natAbs.Coprime (a*b)) :
    BoundaryDivisorCoefficient.value (a*b)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>axis κ cd.1 cd.2)
        (fun cd=>transverse η cd.1 cd.2) (c,d)) s n hn=
      ((a:ℂ)^(1-2*s)*(gaussSum κ ZMod.stdAddChar/(a:ℂ))*η⁻¹ (a : ZMod b))*
        ∑d∈divisors n hn,(↑|d|:ℂ)^(1-2*s)*κ⁻¹ (n/d : ZMod a)*η⁻¹ (d : ZMod b) :=
  value_of_unit h hb κ η s n hn (SignedDivisorUnits.factors hu).1

/-- The actual character multiplier removes every ramified frequency. Thus the original twisted
mixed formula is valid for every axis character and every signed nonzero n. -/
lemma twisted_value {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n≠0) :
    conj (χ (n : ZMod (a*b)))*BoundaryDivisorCoefficient.value (a*b)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>axis κ cd.1 cd.2)
        (fun cd=>transverse η cd.1 cd.2) (c,d)) s n hn=
      conj (χ (n : ZMod (a*b)))*
        (((a:ℂ)^(1-2*s)*(gaussSum κ ZMod.stdAddChar/(a:ℂ))*η⁻¹ (a : ZMod b))*
          ∑d∈divisors n hn,(↑|d|:ℂ)^(1-2*s)*κ⁻¹ (n/d : ZMod a)*η⁻¹ (d : ZMod b)) := by
  by_cases hu : IsUnit (n : ZMod (a*b))
  · rw [value_of_coprime h hb κ η s n hn (SignedDivisorUnits.unit_iff.mp hu)]
  · rw [χ.map_nonunit hu,map_zero,zero_mul,zero_mul]

/-- The actual physical conjugation uses negative Fourier mode but keeps chi at the original n. -/
lemma twisted_negative_value {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n≠0) :
    conj (χ (n : ZMod (a*b)))*BoundaryDivisorCoefficient.value (a*b)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>axis κ cd.1 cd.2)
        (fun cd=>transverse η cd.1 cd.2) (c,d)) s (-n) (neg_ne_zero.mpr hn)=
      conj (χ (n : ZMod (a*b)))*
        (((a:ℂ)^(1-2*s)*(gaussSum κ ZMod.stdAddChar/(a:ℂ))*η⁻¹ (a : ZMod b))*
          ∑d∈divisors (-n) (neg_ne_zero.mpr hn),
            (↑|d|:ℂ)^(1-2*s)*κ⁻¹ ((-n)/d : ZMod a)*η⁻¹ (d : ZMod b)) := by
  by_cases hu : IsUnit (n : ZMod (a*b))
  · have hnU : IsUnit ((-n:ℤ) : ZMod (a*b)) := by simpa only [Int.cast_neg] using hu.neg
    rw [value_of_coprime h hb κ η s (-n) (neg_ne_zero.mpr hn)
      (SignedDivisorUnits.unit_iff.mp hnU)]
  · rw [χ.map_nonunit hu,map_zero,zero_mul,zero_mul]

end DirichletWeylBound.BoundaryMixedUnramified
