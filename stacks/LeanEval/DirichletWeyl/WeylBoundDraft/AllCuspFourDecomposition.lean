module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryRowSpace
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomTensor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFourDecomposition
open Complex BoundaryRowSpace BoundaryFourTensorRows CharacterCRT
  AllCuspGlobalCoefficient AllCuspLogPackets BinaryEpsteinGCDCoefficient

/-- All three literal modulus-four rows occur in the exact local boundary subspace. -/
theorem local_value (χ ψ : DirichletCharacter ℂ 4)
    (K : ZMod 4 × ZMod 4 → ℂ) (hK : K ∈ space χ ψ) (c d : ZMod 4) :
    K (c,d) = K (0,1)*zeroRow c d + K (1,0)*unitRow c d + K (2,1)*middleRow c d := by
  obtain ⟨hu,hd,hs⟩ := hK
  have hd' : ∀ (u : (ZMod 4)ˣ) c d,
      K (((u⁻¹ : (ZMod 4)ˣ)*c),((u : ZMod 4)*d)) = K (c,d) := by
    intro u c d
    have hh := hd u c d
    rw [BoundaryFourierFour.inverse_square χ] at hh
    simpa using hh
  have hv := BoundaryFourierFour.classification (fun c d => K (c,d)) hu hd'
    (BoundaryScalarSupport.prime_square (p := 2) _ ψ hs)
  rw [hv]
  simpa only [mul_comm] using classification_sum (K (0,1)) (K (1,0)) (K (2,1)) c d

/-- The original level-4m cusp row is a finite sum of the three actual four-atoms
tensored with exact odd-side boundary rows. Scalar laws and conductor data are retained. -/
theorem decompose {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (j : SingularCusp χ) (ψ : DirichletCharacter ℂ (4*m)) :
    let e := ZMod.chineseRemainder h
    ∃ (B : ZMod 4 × ZMod 4 → space (rightFactor e χ) (rightFactor e ψ))
      (Z U M : ZMod 4 × ZMod 4 → ℂ),
      ∀ c d : ZMod (4*m),
        ringCoefficient (4*m) (globalCoefficient χ j ψ) ![d,c] =
          ∑ i : ZMod 4 × ZMod 4,
            (Z i*BoundaryAtomTensor.value h (fun cd => zeroRow cd.1 cd.2) (B i) (c,d) +
            U i*BoundaryAtomTensor.value h (fun cd => unitRow cd.1 cd.2) (B i) (c,d) +
            M i*BoundaryAtomTensor.value h (fun cd => middleRow cd.1 cd.2) (B i) (c,d)) := by
  dsimp only
  obtain ⟨A,B,hAB⟩ := AllCuspBoundaryRowSpace.decompose h χ j ψ
  refine ⟨B,(fun i => (A i : ZMod 4 × ZMod 4 → ℂ) (0,1)),
    (fun i => (A i : ZMod 4 × ZMod 4 → ℂ) (1,0)),
    (fun i => (A i : ZMod 4 × ZMod 4 → ℂ) (2,1)),?_⟩
  intro c d
  rw [hAB]
  apply Finset.sum_congr rfl
  intro i _
  rw [local_value _ _ (A i) (A i).property]
  simp only [BoundaryAtomTensor.value]
  ring

/-- The same finite decomposition applies to the original signed-divisor functional,
with coefficients independent of s and n. -/
theorem divisors {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (j : SingularCusp χ) (ψ : DirichletCharacter ℂ (4*m)) :
    let e := ZMod.chineseRemainder h
    ∃ (B : ZMod 4 × ZMod 4 → space (rightFactor e χ) (rightFactor e ψ))
      (Z U M : ZMod 4 × ZMod 4 → ℂ),
      ∀ (s : ℂ) (n : ℤ) (hn : n≠0),
        BoundaryDivisorCoefficient.value (4*m)
          (fun c d => ringCoefficient (4*m) (globalCoefficient χ j ψ) ![d,c]) s n hn =
        ∑ i : ZMod 4 × ZMod 4,
          (Z i*BoundaryDivisorCoefficient.value (4*m)
            (fun c d => BoundaryAtomTensor.value h (fun cd => zeroRow cd.1 cd.2) (B i) (c,d)) s n hn +
          U i*BoundaryDivisorCoefficient.value (4*m)
            (fun c d => BoundaryAtomTensor.value h (fun cd => unitRow cd.1 cd.2) (B i) (c,d)) s n hn +
          M i*BoundaryDivisorCoefficient.value (4*m)
            (fun c d => BoundaryAtomTensor.value h (fun cd => middleRow cd.1 cd.2) (B i) (c,d)) s n hn) := by
  dsimp only
  obtain ⟨B,Z,U,M,hrow⟩ := decompose h χ j ψ
  refine ⟨B,Z,U,M,?_⟩
  intro s n hn
  have he : (fun cd : ZMod (4*m) × ZMod (4*m) =>
      ringCoefficient (4*m) (globalCoefficient χ j ψ) ![cd.2,cd.1]) =
      ∑ i : ZMod 4 × ZMod 4,
        (Z i • BoundaryAtomTensor.value h (fun cd => zeroRow cd.1 cd.2) (B i) +
         U i • BoundaryAtomTensor.value h (fun cd => unitRow cd.1 cd.2) (B i) +
         M i • BoundaryAtomTensor.value h (fun cd => middleRow cd.1 cd.2) (B i)) := by
    funext cd
    simpa only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hrow cd.1 cd.2
  have hh := congrArg (BoundaryDivisorCoefficient.linearMap (4*m) s n hn) he
  simpa only [map_sum, map_add, map_smul, smul_eq_mul,
    BoundaryDivisorCoefficient.linearMap_apply] using hh

end DirichletWeylBound.AllCuspFourDecomposition
