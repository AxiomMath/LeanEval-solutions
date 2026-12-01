module

public import LeanEval.DirichletWeyl.WeylBoundDraft.Arithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomTensor
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpaceCRT
public import Mathlib.Data.Nat.Factorization.Induction

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CubeFreeBoundaryAtoms

open Complex CharacterCRT BoundaryAtomData BoundaryRowSpace

/-- Every boundary row at a primitive cube-free conductor lies in the span of the
literal local atoms and their coprime tensors, with all three modulus-four rows retained. -/
theorem generated : ∀ (q : ℕ), q.IsCubeFree' → ∀ [NeZero q]
    (χ ψ : DirichletCharacter ℂ q), χ.IsPrimitive →
    space χ ψ ≤ BoundaryAtomData.generated χ := by
  classical
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp hk hq
    have : Fact p.Prime := ⟨hp⟩
    have hk3 : k < 3 := by
      apply Nat.lt_of_not_ge
      intro h
      exact hq.prime_cube_not_dvd hp (pow_dvd_pow p h)
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · rw [pow_one]
      intro _ χ ψ _
      exact BoundaryAtomLocal.prime χ ψ
    · intro _ χ ψ hχ
      by_cases hp2 : p = 2
      · subst p
        exact BoundaryAtomLocal.four χ ψ
      · exact BoundaryAtomLocal.prime_square hp2 χ hχ ψ
  · intro hq
    exact (hq.ne_zero rfl).elim
  · intro _ _ χ ψ _
    exact BoundaryAtomLocal.one χ ψ
  · intro a b ha hb hab hinda hindb hq _ χ ψ hχ K hK
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    let e := ZMod.chineseRemainder hab
    obtain ⟨hχa,hχb⟩ := CharacterCRT.factors_isPrimitive hab χ hχ
    obtain ⟨A,B,hAB⟩ := BoundaryRowSpaceCRT.decompose hab χ ψ
      (fun c d => K (c,d)) hK
    have he : K = ∑ i : ZMod a × ZMod a, BoundaryAtomTensor.value hab (A i) (B i) := by
      funext cd
      simpa only [Finset.sum_apply, BoundaryAtomTensor.value] using hAB cd.1 cd.2
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply BoundaryAtomTensor.mem_generated hab χ
    · exact hinda (hq.of_dvd (a.dvd_mul_right b)) (leftFactor e χ) (leftFactor e ψ)
        hχa (A i).property
    · exact hindb (hq.of_dvd (b.dvd_mul_left a)) (rightFactor e χ) (rightFactor e ψ)
        hχb (B i).property

end DirichletWeylBound.CubeFreeBoundaryAtoms
