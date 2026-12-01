module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFixedScalarExpansion
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspDivisorCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalBoundaryLaws

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFixedScalarDivisor
open Complex BoundaryScalarProjection BoundaryFixedScalarExpansion
  AllCuspGlobalCoefficient AllCuspLogPackets BinaryEpsteinGCDCoefficient
variable {q : ℕ} [NeZero q]

lemma scalar_law (χ : DirichletCharacter ℂ q) (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    HasCharacter ψ (fun cd=>ringCoefficient q (globalCoefficient χ j ψ) ![cd.2,cd.1]) := by
  intro u c d
  exact (AllCuspGlobalBoundaryLaws.laws χ j ψ).2.2 u c d

/-- The literal original cusp row and every signed divisor Fourier coefficient share one finite
expansion in atoms with the SAME actual auxiliary character, including admissible inducing pairs. -/
lemma finite_sum (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    ∃ C : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}→₀ℂ,
      (C.sum fun A z=>z•A.val)=(fun cd=>ringCoefficient q (globalCoefficient χ j ψ) ![cd.2,cd.1]) ∧
      ∀ (s : ℂ) (n : ℤ) (hn : n≠0),
        BoundaryDivisorCoefficient.value q
          (fun c d=>ringCoefficient q (globalCoefficient χ j ψ) ![d,c]) s n hn=
        C.sum (fun A z=>z*BoundaryDivisorCoefficient.value q (fun c d=>A.val (c,d)) s n hn) := by
  obtain ⟨C,hC⟩ := BoundaryFixedScalarExpansion.finite_sum χ ψ _
    (AllCuspBoundaryAtoms.mem hq χ hχ j ψ) (scalar_law χ j ψ)
  refine ⟨C,hC,?_⟩
  intro s n hn
  have h := congrArg (BoundaryDivisorCoefficient.linearMap q s n hn) hC
  simpa only [Finsupp.sum,map_sum,map_smul,smul_eq_mul,
    BoundaryDivisorCoefficient.linearMap_apply] using h.symm

/-- A nonzero original scalar component therefore has actual admissible even inducing data. -/
lemma admissible_of_nonzero (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (hne : ∃ c d,ringCoefficient q (globalCoefficient χ j ψ) ![d,c]≠0) :
    InducingPairData.Admissible χ ψ := by
  obtain ⟨C,hC,hD⟩ := finite_sum hq χ hχ j ψ
  by_contra ha
  have hz : C.sum (fun A z=>z•A.val)=0 := by
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro A hA
    exact (ha A.property.2.2).elim
  rw [hz] at hC
  obtain ⟨c,d,hcd⟩ := hne
  have h := congrFun hC (c,d)
  exact hcd h.symm

/-- Every signed Fourier divisor coefficient of a nonadmissible original component vanishes. -/
lemma divisor_eq_zero_of_not_admissible (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (ha : ¬InducingPairData.Admissible χ ψ) (s : ℂ) (n : ℤ) (hn : n≠0) :
    BoundaryDivisorCoefficient.value q
      (fun c d=>ringCoefficient q (globalCoefficient χ j ψ) ![d,c]) s n hn=0 := by
  obtain ⟨C,hC,hD⟩ := finite_sum hq χ hχ j ψ
  rw [hD]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro A hA
  exact (ha A.property.2.2).elim

end DirichletWeylBound.AllCuspFixedScalarDivisor
