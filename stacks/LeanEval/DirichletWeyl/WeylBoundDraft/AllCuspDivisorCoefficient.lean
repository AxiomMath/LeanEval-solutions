module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryAtoms
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomExpansion
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspDivisorCoefficient
open Complex BoundaryAtomData AllCuspGlobalCoefficient AllCuspLogPackets
  BinaryEpsteinGCDCoefficient

/-- One finite list of literal atoms expands the original cusp row and every arithmetic
Fourier coefficient simultaneously; its coefficients do not depend on s or n. -/
theorem finite_sum {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    ∃ C : {A : ZMod q × ZMod q → ℂ // Atom q χ A} →₀ ℂ,
      (C.sum fun A z => z • A.val) =
        (fun cd => ringCoefficient q (globalCoefficient χ j ψ) ![cd.2,cd.1]) ∧
      ∀ (s : ℂ) (n : ℤ) (hn : n ≠ 0),
        BoundaryDivisorCoefficient.value q
          (fun c d => ringCoefficient q (globalCoefficient χ j ψ) ![d,c]) s n hn =
        C.sum (fun A z => z * BoundaryDivisorCoefficient.value q
          (fun c d => A.val (c,d)) s n hn) := by
  obtain ⟨C,hC⟩ := BoundaryAtomExpansion.finite_sum χ _
    (AllCuspBoundaryAtoms.mem hq χ hχ j ψ)
  refine ⟨C,hC,?_⟩
  intro s n hn
  have h := congrArg (BoundaryDivisorCoefficient.linearMap q s n hn) hC
  simpa only [Finsupp.sum, map_sum, map_smul, smul_eq_mul,
    BoundaryDivisorCoefficient.linearMap_apply] using h.symm

end DirichletWeylBound.AllCuspDivisorCoefficient
