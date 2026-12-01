module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleNormalForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFixedScalarExpansion
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeBoundaryAtoms
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryRowCompatibleExpansion
open Complex BoundaryFixedScalarExpansion BoundaryCompatibleNormalForm

/-- Every row in the exact odd cube-free boundary subspace has one finite expansion
in actual fixed-character compatible atoms, independent of Fourier/Mellin parameters. -/
theorem finite_sum {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (ho : Odd q)
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (K : ZMod q × ZMod q → ℂ) (hK : K ∈ BoundaryRowSpace.space χ ψ) :
    ∃ C : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}→₀ℂ,
      (C.sum fun A z=>z•A.val)=K ∧
      (∀ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}, HasForm χ A.val) ∧
      ∀ (s : ℂ) (n : ℤ) (hn : n≠0),
        BoundaryDivisorCoefficient.value q (fun c d=>K (c,d)) s n hn=
        C.sum (fun A z=>z*BoundaryDivisorCoefficient.value q (fun c d=>A.val (c,d)) s n hn) := by
  obtain ⟨C,hC⟩ := BoundaryFixedScalarExpansion.finite_sum χ ψ K
    (CubeFreeBoundaryAtoms.generated q hq χ ψ hχ hK) (fun u c d => hK.2.2 u c d)
  refine ⟨C,hC,fun A => of_atom A.property.1 ho,?_⟩
  intro s n hn
  have hh := congrArg (BoundaryDivisorCoefficient.linearMap q s n hn) hC
  simpa only [Finsupp.sum,map_sum,map_smul,smul_eq_mul,
    BoundaryDivisorCoefficient.linearMap_apply] using hh.symm

end DirichletWeylBound.BoundaryRowCompatibleExpansion
