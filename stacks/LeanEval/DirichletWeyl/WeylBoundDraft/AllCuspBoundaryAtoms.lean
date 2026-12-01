module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeBoundaryAtoms
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryRowSpace

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AllCuspBoundaryAtoms

open Complex AllCuspGlobalCoefficient AllCuspLogPackets BinaryEpsteinGCDCoefficient

/-- The original projected coefficient at every primitive cube-free conductor is in the
span of the literal local boundary atoms and their canonical CRT tensors. -/
theorem mem {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    (fun cd : ZMod q × ZMod q => ringCoefficient q (globalCoefficient χ j ψ) ![cd.2,cd.1]) ∈
      BoundaryAtomData.generated χ :=
  CubeFreeBoundaryAtoms.generated q hq χ ψ hχ (AllCuspBoundaryRowSpace.mem χ j ψ)

end DirichletWeylBound.AllCuspBoundaryAtoms
