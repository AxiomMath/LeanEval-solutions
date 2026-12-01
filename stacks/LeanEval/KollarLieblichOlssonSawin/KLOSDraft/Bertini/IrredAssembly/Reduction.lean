module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.Assemble

set_option maxSynthPendingDepth 3

/-!
# Reduction of 10.1.14 to a three-dimensional subsystem (L2)

Given a nonzero polynomial `G` on `V` we find a three-dimensional mobile subsystem
`V₃ ⊆ V` with `ImageDimGE 2` and a member `s₁ ∈ V₃` with `G(s₁) ≠ 0`, apply
`bertini_irreducible_dim3` to `V₃` and pick a member of `V₃` in the intersection of two dense opens.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem exists_irreducible_member [CharZero k] [IsAlgClosed k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hV : IsMobile V) (hdim : ImageDimGE 2 V)
    (G : MvPolynomial (Fin (Module.finrank k V)) k) (hG : G ≠ 0) :
    ∃ s : V, MvPolynomial.eval (coords s) G ≠ 0 ∧ IsIrreducible (locus s) :=
  Red.exists_irreducible_member_aux f V hV hdim G hG

end KLOS.Bertini

end
