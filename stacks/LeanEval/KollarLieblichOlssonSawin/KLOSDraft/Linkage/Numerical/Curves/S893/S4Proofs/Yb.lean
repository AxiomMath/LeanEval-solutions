module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Setup

set_option maxSynthPendingDepth 3

/-!
# S4: the function `q(f)` pulled back to `D_c ∩ U`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- `Yι` lands in `U`. -/
theorem Pencil.Yι_preimage (P : Pencil L m₁) (c : C) : P.Yι c ⁻¹ᵁ P.U = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  exact (show ((Stacks.Chow.integralComponentAt c).subschemeι ⁻¹ᵁ P.U).toScheme from y).2

/-- The function `q(f)` pulled back to `D_c ∩ U`. -/
def Pencil.Yb (fC : C ⟶ Spec (.of k)) (P : Pencil L m₁) (c : C) (q : k[X]) : Γ(P.Y c, ⊤) :=
  (P.Yι c).appLE P.U ⊤ (by rw [P.Yι_preimage c]) (qf fC P q)

end KLOS.S893

end
