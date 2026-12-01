module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFamilyDivisors

set_option maxSynthPendingDepth 3

/-!
# Sections vanishing at a point, as a subspace of `L κ E`

For a sheaf model `Mo` of `𝒪(E)` and `x : X`, `Mo.vanishAt x` is the `κ`-subspace of `f ∈ L κ E`
whose section `e f` vanishes at `x` (its germ lies in `𝔪_x · M_x`); for `f ≠ 0` this is
`x ∈ Supp (div f + E)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The identification `e : L κ E ≃ Γ(M, ⊤)` as a `κ`-linear isomorphism onto the `κ`-module of global
sections. -/
def SheafModel.eLin (Mo : SheafModel S E) : L κ E ≃ₗ[κ] Stacks.Bertini.globalSections κ S.g Mo.M :=
  { Mo.e with map_smul' := fun c f => Mo.e_smul c f }

/-- The subspace of sections of `𝒪(E)` vanishing at `x`. -/
def SheafModel.vanishAt (Mo : SheafModel S E) (x : X) : Submodule κ (L κ E) where
  carrier := {f | (Mo.M.presheaf.Γgerm x).hom (Mo.e f) ∈ Stacks.ModuleStalk.maximalSmul Mo.M x}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_setOf_eq, map_add] at hf hg ⊢
    exact Submodule.add_mem _ hf hg
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_setOf_eq] at hf ⊢
    rw [Mo.e_smul, Stacks.ModuleStalk.Γgerm_smul]
    exact Submodule.smul_mem _ _ hf

theorem SheafModel.mem_vanishAt_iff_germ (Mo : SheafModel S E) (x : X) (f : L κ E) :
    f ∈ Mo.vanishAt x ↔
      (Mo.M.presheaf.Γgerm x).hom (Mo.e f) ∈ Stacks.ModuleStalk.maximalSmul Mo.M x :=
  Iff.rfl

theorem SheafModel.mem_vanishAt_iff (Mo : SheafModel S E) (x : X) (f : L κ E) :
    f ∈ Mo.vanishAt x ↔ x ∉ Stacks.Ample.nonvanishingLocus Mo.M (Mo.e f) := by
  simp [SheafModel.vanishAt, Stacks.Ample.mem_nonvanishingLocus_iff]

theorem SheafModel.mem_vanishAt_iff_mem_supp (Mo : SheafModel S E) (x : X) {f : L κ E}
    (hf : f ≠ 0) : f ∈ Mo.vanishAt x ↔ x ∈ (divisorOf (f : X.functionField) + E).supp := by
  rw [mem_vanishAt_iff, ← Mo.support_eq f hf, mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme]
  simp

end KLOS

end
