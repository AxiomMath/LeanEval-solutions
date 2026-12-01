module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingMap

set_option maxSynthPendingDepth 3

/-!
# The section ring `R(D) = ⊕_m L(mD) T^m` of a divisor (KLOS N4.2.7)

`KLOS.secFamily κ D m = L κ (m • D)` (as an additive subgroup of `K(X)`) is a graded family
(`GradedFamily`), so `KLOS.SectionRing κ D := SecRing (secFamily κ D)` is a graded ring.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable (κ : Type u) [Field κ] [Algebra κ X.functionField] (D : Div X)

/-- `m ↦ L(mD)` as additive subgroups of the function field. -/
def secFamily : ℕ → AddSubgroup X.functionField := fun m => (L κ (m • D)).toAddSubgroup

theorem mem_secFamily {m : ℕ} {f : X.functionField} : f ∈ secFamily κ D m ↔ f ∈ L κ (m • D) :=
  Iff.rfl

theorem one_mem_L_zero_smul : (1 : X.functionField) ∈ L κ ((0 : ℕ) • D) := by
  rw [zero_smul]; exact one_mem_L_zero κ

instance : GradedFamily (secFamily κ D) where
  one_mem := one_mem_L_zero_smul κ D
  mul_mem {i j a b} ha hb := by
    have := mul_mem_L κ ha hb
    rwa [← add_smul] at this

/-- The section ring `⊕_m L(mD) T^m ⊆ K(X)[T]`. -/
abbrev SectionRing : Subring (Polynomial X.functionField) := SecRing (secFamily κ D)

end KLOS

end
