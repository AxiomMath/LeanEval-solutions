module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# Nonvanishing sections from generation off the support
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Step

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- A section outside `zeroLocus` is nonvanishing in the `Stacks.Ample` sense. -/
theorem notMem_zeroLocus_iff {M : X.Modules} [IsInvertibleModule X M] (s : Γ(M, ⊤)) (x : X) :
    x ∉ zeroLocus M s ↔ x ∈ nonvanishingLocus M s := by
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  simp only [zeroLocus]
  rw [this]
  rfl

/-- If `V_m` generates at `x`, some member of `V_m` does not vanish at `x`. -/
theorem exists_sec_notMem_zeroLocus (I : X.IdealSheafData) (m : ℤ)
    (h : GeneratesOffSupport k f I L m) (x : X) (hx : x ∈ I.support.compl) :
    ∃ t : vanishingSections k f I L m, x ∉ zeroLocus (tensorPowModule X L m) (sec t) := by
  obtain ⟨t, ht⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
    (tensorPowModule X L m)
    (fun s : vanishingSections k f I L m => (show Γ(tensorPowModule X L m, ⊤) from
      (s : Stacks.Bertini.globalSections k f (tensorPowModule X L m)))) x (h x hx)
  refine ⟨t, (notMem_zeroLocus_iff _ _).2 ?_⟩
  have h2 := Stacks.NonvanishingOpen.coe_nonvanishingOpen X (tensorPowModule X L m)
    (show Γ(tensorPowModule X L m, ⊤) from
      (t : Stacks.Bertini.globalSections k f (tensorPowModule X L m)))
  exact h2 ▸ ht

end KLOS.Bertini.Step

end
