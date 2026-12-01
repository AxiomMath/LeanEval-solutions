module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Inst
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# Auxiliary facts for the projective model (copies of `Step.MobCore`, which cannot be imported
here without an import cycle)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.S16.IrrModel

attribute [local instance] KLOS.Bertini.S16.isInvertible_of_module

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

/-- A section outside `zeroLocus` is nonvanishing in the `Stacks.Ample` sense. -/
theorem notMem_zeroLocus_iff' {M : X.Modules} [IsInvertibleModule X M] (s : Γ(M, ⊤)) (x : X) :
    x ∉ zeroLocus M s ↔ x ∈ nonvanishingLocus M s := by
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  simp only [zeroLocus]
  rw [this]
  rfl

/-- If `V_m` generates at `x`, some member of `V_m` does not vanish at `x`. -/
theorem exists_sec_notMem_zeroLocus' (I : X.IdealSheafData) (m : ℤ)
    (h : GeneratesOffSupport k f I L m) (x : X) (hx : x ∈ I.support.compl) :
    ∃ t : vanishingSections k f I L m, x ∉ zeroLocus (tensorPowModule X L m) (sec t) := by
  obtain ⟨t, ht⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top
    (tensorPowModule X L m)
    (fun s : vanishingSections k f I L m => (show Γ(tensorPowModule X L m, ⊤) from
      (s : Stacks.Bertini.globalSections k f (tensorPowModule X L m)))) x (h x hx)
  refine ⟨t, (notMem_zeroLocus_iff' _ _).2 ?_⟩
  have h2 := Stacks.NonvanishingOpen.coe_nonvanishingOpen X (tensorPowModule X L m)
    (show Γ(tensorPowModule X L m, ⊤) from
      (t : Stacks.Bertini.globalSections k f (tensorPowModule X L m)))
  exact h2 ▸ ht

/-- The zero locus of a pulled-back global section is the preimage of the zero locus. -/
theorem zeroLocus_pullbackGlobalSections {Y : Scheme.{u}} (i : Y ⟶ X) (M : X.Modules)
    [IsInvertibleModule X M] [IsInvertibleModule Y ((Scheme.Modules.pullback i).obj M)]
    (s : Γ(M, ⊤)) :
    zeroLocus ((Scheme.Modules.pullback i).obj M) (pullbackGlobalSections i M s) =
      i.base ⁻¹' zeroLocus M s := by
  have h := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections i M s
  ext x
  have hx := Set.ext_iff.1 h x
  simp only [Set.mem_preimage]
  rw [← not_iff_not, notMem_zeroLocus_iff', notMem_zeroLocus_iff']
  exact hx.symm

end KLOS.Bertini.S16.IrrModel

end
