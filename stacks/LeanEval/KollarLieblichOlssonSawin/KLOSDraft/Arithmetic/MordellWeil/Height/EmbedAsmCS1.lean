module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedPtsBridge
public import StacksFrontier.AlgebraicGeometry.SectionProduct.Basic

set_option maxSynthPendingDepth 3

/-!
# A global section nonvanishing at the point of `Spec L`

For an invertible module `N` on `Spec L` (`L` a field) there is a global section that does not
vanish at the unique point. Used in the cube-structure / theorem-of-the-cube assembly of the
height embedding (`EmbedAsm*` files of the Mordell–Weil chain).

## Main results
* `KLOS.MordellWeil.Height.Asm.exists_global_nonvanishing` : an invertible module on `Spec L`
  has a global section nonvanishing at the closed point.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Stacks.Ample

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {L : Type u} [Field L]

theorem exists_global_nonvanishing (N : (SpecL L).Modules) [IsInvertibleModule (SpecL L) N] :
    ∃ s : Γ(N, ⊤), (Classical.arbitrary (SpecL L)) ∈ nonvanishingLocus N s := by
  obtain ⟨z, hz⟩ := Stacks.SectionProduct.exists_notMem_maximalSmul N (Classical.arbitrary (SpecL L))
  obtain ⟨W, hxW, u, rfl⟩ := TopCat.Presheaf.germ_exist N.presheaf z
  have hW : W = ⊤ := by
    ext y
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    rw [Subsingleton.elim y _]; exact hxW
  subst hW
  exact ⟨u, hz⟩

end KLOS.MordellWeil.Height.Asm
