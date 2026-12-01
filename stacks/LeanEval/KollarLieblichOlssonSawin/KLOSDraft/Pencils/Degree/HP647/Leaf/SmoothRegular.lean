module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus
public import StacksFrontier.AlgebraicGeometry.Curves.NodalDichotomy

set_option maxSynthPendingDepth 3

/-!
# Smooth locus = regular locus (perfect field), and codimension-one points of a normal scheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.HP647.Leaf

theorem mem_smoothLocus_iff_regular {k : Type u} [Field k] [PerfectField k] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] (y : Y) :
    y ∈ g.smoothLocus ↔ IsRegularLocalRing (Y.presheaf.stalk y) := by
  have h := AlgebraicGeometry.smoothAt_locus_eq_regular_locus k g
  have h1 : y ∈ g.smoothLocus ↔ InfinitesimalLifting.SmoothAt g y :=
    ⟨fun hy => InfinitesimalLifting.formallySmooth_stalkMap_smoothAt g y
        (Scheme.Hom.mem_smoothLocus.1 hy),
      fun hy => Scheme.Hom.mem_smoothLocus.2
        (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap g y hy)⟩
  rw [h1]
  exact Set.ext_iff.1 h y

/-- A point of height one on a normal locally Noetherian scheme has a regular local ring. -/
theorem isRegularLocalRing_of_coheight_one {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    {y : Y} (hy : coheight y = 1) : IsRegularLocalRing (Y.presheaf.stalk y) := by
  have h := ((KLOS.Bertini.isNormal_iff_isR1_and_isS2 Y).1 inferInstance).1 y
  apply h
  rw [ringKrullDim_stalk_eq_coheight, hy]
  simp

end KLOS.HP647.Leaf

end
