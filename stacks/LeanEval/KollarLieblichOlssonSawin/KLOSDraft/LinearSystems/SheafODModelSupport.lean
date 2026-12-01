module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModelLocus
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# The zero scheme of a section of `𝒪(D)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

theorem zeroScheme_support_od {D : Div X} (hD : D.IsLocPrincipal) (s : Γ(OD D, ⊤))
    (hs : odSecVal D s ≠ 0) :
    haveI := OD_isInvertible hD
    (zeroScheme X (OD D) s).support = (divisorOf (odSecVal D s) + D).supp := by
  haveI := OD_isInvertible hD
  haveI := OD_isInvertibleModule hD
  have hev : (Stacks.SheafOfModules.sectionsOfTop (OD D) s).eval (op ⊤) = s :=
    odRes_self D (show odGroup D ⊤ from s)
  have hs' : (Stacks.SheafOfModules.sectionsOfTop (OD D) s).eval (op ⊤) ≠ 0 := by
    rw [hev]
    intro h0
    apply hs
    have : s = 0 := h0
    rw [this]; rfl
  have h1 := nonvanishingLocus_eq_compl_supportSet_zeroScheme (OD D)
    (Stacks.SheafOfModules.sectionsOfTop (OD D) s) hs'
  ext z
  have h2 := mem_nonvanishingLocus_od_iff hD s hs z
  have h3 : Stacks.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) (OD D)
      (Stacks.SheafOfModules.sectionsOfTop (OD D) s) = Stacks.Ample.nonvanishingLocus (OD D) s :=
    Stacks.AmpleBridge.nonvanishingLocus_sectionsOfTop _ s
  rw [h3, hev] at h1
  have h4 : z ∈ ((zeroScheme X (OD D) s).support : Set X) ↔
      z ∉ Stacks.Ample.nonvanishingLocus (OD D) s := by
    rw [h1]; exact not_not.symm
  rw [h4, h2]
  simp

end KLOS

end
