module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs

set_option maxSynthPendingDepth 3

/-!
# A closed regular point outside a closed set of codimension `≥ 2` (for `exists_nice_pencil`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem exists_closed_regular_not_mem' (hX : NPVar X k f) (W : Set X) (hWc : IsClosed W)
    (hWη : letI := hX.isIntegral; genericPoint X ∉ W) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ W := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  obtain ⟨S, hS, hSreg⟩ := exists_singLocus hX
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hmax : IsMax (genericPoint X) := fun b _ => genericPoint_specializes b
  have hcoh : coheight (genericPoint X) = 0 := Order.coheight_eq_zero.mpr hmax
  have hηS : genericPoint X ∉ S := fun h => by
    have := hS.2 _ h; rw [hcoh] at this; exact absurd this (by simp)
  have hne : (Sᶜ ∩ Wᶜ).Nonempty := ⟨genericPoint X, hηS, hWη⟩
  have hlc : IsLocallyClosed (Sᶜ ∩ Wᶜ) :=
    (hS.1.isOpen_compl.inter hWc.isOpen_compl).isLocallyClosed
  obtain ⟨x, ⟨hxS, hxW⟩, hxc⟩ := (jacobsonSpace_iff_locallyClosed.mp ‹_›) _ hne hlc
  exact ⟨x, hxc, by_contra fun h => hxS (hSreg x h), hxW⟩

theorem exists_closed_regular_not_mem (hX : NPVar X k f) (W : Set X) (hW : IsCodimTwo W) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ IsRegularLocalRing (X.presheaf.stalk x) ∧ x ∉ W := by
  haveI := hX.isIntegral
  refine exists_closed_regular_not_mem' hX W hW.1 fun h => ?_
  have hmax : IsMax (genericPoint X) := fun b _ => genericPoint_specializes b
  have hcoh : coheight (genericPoint X) = 0 := Order.coheight_eq_zero.mpr hmax
  have := hW.2 _ h; rw [hcoh] at this; exact absurd this (by simp)

end KLOS.NicePencil

end
