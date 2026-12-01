module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeomIrr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GeomInt.Dim

set_option maxSynthPendingDepth 3

/-!
# Geometric integrality of `Z ∖ {x₀}` from the Bertini output
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.GeomInt

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- If `Z = V(I)` is geometrically irreducible of dimension `d ≥ 1`, `W` is a closed point `x₀` and
`Z ∖ W` is geometrically reduced, then `Z ∖ W` is geometrically integral. -/
theorem geomIntegral_offBase (d : ℕ) (hd : 1 ≤ d) (I W : X.IdealSheafData) (x₀ : X)
    (hWs : (W.support : Set X) = {x₀}) (hGI : GeometricallyIrreducible (I.subschemeι ≫ f))
    (hdim : topologicalKrullDim (I.support : Set X) = (d : ℕ))
    (hGR : GeometricallyReduced (Bertini.offBaseHom f I W)) :
    GeometricallyIntegral (Bertini.offBaseHom f I W) := by
  haveI : Nonempty (Bertini.offBase I W) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hsub : (I.support : Set X) ⊆ {x₀} := by
      intro x hx
      rw [← Scheme.IdealSheafData.range_subschemeι] at hx
      obtain ⟨z, rfl⟩ := hx
      by_contra hxn
      rw [← hWs] at hxn
      exact hne.false ⟨z, hxn⟩
    haveI : Subsingleton (I.support : Set X) := (Set.subsingleton_singleton.anti hsub).coe_sort
    have h0 : topologicalKrullDim (I.support : Set X) ≤ 0 :=
      topologicalKrullDim_zero_of_discreteTopology _
    rw [hdim] at h0
    have : ((d : ℕ) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := by exact_mod_cast h0
    have : d ≤ 0 := by exact_mod_cast this
    omega
  haveI := hGI
  haveI : GeometricallyIrreducible (Bertini.offBaseHom f I W) :=
    KLOS.FreshPair.geometricallyIrreducible_comp_isOpenImmersion _ (I.subschemeι ≫ f)
  haveI := hGR
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end KLOS.NicePencil.GeomInt

end
