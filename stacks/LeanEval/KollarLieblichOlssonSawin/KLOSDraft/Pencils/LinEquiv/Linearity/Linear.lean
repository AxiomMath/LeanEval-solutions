module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Residue

set_option maxSynthPendingDepth 3

/-!
# E10 / book 6.5.4 (3): a rational pencil with a `k`-rational vertical divisor is linear
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem isLinearPencil_of_isKRational_aux (hN : IsNormalScheme X) (h2 : (2 : k) ≠ 0) :
    letI := functionFieldAlgebra f
    ∀ F : IntermediateField k X.functionField, IsRationalPencil F →
      ∀ y : CodimOne X, IsKRational F y → IsLinearPencil F := by
  intro F hrat y hK
  letI := functionFieldAlgebra f
  obtain ⟨a, b, x, y', ha, hb, hx, h, hF⟩ := hrat
  have hxF : x ∈ F := hF ▸ IntermediateField.subset_adjoin _ _ (by simp)
  have hyF : y' ∈ F := hF ▸ IntermediateField.subset_adjoin _ _ (by simp)
  have hk : ∀ c : k, algebraMap k X.functionField c ∈ pencilRing F y.1 := fun c =>
    ⟨F.algebraMap_mem c, algebraMap_mem_range_stalk f c y.1⟩
  have hRF : ((pencilRing F y.1 : Subring X.functionField) : Set X.functionField) ⊆ F :=
    fun z hz => hz.1
  have hval : ∀ z ∈ F, z ≠ 0 → z ∈ pencilRing F y.1 ∨ z⁻¹ ∈ pencilRing F y.1 := by
    intro z hz hz0
    rcases stalk_valuation hN y z hz0 with h1 | h1
    · exact Or.inl ⟨hz, h1⟩
    · exact Or.inr ⟨(show z⁻¹ ∈ F from inv_mem hz), h1⟩
  have hres : ∀ r ∈ pencilRing F y.1, ∃ c : k, InMax (pencilRing F y.1) (r - algebraMap k _ c) := by
    intro r hr
    obtain ⟨c, hc⟩ := hK r hr
    exact ⟨c, sub_mem hr (hk c), fun u hu hu1 => hc ⟨u, hu, hu1⟩⟩
  rcases conic_point_of_place ha hb hRF hk hval hres hxF hyF hx h with ⟨x0, y0, hp⟩ | ⟨c, hc⟩
  · obtain ⟨t, ht, he⟩ := conic_adjoin_of_pt ha hb h2 hx h x0 y0 hp
    exact ⟨t, ht, hF.trans he⟩
  · obtain ⟨t, ht, he⟩ := conic_adjoin_of_c ha hb h2 hx h c hc
    exact ⟨t, ht, hF.trans he⟩

end KLOS

end
