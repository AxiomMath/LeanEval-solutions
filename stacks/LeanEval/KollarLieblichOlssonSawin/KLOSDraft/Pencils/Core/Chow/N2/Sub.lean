module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Second
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# N2: the integral closed subscheme `V` with generic point `ξ`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Topology

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

/-- The scheme `V` (reduced induced structure on `closure {ξ}`). -/
abbrev Vs : Scheme.{u} := (Stacks.Chow.integralComponentAt m.ξ).subscheme

/-- The closed immersion `V ↪ X ×_k Z`. -/
abbrev ιV : m.Vs ⟶ fprod f m.fam.g := (Stacks.Chow.integralComponentAt m.ξ).subschemeι

instance : IsIntegral m.Vs := Stacks.Chow.isIntegral_integralComponentAt m.ξ

instance : IsClosedImmersion m.ιV := inferInstance

theorem range_ιV : Set.range m.ιV = m.V := by
  rw [ιV, Scheme.IdealSheafData.range_subschemeι]
  exact Stacks.Chow.coe_support_integralComponentAt m.ξ

theorem ιV_injective : Function.Injective m.ιV := m.ιV.isClosedEmbedding.injective

theorem dim_Vs : topologicalKrullDim m.Vs = topologicalKrullDim m.V := by
  have h := m.ιV.isClosedEmbedding.isEmbedding
  have := (h.toHomeomorph).isHomeomorph.topologicalKrullDim_eq
  rw [m.range_ιV] at this
  exact this

end KLOS.Chow.MinimalFamily

end
