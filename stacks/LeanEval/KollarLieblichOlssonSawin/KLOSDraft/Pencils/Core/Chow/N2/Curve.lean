module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Birational

set_option maxSynthPendingDepth 3

/-!
# N2.8 (part 1): the curve `C = Z₂` and the map `π : V → C`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Topology

universe u

namespace KLOS.Chow.MinimalFamily

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} {d : ℕ} (m : MinimalFamily f d)

/-- The scheme `C` (reduced induced structure on `Z₂ ⊆ Z`). -/
abbrev Cs : Scheme.{u} := (Stacks.Chow.integralComponentAt (pullback.snd f m.fam.g m.ξ)).subscheme

/-- The closed immersion `C ↪ Z`. -/
abbrev ιC : m.Cs ⟶ m.fam.Z :=
  (Stacks.Chow.integralComponentAt (pullback.snd f m.fam.g m.ξ)).subschemeι

instance : IsIntegral m.Cs := Stacks.Chow.isIntegral_integralComponentAt _

theorem range_ιC : Set.range m.ιC = m.Z₂ := by
  rw [ιC, Scheme.IdealSheafData.range_subschemeι]
  exact Stacks.Chow.coe_support_integralComponentAt _

theorem ιC_injective : Function.Injective m.ιC := m.ιC.isClosedEmbedding.injective

theorem dim_Cs : topologicalKrullDim m.Cs = topologicalKrullDim m.Z₂ := by
  have h := m.ιC.isClosedEmbedding.isEmbedding
  have := (h.toHomeomorph).isHomeomorph.topologicalKrullDim_eq
  rw [m.range_ιC] at this
  exact this

theorem exists_lift : ∃ π : m.Vs ⟶ m.Cs, π ≫ m.ιC = m.ιV ≫ pullback.snd f m.fam.g := by
  refine (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support _ _).2 ?_
  rintro _ ⟨y, rfl⟩
  rw [Scheme.Hom.comp_apply]
  have : m.ιV y ∈ m.V := m.range_ιV ▸ ⟨y, rfl⟩
  show pullback.snd f m.fam.g (m.ιV y) ∈
    ((Stacks.Chow.integralComponentAt (pullback.snd f m.fam.g m.ξ)).support : Set m.fam.Z)
  rw [Stacks.Chow.coe_support_integralComponentAt, ← m.closure_image_snd_V]
  exact subset_closure ⟨_, this, rfl⟩

/-- The map `π : V → C`. -/
def π : m.Vs ⟶ m.Cs := m.exists_lift.choose

theorem π_ιC : m.π ≫ m.ιC = m.ιV ≫ pullback.snd f m.fam.g := m.exists_lift.choose_spec

theorem ιC_π (y : m.Vs) : m.ιC (m.π y) = pullback.snd f m.fam.g (m.ιV y) := by
  rw [← Scheme.Hom.comp_apply, m.π_ιC, Scheme.Hom.comp_apply]

instance [IsProper f] : IsProper m.π := by
  haveI : IsProper (m.π ≫ m.ιC) := by
    rw [m.π_ιC]
    haveI : IsProper m.ιV := inferInstance
    infer_instance
  exact IsProper.of_comp m.π m.ιC

end KLOS.Chow.MinimalFamily

end
