module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ConnProofs.DimDrop.IntegralDrop
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# Transferring the dimension drop from an integral component to the ambient scheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow Opposite Topology

universe u

namespace KLOS.Bertini.Conn

theorem dim_le_of_isEmbedding_of_range_subset {A B Y : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Y] {a : A → Y} {b : B → Y} (ha : IsEmbedding a)
    (hb : IsEmbedding b) (h : Set.range a ⊆ Set.range b) :
    topologicalKrullDim A ≤ topologicalKrullDim B := by
  choose φ hφ using fun x : A => h ⟨x, rfl⟩
  have hcomp : b ∘ φ = a := funext hφ
  have hc : Continuous φ := hb.continuous_iff.2 (by rw [hcomp]; exact ha.continuous)
  have hind : IsInducing φ :=
    IsInducing.of_comp hc hb.continuous (by rw [hcomp]; exact ha.isInducing)
  exact hind.topologicalKrullDim_le

variable {K : Type u} [Field K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K)) [IsProper g]

include g

/-- The transfer: an integral closed subscheme `closure {x}` of positive dimension, contained
in `Z`, has dimension at most one more than that of `Z ∩ Z(s)`. -/
theorem dim_integralComponent_le (Z : Y.IdealSheafData) (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] (hL : Scheme.Modules.IsAmple Y L) (s : Γ(L, ⊤))
    (x : Y) (hx : closure ({x} : Set Y) ⊆ (Z.support : Set Y))
    (hpos : ¬ topologicalKrullDim (integralComponentAt x).subscheme ≤ 0) :
    topologicalKrullDim (integralComponentAt x).subscheme ≤
      topologicalKrullDim (Z ⊔ zeroSchemeOfSection Y L s).subscheme + 1 := by
  haveI := isIntegral_integralComponentAt x
  set ι := (integralComponentAt x).subschemeι with hι
  haveI : IsProper (ι ≫ g) := inferInstance
  have hL' := isAmple_pullback_of_isAffineHom ι L hL
  refine (dim_le_dim_zeroScheme_add_one (ι ≫ g) ((Scheme.Modules.pullback ι).obj L) hL'
    (AlgebraicGeometry.pullbackGlobalSections ι L s) hpos).trans ?_
  gcongr
  set W := Z ⊔ zeroSchemeOfSection Y L s
  set Z' := zeroSchemeOfSection (integralComponentAt x).subscheme ((Scheme.Modules.pullback ι).obj L)
    (AlgebraicGeometry.pullbackGlobalSections ι L s)
  have ha : IsEmbedding (Z'.subschemeι ≫ ι) :=
    (IsClosedImmersion.isClosedEmbedding (Z'.subschemeι ≫ ι)).isEmbedding
  have hb : IsEmbedding W.subschemeι :=
    (IsClosedImmersion.isClosedEmbedding W.subschemeι).isEmbedding
  refine dim_le_of_isEmbedding_of_range_subset ha hb ?_
  rw [Scheme.IdealSheafData.range_subschemeι]
  rintro _ ⟨z, rfl⟩
  have h1 : (Z'.subschemeι ≫ ι).base z ∈ closure ({x} : Set Y) := by
    rw [← coe_support_integralComponentAt, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨_, rfl⟩
  have h2 : (Z'.subschemeι ≫ ι).base z ∈ (zeroSchemeOfSection Y L s).support := by
    have : Z'.subschemeι.base z ∈ (Z'.support : Set _) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨_, rfl⟩
    have h3 := support_zeroSchemeOfSection_pullback ι L s
    rw [h3] at this
    exact this
  show _ ∈ (W.support : Set Y)
  rw [Scheme.IdealSheafData.support_sup]
  exact ⟨hx h1, h2⟩

end KLOS.Bertini.Conn
