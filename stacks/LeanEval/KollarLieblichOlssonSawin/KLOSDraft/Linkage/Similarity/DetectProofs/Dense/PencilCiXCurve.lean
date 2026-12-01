module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The curve `D_x ∩ S` has a generic point which is a codimension-one point of the surface

If `ι : Zs ⟶ X` is a closed immersion of an integral surface (`dim Zs = 2`, locally of finite type
over a field) and `C = closure {x} ∩ ι(Zs)` is nonempty irreducible with `dim C + 1 = dim ι(Zs)`,
then `C = ι '' closure {w}` for a codimension-one point `w` of `Zs` (dimension formula).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Topology

universe u

namespace KLOS.Lsim.Dense.CiX

theorem topologicalKrullDim_image_isEmbedding {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {φ : A → B} (hφ : IsEmbedding φ) (Z : Set A) :
    topologicalKrullDim (φ '' Z) = topologicalKrullDim Z := by
  refine (IsHomeomorph.topologicalKrullDim_eq ((Set.mapsTo_image φ Z).restrict φ Z (φ '' Z))
    ?_).symm
  rw [isHomeomorph_iff_isEmbedding_surjective]
  refine ⟨hφ.restrict _, ?_⟩
  rintro ⟨_, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

theorem eq_one_of_add_one_eq_two (t : WithBot ℕ∞) (h : t + 1 = 2) : t = 1 := by
  induction t using WithBot.recBotCoe with
  | bot => simp at h
  | coe t =>
    have h' : t + 1 = 2 := by
      have : ((t + 1 : ℕ∞) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add, WithBot.coe_one]; exact h
      exact WithBot.coe_injective this
    induction t using ENat.recTopCoe with
    | top => simp at h'
    | coe n =>
      have : n + 1 = 2 := by exact_mod_cast h'
      have : n = 1 := by omega
      subst this; rfl

theorem topologicalKrullDim_range {X Zs : Scheme.{u}} (ι : Zs ⟶ X) [IsClosedImmersion ι] :
    topologicalKrullDim ↥(Set.range ι) = topologicalKrullDim Zs := by
  rw [← Set.image_univ, topologicalKrullDim_image_isEmbedding ι.isClosedEmbedding.isEmbedding]
  exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Zs).isHomeomorph)

theorem exists_codimOne_curve {X Zs : Scheme.{u}} [IsIntegral Zs] {k : Type u} [Field k]
    (g : Zs ⟶ Spec (.of k)) [LocallyOfFiniteType g] (ι : Zs ⟶ X) [IsClosedImmersion ι]
    (hdim : topologicalKrullDim Zs = 2) (x : X)
    (hirr : IsIrreducible (closure {x} ∩ Set.range ι))
    (hd : topologicalKrullDim ↥(closure {x} ∩ Set.range ι) + 1 =
      topologicalKrullDim ↥(Set.range ι)) :
    ∃ w : KLOS.CodimOne Zs, ι '' closure {w.1} = closure {x} ∩ Set.range ι := by
  have hSc : IsClosed (closure {x} ∩ Set.range ι) :=
    isClosed_closure.inter ι.isClosedEmbedding.isClosed_range
  obtain ⟨b, hb⟩ := QuasiSober.sober hirr hSc
  obtain ⟨wb, hwb⟩ := hb.mem.2
  have himg : ι '' closure {wb} = closure {x} ∩ Set.range ι := by
    rw [← ι.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous ι.continuous,
      Set.image_singleton, hwb]
    exact hb.def
  rw [topologicalKrullDim_range, hdim] at hd
  have hC := eq_one_of_add_one_eq_two _ hd
  rw [← himg, topologicalKrullDim_image_isEmbedding ι.isClosedEmbedding.isEmbedding,
    topologicalKrullDim_closure_singleton_eq_height] at hC
  have hh : height wb = 1 := by
    have : ((height wb : ℕ∞) : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := hC
    exact WithBot.coe_injective this
  have hf := KLOS.height_add_coheight_eq (f := g) wb
  rw [hdim, hh] at hf
  refine ⟨⟨wb, ?_⟩, himg⟩
  have h2 : (2 : ℕ∞) = 1 + coheight wb := by
    have h2 : ((2 : ℕ∞) : WithBot ℕ∞) = ((1 + coheight wb : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_add, WithBot.coe_one]; exact hf
    exact WithBot.coe_injective h2
  generalize coheight wb = c' at h2 ⊢
  induction c' using ENat.recTopCoe with
  | top => simp at h2
  | coe m =>
    have : 2 = 1 + m := by exact_mod_cast h2
    have : m = 1 := by omega
    subst this; rfl

end KLOS.Lsim.Dense.CiX

end
