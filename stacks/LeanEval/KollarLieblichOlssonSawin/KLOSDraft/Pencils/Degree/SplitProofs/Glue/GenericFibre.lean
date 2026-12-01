module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Field

set_option maxSynthPendingDepth 3

/-!
# The fibre over the generic point of a locally quasi-finite dominant morphism (glue)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace

universe u

namespace KLOS

namespace Split

/-- The fibre of a locally quasi-finite dominant morphism over the generic point is the generic
point. -/
theorem eq_genericPoint_of_map_eq {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    [LocallyQuasiFinite π] (hdom : π (genericPoint Y) = genericPoint X) {c : Y}
    (hc : π c = genericPoint X) : c = genericPoint Y := by
  have hd : _root_.IsDiscrete (π ⁻¹' {genericPoint X}) := π.isDiscrete_preimage_singleton _
  haveI : DiscreteTopology (π ⁻¹' {genericPoint X}) := hd.1
  have hsp : (⟨genericPoint Y, Set.mem_singleton_iff.2 hdom⟩ : π ⁻¹' {genericPoint X}) ⤳
      ⟨c, Set.mem_singleton_iff.2 hc⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes c)
  exact congrArg Subtype.val (hsp.eq).symm

/-- Shrinking the base so that the preimage lies in a given affine open `W` containing the generic
point of `Y`. -/
theorem exists_preimage_le {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] (π : Y ⟶ X)
    [LocallyQuasiFinite π] [QuasiCompact π] (hdom : π (genericPoint Y) = genericPoint X)
    (U₀ : X.Opens) (hU₀ : IsAffineOpen U₀) (W : Y.Opens) (hW : W ≤ π ⁻¹ᵁ U₀)
    (hWg : genericPoint Y ∈ W) (hxU : genericPoint X ∈ U₀) :
    ∃ U' : X.Opens, U' ≤ U₀ ∧ genericPoint X ∈ U' ∧ π ⁻¹ᵁ U' ≤ W := by
  obtain ⟨T, hT⟩ : ∃ T : Y.Opens, T = π ⁻¹ᵁ U₀ := ⟨_, rfl⟩
  haveI : CompactSpace T := isCompact_iff_compactSpace.1 (by
    rw [hT]; exact QuasiCompact.isCompact_preimage (f := π) (U₀ : Set X) U₀.isOpen hU₀.isCompact)
  haveI : IsLocallyNoetherian (T : Scheme) := inferInstance
  haveI : IsNoetherian (T : Scheme) := ⟨⟩
  haveI : NoetherianSpace T := inferInstance
  haveI : QuasiSober (T : Scheme) := inferInstance
  haveI : QuasiSober T := inferInstanceAs (QuasiSober (T : Scheme))
  haveI : Nonempty T := ⟨⟨genericPoint Y, by rw [hT]; simpa [hdom] using hxU⟩⟩
  let Zt : Set T := {y | y.1 ∉ W}
  have hZt : IsClosed Zt := by
    have : IsClosed ((W : Set Y)ᶜ) := W.isOpen.isClosed_compl
    exact this.preimage continuous_subtype_val
  obtain ⟨S, hSfin, hSc, hSirr, hSeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZt
  have hgen : ∀ t : Set T, ∃ z : T, t ∈ S → IsGenericPoint z t := fun t => by
    by_cases ht : t ∈ S
    · obtain ⟨z, hz⟩ := QuasiSober.sober (α := T) (hSirr t ht) (hSc t ht)
      exact ⟨z, fun _ => hz⟩
    · obtain ⟨z0⟩ := ‹Nonempty T›
      exact ⟨z0, fun h => absurd h ht⟩
  choose z hz using hgen
  have hzW : ∀ t ∈ S, (z t).1 ∉ W := fun t ht => by
    have : z t ∈ Zt := by
      rw [hSeq]
      exact Set.mem_sUnion.2 ⟨t, ht, (hz t ht).mem⟩
    exact this
  have hz_ne : ∀ t ∈ S, π (z t).1 ≠ genericPoint X := fun t ht h =>
    hzW t ht (eq_genericPoint_of_map_eq π hdom h ▸ hWg)
  let C : Set X := ⋃ t ∈ S, closure {π (z t).1}
  have hCc : IsClosed C := hSfin.isClosed_biUnion fun t _ => isClosed_closure
  have hηC : genericPoint X ∉ C := by
    intro h
    obtain ⟨t, ht, hmem⟩ := Set.mem_iUnion₂.1 h
    have : π (z t).1 ⤳ genericPoint X := specializes_iff_mem_closure.2 hmem
    exact hz_ne t ht ((genericPoint_specializes _).antisymm this).eq.symm
  refine ⟨U₀ ⊓ ⟨Cᶜ, hCc.isOpen_compl⟩, inf_le_left, ⟨hxU, hηC⟩, fun y hy => ?_⟩
  by_contra hyW
  have hyT : y ∈ T := by
    rw [hT]; exact (inf_le_left : U₀ ⊓ ⟨Cᶜ, hCc.isOpen_compl⟩ ≤ U₀) hy
  have hyZ : (⟨y, hyT⟩ : T) ∈ Zt := hyW
  rw [hSeq] at hyZ
  obtain ⟨t, ht, hyt⟩ := Set.mem_sUnion.1 hyZ
  have hcl : (⟨y, hyT⟩ : T) ∈ closure {z t} := by
    rw [(hz t ht).def]; exact hyt
  have hfc : Continuous (fun p : T => π p.1) := π.continuous.comp continuous_subtype_val
  have himg : (fun p : T => π p.1) ⟨y, hyT⟩ ∈ closure {π (z t).1} :=
    map_mem_closure (f := fun p : T => π p.1) hfc hcl
      (by intro a ha; rw [Set.mem_singleton_iff.1 ha]; rfl)
  have hyU' : π y ∈ ((U₀ ⊓ ⟨Cᶜ, hCc.isOpen_compl⟩ : X.Opens) : Set X) := hy
  exact hyU'.2 (Set.mem_iUnion₂.2 ⟨t, ht, himg⟩)

end Split
