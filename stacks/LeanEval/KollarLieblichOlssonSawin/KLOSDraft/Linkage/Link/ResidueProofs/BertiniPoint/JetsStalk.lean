module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic

set_option maxSynthPendingDepth 3

/-!
# The stalk of the reduced ideal of a finite set of closed points

For a finite set `P` of closed points and `p₀ ∈ P`, the stalk at `p₀` of `redIdeal P` is the
maximal ideal of `𝒪_{X,p₀}`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace KLOS.Link.Res.BP

theorem bpJet_stalk_redIdeal {X : Scheme.{u}} (P : Set X) (hPf : P.Finite)
    (hPc : ∀ x ∈ P, IsClosed {x}) (p₀ : X) (hp₀ : p₀ ∈ P) :
    IdealSheafData.stalk (KLOS.Link.redIdeal P) p₀ = maximalIdeal (X.presheaf.stalk p₀) := by
  have hPcl : IsClosed P := by
    have : P = ⋃ x ∈ P, {x} := (Set.biUnion_of_singleton _).symm
    rw [this]
    exact hPf.isClosed_biUnion hPc
  have hQ : IsClosed (P \ {p₀}) := by
    have : P \ {p₀} = ⋃ x ∈ P \ {p₀}, {x} := (Set.biUnion_of_singleton _).symm
    rw [this]
    exact (hPf.diff).isClosed_biUnion fun x hx => hPc x hx.1
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUsub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show p₀ ∈ (P \ {p₀})ᶜ from fun h => h.2 rfl) hQ.isOpen_compl
  replace hU : IsAffineOpen U := hU
  have hUP : ∀ y ∈ P, y ∈ U → y = p₀ := by
    intro y hyP hyU
    by_contra hne
    exact hUsub hyU ⟨hyP, hne⟩
  rw [IdealSheafData.stalk_eq_map_germ _ p₀ ⟨U, hU⟩ hxU]
  have hid : ((KLOS.Link.redIdeal P).ideal ⟨U, hU⟩) = (hU.primeIdealOf ⟨p₀, hxU⟩).asIdeal := by
    unfold KLOS.Link.redIdeal
    simp only [Scheme.IdealSheafData.vanishingIdeal_ideal, TopologicalSpace.Closeds.coe_mk,
      hPcl.closure_eq]
    have : hU.fromSpec ⁻¹' P = {hU.primeIdealOf ⟨p₀, hxU⟩} := by
      ext 𝔭
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have hmem : hU.fromSpec 𝔭 ∈ (U : Set X) := by
          rw [← hU.range_fromSpec]; exact ⟨𝔭, rfl⟩
        have h1 : hU.fromSpec 𝔭 = p₀ := hUP _ h hmem
        exact hU.fromSpec.isOpenEmbedding.injective (h1.trans (hU.fromSpec_primeIdealOf ⟨p₀, hxU⟩).symm)
      · rintro rfl
        rw [hU.fromSpec_primeIdealOf]
        exact hp₀
    exact (congrArg PrimeSpectrum.vanishingIdeal this).trans (PrimeSpectrum.vanishingIdeal_singleton _)
  rw [hid]
  letI := X.presheaf.algebra_section_stalk (⟨p₀, hxU⟩ : U)
  haveI := hU.isLocalization_stalk (⟨p₀, hxU⟩ : U)
  exact IsLocalization.AtPrime.map_eq_maximalIdeal _ _

end KLOS.Link.Res.BP

end
