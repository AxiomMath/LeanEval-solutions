module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Lift

set_option maxSynthPendingDepth 3

/-!
# Affine charts of closed integral subschemes

For a locally finite type `k`-scheme `X`, a closed immersion `ι : T → X` from an integral scheme and
an affine open `U` meeting its image, we produce a finite-type `k`-domain `B` with
`Spec B → X` parametrising `T ∩ U` such that vanishing loci of sections on `U` correspond to
primes containing the images in `B`, and `dim B ≤ dim T`. This is the affine part of the pencil
chart construction in the Lift step of the KLOS linkage chain.

## Main results
* `KLOS.Link.Lift.HP.chart_affine` : existence of such a chart `(B, φ, π)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift.HP

/-- Affine chart of an integral closed subscheme through an affine open. -/
theorem chart_affine {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {T : Scheme.{u}} [IsIntegral T] (ι : T ⟶ X) [IsClosedImmersion ι]
    (U : X.Opens) (hU : IsAffineOpen U) (hne : ∃ x ∈ U, x ∈ Set.range ι) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (φ : Γ(X, U) →+* B) (π : PrimeSpectrum B → X),
      (∀ a : k, algebraMap k B a = φ (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (Stacks.Bertini.baseRingHom k f a))) ∧
      ringKrullDim B ≤ topologicalKrullDim (Set.range ι) ∧
      ∀ (g : Γ(X, U)) (x : X), x ∈ π '' {p | φ g ∈ p.asIdeal} ↔
        x ∈ Set.range ι ∧ x ∈ U ∧ x ∉ X.basicOpen g := by
  classical
  have hV : IsAffineOpen (ι ⁻¹ᵁ U) := hU.preimage ι
  obtain ⟨x, hxU, y, rfl⟩ := hne
  haveI : Nonempty (ι ⁻¹ᵁ U) := ⟨⟨y, hxU⟩⟩
  haveI : IsDomain Γ(T, ι ⁻¹ᵁ U) := IsIntegral.component_integral _
  let ρ : k →+* Γ(T, ι ⁻¹ᵁ U) := (ι.app U).hom.comp
    ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (Stacks.Bertini.baseRingHom k f))
  letI : Algebra k Γ(T, ι ⁻¹ᵁ U) := ρ.toAlgebra
  have hft : RingHom.FiniteType ρ := by
    have hle : ι ⁻¹ᵁ U ≤ (ι ≫ f) ⁻¹ᵁ ⊤ := le_top
    have h1 : RingHom.FiniteType ((ι ≫ f).appLE ⊤ (ι ⁻¹ᵁ U) hle).hom :=
      HasRingHomProperty.appLE @LocallyOfFiniteType (ι ≫ f) inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨ι ⁻¹ᵁ U, hV⟩ hle
    have h2 : ρ = ((ι ≫ f).appLE ⊤ (ι ⁻¹ᵁ U) hle).hom.comp
        (Scheme.ΓSpecIso (.of k)).inv.hom := by
      ext a
      change (ι.app U).hom ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
        (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom a))) =
        ((ι ≫ f).appLE ⊤ (ι ⁻¹ᵁ U) hle).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)
      generalize (Scheme.ΓSpecIso (.of k)).inv.hom a = c
      have e1 : (ι ≫ f).appLE ⊤ (ι ⁻¹ᵁ U) hle = f.appTop ≫
          (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ ι.app U) := by
        rw [← Scheme.Hom.appLE_comp_appLE ι f ⊤ ⊤ (ι ⁻¹ᵁ U) le_top le_top]
        have e0 : f.appTop = f.appLE ⊤ ⊤ (by simp) := by
          rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
          first | rfl | simp [Scheme.Hom.appLE]
        rw [e0]
        congr 1
        simp only [Scheme.Hom.appLE]
        first
        | exact (ι.naturality (homOfLE (le_top : U ≤ ⊤)).op).symm
        | exact (ι.naturality (homOfLE (le_top : U ≤ ⊤)).op)
      rw [e1]
      rfl
    rw [h2]
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  have hkey : ∀ (g : Γ(X, U)) (p : PrimeSpectrum Γ(T, ι ⁻¹ᵁ U)),
      (ι.app U).hom g ∈ p.asIdeal ↔ ι (hV.fromSpec p) ∉ X.basicOpen g := by
    intro g p
    have h1 : p ∈ PrimeSpectrum.basicOpen ((ι.app U).hom g) ↔
        hV.fromSpec p ∈ T.basicOpen ((ι.app U).hom g) := by
      rw [← hV.fromSpec_preimage_basicOpen]; rfl
    have h2 : ι (hV.fromSpec p) ∈ X.basicOpen g ↔ hV.fromSpec p ∈ T.basicOpen ((ι.app U).hom g) := by
      rw [← Scheme.preimage_basicOpen]; rfl
    rw [PrimeSpectrum.mem_basicOpen] at h1
    rw [h2, ← h1]
    exact not_not.symm
  refine ⟨Γ(T, ι ⁻¹ᵁ U), inferInstance, inferInstance, inferInstance, hft, (ι.app U).hom,
    fun p => ι (hV.fromSpec p), fun a => rfl, ?_, ?_⟩
  · rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have hemb : Topology.IsEmbedding (fun p : PrimeSpectrum Γ(T, ι ⁻¹ᵁ U) => ι (hV.fromSpec p)) :=
      ι.isClosedEmbedding.isEmbedding.comp hV.fromSpec.isOpenEmbedding.isEmbedding
    exact (hemb.codRestrict (Set.range ι) (fun p => ⟨_, rfl⟩)).isInducing.topologicalKrullDim_le
  · intro g x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_, (hkey g p).1 hp⟩
      have : hV.fromSpec p ∈ ι ⁻¹ᵁ U := by
        rw [← SetLike.mem_coe, ← hV.range_fromSpec]; exact ⟨p, rfl⟩
      exact this
    · rintro ⟨⟨y, rfl⟩, hxU, hxb⟩
      have : y ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hxU
      obtain ⟨p, rfl⟩ := this
      exact ⟨p, (hkey g p).2 hxb, rfl⟩

end KLOS.Link.Lift.HP
end
