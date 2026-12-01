module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeomIrrModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.GeomBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.GeomAlgClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.MeetsOpen
public import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology

set_option maxSynthPendingDepth 3

/-!
# Bertini for geometric irreducibility, immersion form (reduction to a projective model)

`exists_projective_model` (`GeomIrrModel.lean`): for `ν : Z → ℙᴺ` an immersion
with `Z` geometrically irreducible, the scheme-theoretic closure `Y` of the image is an integral
proper geometrically irreducible `k`-scheme with ample `O(1)|_Y`, the coordinates give a base point
free linear system, and `Z` is an open subscheme of `Y` with `Z ∩ H_ℓ = Z ∩ (hyperplane section)`.
Everything after that is proved here: base change to `k̄`, `isGeneral_geometrically_irreducible_locus`,
meeting the open set `Z`, and descent to the zero scheme.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.FreshPair

variable {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}

/-- **Bertini for geometric irreducibility, immersion form** (Jouanolou, Thm 6.3(4)): reduced to
`exists_projective_model`. -/
theorem bertini_geometricallyIrreducible_general [CharZero k] (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
    [LocallyOfFiniteType f] [QuasiCompact f] [GeometricallyIrreducible f]
    [SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L]
    [Stacks.Ample.IsInvertibleModule Z L] (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks s)
    [IsImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f)]
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z) :
    IsGeneral (k := k) (V := Fin (N + 1) → k) (fun ℓ => GeometricallyIrreducible
        ((zeroScheme Z L (KLOS.hyperplaneSection f s ℓ)).subschemeι ≫ f)) := by
  classical
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨Y, g, hY, hYp, hgeom, M, hM, VY, hVY, ρ, φ, hφ, hφg, hamp, hbpf, hρ, hloc⟩ :=
    exists_projective_model f s hs
  subst hφg
  let K := AlgebraicClosure k
  haveI hZne : Nonempty Z := by
    have h : IrreducibleSpace ↥(pullback (φ ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
      GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _
        (IsPullback.of_hasPullback (φ ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    obtain ⟨x⟩ := h.toNonempty
    exact ⟨(pullback.fst (φ ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap k K)))) x⟩
  haveI : IrreducibleSpace Y := inferInstance
  haveI : LocallyOfFiniteType g := inferInstance
  have hYdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Y := by
    rw [Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion k φ g]
    exact hdim
  have hK : IrreducibleSpace (baseChange g K) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _
      (IsPullback.of_hasPullback g (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  have himd := imageDimGE_of_ample g hamp VY hbpf 2 hYdim
  have h1 := Step.isGeneral_geometrically_irreducible_locus g VY hbpf.isMobile himd K hK
  have h2 := S16.isGeneral_meets_open g hamp VY hbpf hYdim (Set.range φ)
    φ.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  refine ((S16.isGeneral_comap_surjective ρ hρ h1).and
    (S16.isGeneral_comap_surjective ρ hρ h2)).mono fun ℓ ⟨hS, hne⟩ => ?_
  let φK := Step.mapBC g K φ
  haveI : IsOpenImmersion φK := by dsimp [φK, Step.mapBC]; infer_instance
  have hrange := Step.range_mapBC g K φ
  have hmeet : (baseChangeProj g K ⁻¹' locus (ρ ℓ) ∩ Set.range φK).Nonempty := by
    obtain ⟨y, hy1, hy2⟩ := hne
    obtain ⟨x, hx⟩ := (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k K)))).surjective y
    have hx' : baseChangeProj g K x = y := hx
    exact ⟨x, by rw [Set.mem_preimage, hx']; exact hy1,
      by rw [hrange, Set.mem_preimage, hx']; exact hy2⟩
  have hirr : IsIrreducible (φK ⁻¹' (baseChangeProj g K ⁻¹' locus (ρ ℓ))) :=
    hS.preimage φK.isOpenEmbedding hmeet
  have heq : φK ⁻¹' (baseChangeProj g K ⁻¹' locus (ρ ℓ)) =
      baseChangeProj (φ ≫ g) K ⁻¹'
        Set.range (zeroScheme Z L (KLOS.hyperplaneSection (φ ≫ g) s ℓ)).subschemeι := by
    ext x
    simp only [Set.mem_preimage]
    rw [Scheme.IdealSheafData.range_subschemeι, Step.baseChangeProj_mapBC]
    show φ (baseChangeProj (φ ≫ g) K x) ∈ locus (ρ ℓ) ↔ _
    rw [← Set.mem_preimage, hloc ℓ]
  rw [heq] at hirr
  exact Step.geometricallyIrreducible_of_irreducibleSpace_algClosure k _ K
    (Step.irreducibleSpace_baseChange_of_irreducible (φ ≫ g) K _ hirr)

end KLOS.FreshPair

end
