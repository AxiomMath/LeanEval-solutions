module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.ResidueSum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.FiniteScheme.Spec
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Artinian

set_option maxSynthPendingDepth 3

/-!
# Finite (possibly non-reduced) schemes over a field

* `isFinite_of_isProper_of_dim_le_zero`: a proper `k`-scheme of dimension `≤ 0` is finite over `k`.
* `finrank_globalSections_eq_finsum_length`: for `T` finite over `k`,
  `dim_k Γ(T, 𝒪_T) = Σ_{z ∈ T} length(𝒪_{T,z}) · [κ(z) : k]`
  (non-reduced analogue of `KLOS.finrank_globalSections_eq_finsum_of_isFinite`;
  `Γ(T, 𝒪_T)` is Artinian, hence the product of its localizations `𝒪_{T,z}`, each of which has a
  composition series with all factors `≅ κ(z)`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS.CoreProof

variable {k : Type u} [Field k]

theorem isFinite_of_isProper_of_dim_le_zero {T : Scheme.{u}} (g : T ⟶ Spec (.of k)) [IsProper g]
    (h : topologicalKrullDim T ≤ 0) : IsFinite g := by
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : IsLocallyArtinian T := IsLocallyArtinian.of_topologicalKrullDim_le_zero h
  haveI : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace g
  haveI : Finite T := finite_of_compact_of_discrete
  haveI : LocallyQuasiFinite g :=
    LocallyQuasiFinite.of_finite_preimage_singleton g fun _ => Set.toFinite _
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

theorem finrank_globalSections_eq_finsum_length {T : Scheme.{u}} (g : T ⟶ Spec (.of k))
    [IsFinite g] :
    letI : Algebra k Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.finrank k Γ(T, ⊤) = ∑ᶠ z : T,
      (Module.length (T.presheaf.stalk z) (T.presheaf.stalk z)).toNat *
        (letI := residueAlgebra g z; Module.finrank k (T.residueField z)) := by
  haveI : IsAffine T := isAffine_of_isAffineHom g
  have hfin : letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
      Module.Finite k Γ(T, ⊤) :=
    RingHom.Finite.comp g.finite_appTop
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  have hφ : T.isoSpec.inv ≫ g =
      Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom) := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  rw [finrank_eq_finsum_length_spec Γ(T, ⊤) _ hfin]
  have hbij : Function.Bijective T.isoSpec.inv := ⟨T.isoSpec.inv.injective, T.isoSpec.inv.surjective⟩
  rw [← finsum_comp_equiv (Equiv.ofBijective _ hbij)]
  refine finsum_congr fun p => ?_
  simp only [Equiv.ofBijective_apply]
  rw [← length_self_eq_of_ringEquiv
    (asIso (T.isoSpec.inv.stalkMap p)).commRingCatIsoToRingEquiv]
  congr 1
  obtain ⟨e⟩ := nonempty_residueField_algEquiv T.isoSpec.inv g p
  rw [← hφ]
  letI := residueAlgebra g (T.isoSpec.inv p)
  letI := residueAlgebra (T.isoSpec.inv ≫ g) p
  exact e.toLinearEquiv.finrank_eq.symm

end KLOS.CoreProof

end
