module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.OpenImm

set_option maxSynthPendingDepth 3

/-!
# Helpers for `OpenFibre`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}

/-- The pullback of a section to `Spec κ(x)` vanishes when `x` is in its zero set. -/
theorem pullbackGlobalSections_fromSpecResidueField_eq_zero (s : Γ(L, ⊤)) (x : S)
    (hx : x ∈ zeroSetOf L s) :
    pullbackGlobalSections (S.fromSpecResidueField x) L s = 0 := by
  haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L := ‹_›
  rw [Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme S L s]
  rw [← Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
  set I := Stacks.Chow.zeroSchemeOfSection S L s with hI
  have hx' : x ∈ Set.range I.subschemeι := by
    rw [zeroSetOf_eq_supportSet'] at hx
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  haveI : IsIso (I.subschemeι.residueFieldMap y) := inferInstance
  refine ⟨inv (Spec.map (I.subschemeι.residueFieldMap y)) ≫ I.subscheme.fromSpecResidueField y, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    IsIso.inv_hom_id_assoc]

/-- The fibre line `𝔸¹_{κ(x)} ⟶ Γ` over a base point `x` (where both sections vanish). -/
theorem exists_fibreLine (x : S) (h0 : x ∈ zeroSetOf L s₀) (h1 : x ∈ zeroSetOf L s₁) :
    ∃ j : 𝔸(PUnit.{u+1}; Spec (S.residueField x)) ⟶ graphZ L s₀ s₁,
      j ≫ graphIotaV L s₀ s₁ = AffineSpace.map PUnit.{u+1} (S.fromSpecResidueField x) := by
  refine (exists_factor_graphZ_iff (s₀ := s₀) (s₁ := s₁)
    (AffineSpace.map PUnit.{u+1} (S.fromSpecResidueField x))).2 ?_
  have hb : AffineSpace.map PUnit.{u+1} (S.fromSpecResidueField x) ≫ lineToBase S =
      (𝔸(PUnit.{u+1}; Spec (S.residueField x)) ↘ Spec (S.residueField x)) ≫
        S.fromSpecResidueField x := AffineSpace.map_over _
  rw [hb, Stacks.Divisors.pullbackGlobalSections_comp_eq_zero _ _ L s₀
      (pullbackGlobalSections_fromSpecResidueField_eq_zero s₀ x h0),
    Stacks.Divisors.pullbackGlobalSections_comp_eq_zero _ _ L s₁
      (pullbackGlobalSections_fromSpecResidueField_eq_zero s₁ x h1)]
  simp

/-- Every point of `𝔸¹_S` over `x` comes from the fibre line. -/
theorem exists_preimage_map_fromSpecResidueField (x : S) (a : 𝔸(PUnit.{u+1}; S))
    (ha : (lineToBase S).base a = x) :
    ∃ q, (AffineSpace.map PUnit.{u+1} (S.fromSpecResidueField x)).base q = a := by
  have h := AffineSpace.isPullback_map (n := PUnit.{u+1}) (S.fromSpecResidueField x)
  obtain ⟨pt⟩ : Nonempty (Spec (S.residueField x)) := inferInstance
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := lineToBase S)
    (g := S.fromSpecResidueField x) a pt (by rw [ha, Scheme.fromSpecResidueField_apply])
  refine ⟨h.isoPullback.inv.base z, ?_⟩
  have e : h.isoPullback.inv ≫ AffineSpace.map PUnit.{u+1} (S.fromSpecResidueField x) =
      pullback.fst (lineToBase S) (S.fromSpecResidueField x) := by
    have e0 := h.isoPullback_hom_fst
    calc h.isoPullback.inv ≫ AffineSpace.map PUnit.{u+1} (S.fromSpecResidueField x)
        = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.fst _ _ := by rw [e0]
      _ = _ := Iso.inv_hom_id_assoc _ _
  exact (congrArg (fun f => f.base z) e).trans hz1

/-- The fibre line over a point is irreducible. -/
theorem irreducibleSpace_fibreLine (x : S) :
    IrreducibleSpace (𝔸(PUnit.{u+1}; Spec (S.residueField x))) := by
  haveI : IsIntegral (Spec (S.residueField x)) :=
    (affine_isIntegral_iff (S.residueField x)).2 inferInstance
  haveI : IsIntegral (𝔸(PUnit.{u+1}; Spec (S.residueField x))) := inferInstance
  infer_instance

end KLOS.Lsim

end
