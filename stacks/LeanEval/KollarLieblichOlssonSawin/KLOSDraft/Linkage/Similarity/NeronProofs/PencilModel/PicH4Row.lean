module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH4Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicMrow

set_option maxSynthPendingDepth 3

/-!
# `PicH4Row`: abstract computation of the coefficient of `g^* β` along `Z0` via a curve `C`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

/-- **Abstract row lemma.**  `g : X ⟶ Y`, `ψ : C ⟶ X` with `ψ ≫ g` a closed immersion; the ideal sheaf
of the prime divisor `Z0` of `X` pulls back under `ψ` to the ideal sheaf of the prime divisor `z`
of `C`; the only prime divisor `Z` of `X` through `ψ(z)` whose image lies on `β` is `Z0`.  Then the
coefficient of `g^* β` along `Z0` is the intersection multiplicity `i_z(β, C)`.
Proof: `Z0 ⤳ ψ z` (support of the comap), `stalk_eq_pow_of_support_subsingleton` for
`I = comap g I_β` at `x = ψ z` gives `stalk = (I_{Z0,x})^m`; apply `ψ^♯`: the stalk of the comap
at `z` is `(stalk I_z)^m = 𝔪^m` (`hfib`, `IdealSheafData.stalk_comap`), and also `= (ψ^♯ g^♯ f)`
for a local equation `f` of `I_β`, whence `𝔪_z` is principal so `𝒪_{C,z}` is a DVR and
`ord(ψ^♯ g^♯ f) = m` (`Ring.ord_eq_of_span_eq_maximalIdeal_pow`); finally `intersMult_eq_ord`. -/
theorem pullDiv_apply_eq_intersMult {Y X C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNoetherian X]
    [IsIntegral C] [IsLocallyNoetherian C]
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (g : X ⟶ Y) (hgen : ∀ b : PrimeDivisor Y, g (genericPoint X) ∉ closure {b.genericPoint})
    (ψ : C ⟶ X) [IsClosedImmersion (ψ ≫ g)]
    (β : PrimeDivisor Y) (Z0 : PrimeDivisor X) (z : PrimeDivisor C)
    (hfib : Z0.idealSheaf.comap ψ = z.idealSheaf)
    (hsingle : ∀ Z : PrimeDivisor X, Z.genericPoint ⤳ ψ z.genericPoint →
      β.genericPoint ⤳ g Z.genericPoint → Z = Z0) :
    (pullDiv hY g hgen β).1 Z0 =
      ((KLOS.intersMult (ψ ≫ g) z.genericPoint β.genericPoint).toNat : ℤ) := by
  classical
  haveI : IsDomain (C.presheaf.stalk z.genericPoint) := inferInstance
  haveI : IsNoetherianRing (C.presheaf.stalk z.genericPoint) := inferInstance
  have hmax : IdealSheafData.stalk z.idealSheaf z.genericPoint =
      IsLocalRing.maximalIdeal (C.presheaf.stalk z.genericPoint) :=
    PrimeDivisor.stalk_idealSheaf_genericPoint z
  have hx : Z0.genericPoint ⤳ ψ z.genericPoint := by
    by_contra hns
    have htop : IdealSheafData.stalk Z0.idealSheaf (ψ z.genericPoint) = ⊤ :=
      PrimeDivisor.stalk_idealSheaf_eq_top Z0 hns
    have h2 : IdealSheafData.stalk (Z0.idealSheaf.comap ψ) z.genericPoint = ⊤ := by
      rw [IdealSheafData.stalk_comap, htop, Ideal.map_top]
    rw [hfib, hmax] at h2
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top h2
  set D := (∏ x ∈ ({β} : Finset (PrimeDivisor Y)), x.idealSheaf ^ (1 : ℕ)).comap g with hDdef
  have hDC := isEffectiveCartier_comap_prod hY g {β} (fun _ => 1) (by simpa using hgen β)
  have hsupp : ∀ Z : PrimeDivisor X, Z.genericPoint ⤳ ψ z.genericPoint →
      Z.genericPoint ∈ D.support → Z = Z0 := by
    intro Z hZx hZD
    apply hsingle Z hZx
    by_contra hns
    have h2 : IdealSheafData.stalk D Z.genericPoint = ⊤ := by
      rw [hDdef, IdealSheafData.stalk_comap, stalk_prod_idealSheaf_eq_top {β} (fun _ => 1)
        (g Z.genericPoint) (by simpa [specializes_iff_mem_closure] using hns), Ideal.map_top]
    exact ((IdealSheafData.stalk_eq_top_iff_notMem_support D _).mp h2) hZD
  have hstalk := stalk_eq_pow_of_support_subsingleton hX D hDC Z0 (ψ z.genericPoint) hx hsupp
  set m := (effectiveCartierMultiplicity D Z0).toNat with hm
  have hmaxpow : IdealSheafData.stalk (D.comap ψ) z.genericPoint =
      IsLocalRing.maximalIdeal (C.presheaf.stalk z.genericPoint) ^ m := by
    rw [IdealSheafData.stalk_comap, hstalk, Ideal.map_pow, ← IdealSheafData.stalk_comap, hfib, hmax]
  choose f hf using fun b : PrimeDivisor Y =>
    exists_stalk_eq_span_of_isEffectiveCartierDivisor
      (PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hY b) (g (ψ z.genericPoint))
  have hD2 : IdealSheafData.stalk D (ψ z.genericPoint) =
      Ideal.span {(g.stalkMap (ψ z.genericPoint)).hom (f β)} := by
    rw [hDdef, stalk_comap_prod_idealSheaf g {β} (fun _ => 1) (ψ z.genericPoint) f
      (fun b => (hf b).1)]
    simp
  have hpr : Ideal.span {((ψ ≫ g).stalkMap z.genericPoint).hom (f β)} =
      IsLocalRing.maximalIdeal (C.presheaf.stalk z.genericPoint) ^ m := by
    rw [← hmaxpow, IdealSheafData.stalk_comap, hD2, Ideal.map_span, Set.image_singleton]
    simp [Scheme.Hom.stalkMap_comp]
    rfl
  obtain ⟨e, he, -⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor
    (PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hX Z0) (ψ z.genericPoint)
  have hprin : (IsLocalRing.maximalIdeal (C.presheaf.stalk z.genericPoint)).IsPrincipal := by
    refine ⟨⟨(ψ.stalkMap z.genericPoint).hom e, ?_⟩⟩
    rw [← hmax, ← hfib, IdealSheafData.stalk_comap, he, Ideal.map_span, Set.image_singleton]
  have hdim : ringKrullDim (C.presheaf.stalk z.genericPoint) = 1 := by
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, PrimeDivisor.coheight_genericPoint]
    rfl
  have hnf : ¬ IsField (C.presheaf.stalk z.genericPoint) := fun h => by
    rw [ringKrullDim_eq_zero_of_isField h] at hdim
    simp at hdim
  haveI : IsDiscreteValuationRing (C.presheaf.stalk z.genericPoint) :=
    ((IsDiscreteValuationRing.TFAE (C.presheaf.stalk z.genericPoint) hnf).out 1 5).mpr hprin
  have hord := Ring.ord_eq_of_span_eq_maximalIdeal_pow _ m hpr
  have hint := intersMult_eq_ord (ψ ≫ g) z.genericPoint β (f β) (hf β).1
  have hmz : effectiveCartierMultiplicity D Z0 = (m : ℤ) := by
    rw [hm, Int.toNat_of_nonneg]
    exact Nat.cast_nonneg _
  rw [hint, hord]
  show effectiveCartierMultiplicity D Z0 = _
  rw [hmz]
  simp


end KLOS.Lsim

end
