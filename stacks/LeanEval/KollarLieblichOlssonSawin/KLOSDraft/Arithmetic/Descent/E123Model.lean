module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123ModelProof

set_option maxSynthPendingDepth 3

/-!
# E0 inputs: the Pic-free abelian-scheme model of `A'/K'` over a smooth affine curve over `F̄`
(see `blueprint/B-LNT-E123.md` §6).  Both statements are proved (axiom-clean); the second needs `[IsNoetherianRing Abar]` (automatic for smooth `Fb`-domains).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.Descent.E123

/-- **Model.**  An abelian variety `A'` over `K'`, f.g. of trdeg one over an algebraically closed
`Fb` of characteristic `0`, extends to an abelian scheme `J` over a smooth `Fb`-domain `Abar`
(a smooth affine curve) with `Frac Abar = K'` (via `Algebra Abar K'`, `IsFractionRing`) and generic
fibre `J_{K'} ≅ A'` as group schemes. -/
theorem exists_abelianScheme_model (Fb K' : Type u) [Field Fb] [Field K'] [CharZero Fb]
    [IsAlgClosed Fb] [Algebra Fb K'] [Algebra.EssFiniteType Fb K'] (htr : Algebra.trdeg Fb K' = 1)
    (A' : Over (Spec (CommRingCat.of K'))) [GrpObj A'] [IsCommMonObj A'] [IsAbelianVariety K' A'] :
    ∃ (Abar : Type u) (_ : CommRing Abar) (_ : Algebra Fb Abar) (_ : IsDomain Abar)
      (_ : Algebra.Smooth Fb Abar) (_ : Algebra Abar K') (_ : IsScalarTower Fb Abar K')
      (_ : IsFractionRing Abar K') (_ : Ring.KrullDimLE 1 Abar)
      (J : Over (Spec (CommRingCat.of Abar))) (_ : GrpObj J) (_ : IsCommMonObj J)
      (_ : IsAbelianScheme J)
      (φ : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap Abar K')))).obj J ⟶ A'),
      IsIso φ ∧ IsMonHom φ :=
  exists_abelianScheme_model_proof Fb K' htr A'

/-- **Valuative criterion.**  For an abelian scheme `J` over a Dedekind-type domain `Abar` of
dimension `≤ 1` with fraction field `K'`, sections are the rational points:
`J(Abar) → J(K')` is bijective. -/
theorem sections_bijective_of_dim_le_one (Abar K' : Type u) [CommRing Abar] [IsDomain Abar]
    [Field K'] [Algebra Abar K'] [IsFractionRing Abar K'] [Ring.KrullDimLE 1 Abar]
    [IsIntegrallyClosed Abar] [IsNoetherianRing Abar]
    (J : Over (Spec (CommRingCat.of Abar))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] :
    Function.Bijective (PtsAt.ofSection J (algebraMap Abar K')) :=
  ⟨ofSection_injective Abar K' J, ofSection_surjective Abar K' J⟩

/-- Localisation of a ring of Krull dimension `≤ 1` still has Krull dimension `≤ 1`. -/
theorem krullDimLE_one_away {A : Type u} [CommRing A] [Ring.KrullDimLE 1 A] (f : A) :
    Ring.KrullDimLE 1 (Localization.Away f) := by
  rw [Ring.krullDimLE_iff]
  nontriviality Localization.Away f
  rw [← Ideal.sup_isMaximal_height_eq_ringKrullDim]
  refine WithBot.coe_le_coe.mpr (iSup₂_le_iff.mpr fun P hP => ?_)
  rw [← IsLocalization.height_under (Submonoid.powers f) P]
  have : (P.under A).IsPrime := Ideal.IsPrime.comap _
  have h1 := Ideal.height_le_ringKrullDim_of_isPrime (I := P.under A)
  have h2 : ringKrullDim A ≤ 1 := Ring.krullDimLE_iff.1 inferInstance
  have h3 := h1.trans h2
  exact_mod_cast h3

end KLOS.Descent.E123

end
