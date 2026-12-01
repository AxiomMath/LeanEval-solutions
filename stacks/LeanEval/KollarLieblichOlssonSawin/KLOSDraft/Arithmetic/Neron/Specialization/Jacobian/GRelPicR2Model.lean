module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Main

set_option maxSynthPendingDepth 3

/-!
# Route R2: from Poincaré data to a `ModelAJ`

`modelAJ_of_poincare` is a thin wrapper over `L6.modelAJ_of_poincare_impl` (the original sits in
`RelPicR2.lean`, which imports L6; here it is split off to keep `GRelPicR2` free of the L6 chain).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(L6) From Poincaré data to a `ModelAJ`, after shrinking.** -/
theorem modelAJ_of_poincare [CharZero k] (h : GSetting k Cb U T cb j π) {Ab' : Type u}
    [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of Ab'))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (P : PoincareData c' π 𝒥)
    (s : Ab') (hs : s ≠ 0)
    (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap Ab' P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap Ab' P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
    (s' : Ab') (hs' : s' ≠ 0)
    (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Ab' →+* L)
        (hβ : β.comp (algebraMap Ab' P.cov.B) = ψ)
        (hβ' : β'.comp (algebraMap Ab' P.cov.B) = ψ),
        β (algebraMap Ab' P.cov.B s') ≠ 0 →
        β' (algebraMap Ab' P.cov.B s') ≠ 0 →
        ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b) :
    ∃ (Ab'' : Type u) (_ : CommRing Ab'') (_ : Algebra k Ab'') (_ : IsGBase k Ab'')
      (c'' : Chart (j ≫ cb) Ab'')
      (J : Over (Spec (CommRingCat.of Ab''))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J), Nonempty (ModelAJ c'' π J) :=
  L6.modelAJ_of_poincare_impl h P s hs H3 s' hs' H4

end KLOS.Neron.Spec.G.R2

end
