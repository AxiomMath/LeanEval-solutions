module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.FieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicAssembly

set_option maxSynthPendingDepth 3

/-!
# `exists_modelAJ` (E1) from spreading out the generic Jacobian

* `GenericIso`: the generic fibre of an abelian scheme `𝒥/Spec A'` (`A' = k[X]_{f'}`, a localization of
  `A = k[X]_f` via `g`) is the Jacobian `G.J` of the generic curve: group isomorphisms
  `𝒥(ψ') ≅ G.J(φ)` for all fields `L`, `ψ' : A' → L`, `φ : K → L` with `φ|A = ψ'∘g`, natural in `L`.
* `exists_spread_away` (EXTERNAL (i)): `G.J` spreads out to an abelian scheme over some `A_{a}`
  (specialization of `Weak.Spreading.exists_abelianScheme_spread_general` to `R = k[X]_f`).
* `exists_modelAJ`: proved directly from the route-R2 leaves of `RelPicR2.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec


section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- **(E1) with restriction**: as `exists_modelAJ`, remembering that the new chart is a
`k[X]`-restriction of the given one. -/
theorem exists_modelAJ_restr [CharZero k] (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) :
    ∃ (f' : k[X]) (hf' : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f') (_ : c.IsRestr c')
      (J : Over (Spec (CommRingCat.of (Localization.Away f')))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J),
      Nonempty (@ModelAJ k _ U T (j ≫ P1.toSpec k) f' c' π J _ (isDomain_away hf')) :=
  R2.exists_modelAJ_R2_restr h hf c

/-- **(E1) The relative Picard scheme on field points, with algebraicity**, from route R2 (`RelPicR2.lean`). -/
theorem exists_modelAJ [CharZero k] (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) :
    ∃ (f' : k[X]) (hf' : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f')
      (J : Over (Spec (CommRingCat.of (Localization.Away f')))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J),
      Nonempty (@ModelAJ k _ U T (j ≫ P1.toSpec k) f' c' π J _ (isDomain_away hf')) :=
  R2.exists_modelAJ_R2 h hf c

end Main

end KLOS.Neron.Spec

end
