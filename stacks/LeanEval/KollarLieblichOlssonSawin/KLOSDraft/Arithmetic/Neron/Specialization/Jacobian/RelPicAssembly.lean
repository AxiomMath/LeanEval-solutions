module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL4

set_option maxSynthPendingDepth 3

/-!
# Assembly of `exists_modelAJ` from the R2 leaves (`P1 k` version)

Step (E1) `exists_modelAJ` for the `Setting k U T j π` over `P1 k`: from the generic Abel–Jacobi
datum, spread to an abelian scheme over `k[X]_{f'}`, build Poincaré data, apply the dense-open
isomorphism and Galois-invariance leaves, and obtain a `ModelAJ`. This bypasses the earlier
leaves (a1), (a2), (b), (c). The `GSetting` analogue is `GRelPicAssembly`.

## Main results
* `KLOS.Neron.Spec.R2.exists_modelAJ_R2_restr` : (E1) with the new chart a restriction of the
  given one; used in `RelAJSpread`.
* `KLOS.Neron.Spec.R2.exists_modelAJ_R2` : (E1) without the restriction information; used in
  `RelPicR2`, `RelPicL3a`.

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*], Lang–Néron descent (see `BLUEPRINT-LangNeron.md`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- **(E1) `exists_modelAJ`, proved from the R2 leaves** (bypassing (a1), (a2), (b), (c)); the new
chart is a restriction of the given one. -/
theorem exists_modelAJ_R2_restr [CharZero k] (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) :
    ∃ (f' : k[X]) (hf' : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f') (_ : c.IsRestr c')
      (J : Over (Spec (CommRingCat.of (Localization.Away f')))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J),
      Nonempty (@ModelAJ k _ U T (j ≫ P1.toSpec k) f' c' π J _ (isDomain_away hf')) := by
  haveI := isDomain_away hf
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps_bridge h (Spec.map (CommRingCat.ofHom
    (algebraMap (Localization.Away f) (FractionRing (Localization.Away f)))) ≫ c.ι)
  haveI : CharZero (FractionRing (Localization.Away f)) :=
    charZero_of_injective_ringHom (f := (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))).comp (algebraMap k (Localization.Away f)))
      (RingHom.injective _)
  obtain ⟨G⟩ := exists_curveAJ _ h1 h2 h3
  obtain ⟨f', hf', c', g, hg, hc, hgk, 𝒥, i1, i2, i3, ⟨E⟩⟩ := exists_spread_away h hf c G
  obtain ⟨P⟩ := exists_poincareData h hf c G hf' c' g hg hc 𝒥 E
  obtain ⟨s, hs, H3⟩ := poincare_dense_open_iso h P
  obtain ⟨s', hs', H4⟩ := poincare_galois_invariance h hf' P
  obtain ⟨f'', hf'', c'', hr, J, i1, i2, i3, hM⟩ := modelAJ_of_poincare h hf' P s hs H3 s' hs' H4
  exact ⟨f'', hf'', c'', (Chart.IsRestr.trans ⟨g, hgk, hc⟩ hr), J, i1, i2, i3, hM⟩

/-- **(E1) `exists_modelAJ`, proved from the R2 leaves** (bypassing (a1), (a2), (b), (c)). -/
theorem exists_modelAJ_R2 [CharZero k] (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) :
    ∃ (f' : k[X]) (hf' : f' ≠ 0) (c' : Chart (j ≫ P1.toSpec k) f')
      (J : Over (Spec (CommRingCat.of (Localization.Away f')))) (_ : GrpObj J)
      (_ : IsCommMonObj J) (_ : IsAbelianScheme J),
      Nonempty (@ModelAJ k _ U T (j ≫ P1.toSpec k) f' c' π J _ (isDomain_away hf')) := by
  obtain ⟨f', hf', c', _, J, i1, i2, i3, hM⟩ := exists_modelAJ_R2_restr h hf c
  exact ⟨f', hf', c', J, i1, i2, i3, hM⟩

end KLOS.Neron.Spec.R2

end
