module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtLineKBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtLineKGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtLineKGamma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtFrac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtKer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtSet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The `K`-version of leaf B (core form, with `genericLine_struct` as a hypothesis)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

variable {k : Type u} [Field k] {U T : Scheme.{u}}

variable (K : Type u) [Field K] [Algebra k K]

theorem genericLine_ρ_eq [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ}
    (hn : 1 ≤ n) {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π) :
    (genericLine hk hn h).ρ = pullback.fst π (gι0 k n j) := rfl

theorem genericLine_π1_eq [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ}
    (hn : 1 ≤ n) {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π) :
    (genericLine hk hn h).π1 ≫ (genericLine hk hn h).j1 ≫ P1.toSpec (genericLine hk hn h).K =
      pullback.snd π (gι0 k n j) ≫ gj1 k n j ≫
        P1.toSpec (FractionRing (MvPolynomial (Fin n) k)) := rfl

/-- **`K`-version of leaf B** (core form): `genericLine_struct` is an explicit hypothesis. -/
theorem genericLine_ker_torsion_K_core [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ}
    (hn : 1 ≤ n) {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π)
    (hstruct : (genericLine hk hn h).ρ ≫ π ≫ j ≫ Pn.toSpec k (n + 1) =
      ((genericLine hk hn h).π1 ≫ (genericLine hk hn h).j1 ≫
        P1.toSpec (genericLine hk hn h).K) ≫
        specExt k (FractionRing (MvPolynomial (Fin n) k)))
    (hPicK : ∀ x : (bcK K (j ≫ Pn.toSpec k (n + 1))).picardGroup, IsOfFinAddOrder x)
    (z : (bcK K (π ≫ j ≫ Pn.toSpec k (n + 1))).picardGroup)
    (hz : IsOfFinAddOrder (pullbackPicardHom
      (bcGen (k := k) (k₁ := FractionRing (MvPolynomial (Fin n) k)) (K := K)
        (K₁ := FractionRing (MvPolynomial (Fin n) K)) (genericLine hk hn h).ρ hstruct) z)) :
    IsOfFinAddOrder z := by
  classical
  have hj : IsOpenImmersion j := h.isOpenImmersion
  haveI : Nonempty U := h.nonempty
  obtain ⟨jK, hK⟩ := settingPn_bc_exists K h
  haveI := quasiCompact_gK K n j hj
  haveI := quasiSeparated_gK K n j hj
  obtain ⟨N, hN, hNz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hz
  refine isOfFinAddOrder_of_nsmul hN
    (ker_gen (by omega : 1 ≤ n + 1) hK hPicK (U0K K n j) (gK K n j hj)
      (nonempty_gK K n j hj) (N • z) ?_)
  have hstruct' : pullback.fst π (gι0 k n j) ≫ π ≫ j ≫ Pn.toSpec k (n + 1) =
      (pullback.snd π (gι0 k n j) ≫ gj1 k n j ≫
        P1.toSpec (FractionRing (MvPolynomial (Fin n) k))) ≫
        specExt k (FractionRing (MvPolynomial (Fin n) k)) := hstruct
  have hc := gam_comp K n j π hj hstruct'
  have e : N • pullbackPicardHom
      (bcGen (k := k) (k₁ := FractionRing (MvPolynomial (Fin n) k)) (K := K)
        (K₁ := FractionRing (MvPolynomial (Fin n) K)) (pullback.fst π (gι0 k n j)) hstruct') z
      = 0 := hNz
  have key : pullbackPicardHom (gam K n j π hj ≫ bcGen (k := k)
      (k₁ := FractionRing (MvPolynomial (Fin n) k)) (K := K)
      (K₁ := FractionRing (MvPolynomial (Fin n) K)) (pullback.fst π (gι0 k n j)) hstruct')
      (N • z) = 0 := by
    rw [pullbackPicardHom_comp_apply]
    have h1 := map_nsmul (pullbackPicardHom (bcGen (k := k)
      (k₁ := FractionRing (MvPolynomial (Fin n) k)) (K := K)
      (K₁ := FractionRing (MvPolynomial (Fin n) K)) (pullback.fst π (gι0 k n j)) hstruct')) N z
    exact (congrArg (pullbackPicardHom (gam K n j π hj)) h1).trans
      ((congrArg (pullbackPicardHom (gam K n j π hj)) e).trans (map_zero _))
  rw [hc] at key
  exact key

end KLOS.Descent.PnExt

end
