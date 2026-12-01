module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtFrac
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtKer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtSet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtLineKCore

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The generic line over `K` (leaf B of `neron_specialization_Pn`, `K`-version)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

variable {k : Type u} [Field k] {U T : Scheme.{u}}

/-- The projection `ρ : T₁ ⟶ T` of the generic line is compatible with the structure maps to
`Spec k` (via `Spec k(x) ⟶ Spec k`). -/
theorem genericLine_struct [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ} (hn : 1 ≤ n)
    {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π) :
    (genericLine hk hn h).ρ ≫ π ≫ j ≫ Pn.toSpec k (n + 1) =
      ((genericLine hk hn h).π1 ≫ (genericLine hk hn h).j1 ≫
        P1.toSpec (genericLine hk hn h).K) ≫
        specExt k (FractionRing (MvPolynomial (Fin n) k)) := by
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  change pullback.fst π (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
      (gU0 k n j).ι) ≫ π ≫ j ≫ Pn.toSpec k (n + 1) =
    (pullback.snd π (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
      (gU0 k n j).ι) ≫ gj1 k n j ≫ P1.toSpec (FractionRing (MvPolynomial (Fin n) k))) ≫
        specExt k (FractionRing (MvPolynomial (Fin n) k))
  have key : (gU0 k n j).ι ≫ j ≫ Pn.toSpec k (n + 1) = gj0 k n j ≫ specPr (MvPolynomial (Fin n) k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) := by
    rw [← Category.assoc, ← gj0_comp, Category.assoc, chartR_comp, spec_algebraMap_poly]
  have c1 : pullback.fst π (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
      (gU0 k n j).ι) ≫ π = pullback.snd π (pullback.fst (gj0 k n j)
        (specFK (MvPolynomial (Fin n) k)) ≫ (gU0 k n j).ι) ≫
      pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫ (gU0 k n j).ι :=
    pullback.condition
  have c2 := pullback.condition (f := gj0 k n j) (g := specFK (MvPolynomial (Fin n) k))
  have c3 : gj1 k n j ≫ P1.toSpec (FractionRing (MvPolynomial (Fin n) k)) =
      pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
        specPrK (MvPolynomial (Fin n) k) := by
    have e : chartOf (MvPolynomial.uniqueAlgEquiv (FractionRing (MvPolynomial (Fin n) k))
        (Fin 1)) ≫ Pn.toSpec (FractionRing (MvPolynomial (Fin n) k)) 1 =
        specPrK (MvPolynomial (Fin n) k) := chartOf_comp _
    unfold gj1
    exact congrArg (pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫ ·) e
  have hw := (isPullback_specFK (MvPolynomial (Fin n) k)).w
  have hx : Ji.specGen (MvPolynomial (Fin n) k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) =
      specExt k (FractionRing (MvPolynomial (Fin n) k)) := by
    unfold Ji.specGen specExt
    rw [← Spec.map_comp]
    rfl
  rw [reassoc_of% c1, c3]
  simp only [Category.assoc]
  rw [key, reassoc_of% c2, reassoc_of% hw, hx]

variable (K : Type u) [Field K] [Algebra k K]

/-- The map `T₁,K₁ ⟶ T_K` (`K₁ = K(x₁,…,xₙ)`). -/
def muK [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ} (hn : 1 ≤ n)
    {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π) :
    bcK (k := FractionRing (MvPolynomial (Fin n) k)) (FractionRing (MvPolynomial (Fin n) K))
      ((genericLine hk hn h).π1 ≫ (genericLine hk hn h).j1 ≫ P1.toSpec (genericLine hk hn h).K) ⟶
    bcK K (π ≫ j ≫ Pn.toSpec k (n + 1)) :=
  bcGen (k := k) (k₁ := FractionRing (MvPolynomial (Fin n) k)) (K := K)
    (K₁ := FractionRing (MvPolynomial (Fin n) K)) (genericLine hk hn h).ρ
    (genericLine_struct hk hn h)

/-- **`K`-version of leaf B**: a class on `T_K` whose pullback to `T₁ ⊗ K(x)` is torsion is
torsion. -/
theorem genericLine_ker_torsion_K [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ}
    (hn : 1 ≤ n) {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π)
    (hPicK : ∀ x : (bcK K (j ≫ Pn.toSpec k (n + 1))).picardGroup, IsOfFinAddOrder x)
    (z : (bcK K (π ≫ j ≫ Pn.toSpec k (n + 1))).picardGroup)
    (hz : IsOfFinAddOrder (pullbackPicardHom (muK K hk hn h) z)) : IsOfFinAddOrder z :=
  genericLine_ker_torsion_K_core K hk hn h (genericLine_struct hk hn h) hPicK z hz

end KLOS.Descent.PnExt

end
