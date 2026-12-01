module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Basic
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Variants
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Projectivisation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The dehomogenisation chart map `K[X]_{(X₀ P)} → K[x][1/P(1,x)]` is bijective

(Moved out of `MonicConcentration.lean` so that `FrobeniusDatum.lean` can use it.)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial

namespace ChowlaDraft
namespace LocalModel

variable {k : Type u} [Field k]

/-- The point `(1, x₁, …, x_t)` of `k[x][1/G]^{t+1}` (dehomogenisation `x₀ = 1`). -/
noncomputable def chartPt (k : Type u) [Field k] (t : ℕ) (G : MvPolynomial (Fin t) k) :
    Fin (t + 1) → PrincipalOpenRing k t G :=
  Fin.cons 1 (fun j => algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G) (X j))

/-- Evaluating the form polynomial `formPoly` at the chart point gives the evaluated polynomial in the chart coordinates. -/
theorem aeval_chartPt_formPoly {t r : ℕ} (A : GenPosArrangement k t r) (G : MvPolynomial (Fin t) k)
    (i : Fin (r + 1)) :
    aeval (chartPt k t G) (A.formPoly i) =
      algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G) (A.affineForm i) := by
  simp [GenPosArrangement.formPoly, GenPosArrangement.affineForm, Fin.sum_univ_succ, chartPt,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin t) k) (PrincipalOpenRing k t G)]

/-- Evaluating the product of linear forms `prodForm` of the arrangement at the chart point. -/
theorem aeval_chartPt_prodForm {t r : ℕ} (A : GenPosArrangement k t r)
    (hA : A.form 0 = Pi.single 0 1) :
    aeval (chartPt k t A.affineProd) A.prodForm =
      algebraMap (MvPolynomial (Fin t) k) (PrincipalOpenRing k t A.affineProd) A.affineProd := by
  have h0 : aeval (chartPt k t A.affineProd) (A.formPoly 0) = 1 := by
    rw [aeval_chartPt_formPoly]
    simp [GenPosArrangement.affineForm, hA, Pi.single_apply, Fin.succ_ne_zero]
  rw [GenPosArrangement.prodForm, map_prod, Fin.prod_univ_succ, h0, one_mul]
  exact (Finset.prod_congr rfl fun i _ => aeval_chartPt_formPoly A _ i.succ).trans
    (map_prod _ _ _).symm

/-- The product of linear forms is a unit at the chart point (all the linear forms are nonvanishing on the chart). -/
theorem isUnit_aeval_chartPt_prodForm {t r : ℕ} (A : GenPosArrangement k t r)
    (hA : A.form 0 = Pi.single 0 1) :
    IsUnit (aeval (chartPt k t A.affineProd) A.prodForm) := by
  rw [aeval_chartPt_prodForm A hA]
  exact Kummer.isUnit_G _

/-- The ring map `K[X]_{(F)} → K[x][1/G]`, `a/F^n ↦ a(1,x)/F(1,x)^n`, is bijective when
`F = X₀ P` and `G = P(1,x)` (it is the inverse of `ProjChart.projChartEquiv`). -/
theorem bijective_projHomAux {t : ℕ} {P : MvPolynomial (Fin (t + 1)) k} {r : ℕ}
    (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k r)
    {F : MvPolynomial (Fin (t + 1)) k} {G : MvPolynomial (Fin t) k}
    (hF : F = X 0 * P) (hG : ProjChart.dehom k t P = G)
    (hx : IsUnit (aeval (chartPt k t G) F)) :
    Function.Bijective
      ((IsLocalization.Away.lift (S := Localization.Away F) F
        (g := (aeval (chartPt k t G) : MvPolynomial (Fin (t + 1)) k →ₐ[k]
          PrincipalOpenRing k t G).toRingHom) hx).comp
        (algebraMap (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k) F)
          (Localization.Away F))) := by
  subst hF hG
  classical
  set g := ((IsLocalization.Away.lift (S := Localization.Away (X 0 * P)) (X 0 * P)
        (g := (aeval (chartPt k t (ProjChart.dehom k t P)) : MvPolynomial (Fin (t + 1)) k →ₐ[k]
          PrincipalOpenRing k t (ProjChart.dehom k t P)).toRingHom) hx).comp
        (algebraMap (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k) (X 0 * P))
          (Localization.Away (X 0 * P)))) with hg
  have hval : ∀ w : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k)
      (X 0 * P), g w = IsLocalization.Away.lift (S := Localization.Away (X 0 * P)) (X 0 * P)
        (g := (aeval (chartPt k t (ProjChart.dehom k t P)) : MvPolynomial (Fin (t + 1)) k →ₐ[k]
          PrincipalOpenRing k t (ProjChart.dehom k t P)).toRingHom) hx w.val := fun w => rfl
  have hcomp : g.comp (ProjChart.phi hP) = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (ProjChart.dehom k t P)) ?_
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · show g (ProjChart.phi hP (algebraMap _ _ (C c))) = algebraMap _ _ (C c)
      rw [ProjChart.phi_algebraMap hP, ProjChart.toR, eval₂Hom_C, hval, ProjChart.val_cK]
      have : algebraMap k (Localization.Away (X 0 * P)) c =
          algebraMap (MvPolynomial (Fin (t + 1)) k) (Localization.Away (X 0 * P)) (C c) := by
        rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (t + 1)) k) _ c, algebraMap_eq]
      rw [this, IsLocalization.Away.lift_eq]
      simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin t) k)
        (PrincipalOpenRing k t (ProjChart.dehom k t P)) c]
    · show g (ProjChart.phi hP (algebraMap _ _ (X j))) = algebraMap _ _ (X j)
      rw [ProjChart.phi_algebraMap hP, ProjChart.toR, eval₂Hom_X', hval, ProjChart.val_mkR,
        ProjChart.mk_eq_mul, pow_one, map_mul]
      rw [IsLocalization.Away.lift_eq]
      have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (X 0 * P)) (X 0 * P)
      have h2 := congrArg (IsLocalization.Away.lift (S := Localization.Away (X 0 * P)) (X 0 * P)
        (g := (aeval (chartPt k t (ProjChart.dehom k t P)) : MvPolynomial (Fin (t + 1)) k →ₐ[k]
          PrincipalOpenRing k t (ProjChart.dehom k t P)).toRingHom) hx) h1
      rw [map_mul, IsLocalization.Away.lift_eq, map_one] at h2
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_X, chartPt,
        Fin.cons_zero, Fin.cons_succ, one_mul] at h2 ⊢
      linear_combination (algebraMap (MvPolynomial (Fin t) k)
        (PrincipalOpenRing k t (ProjChart.dehom k t P)) (X j)) * h2
  have hleft : ∀ z, g (ProjChart.projChartEquiv hP z) = z := fun z => DFunLike.congr_fun hcomp z
  have hbij := (ProjChart.projChartEquiv hP).bijective
  have : (g : _ → _) = (ProjChart.projChartEquiv hP).symm := by
    funext w
    obtain ⟨z, rfl⟩ := hbij.2 w
    rw [hleft]; simp
  rw [this]
  exact (ProjChart.projChartEquiv hP).symm.bijective

end LocalModel
end ChowlaDraft
