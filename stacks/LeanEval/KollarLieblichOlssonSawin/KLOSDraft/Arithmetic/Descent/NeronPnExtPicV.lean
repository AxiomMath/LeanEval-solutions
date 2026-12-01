module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtBC

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `Pic` of the base change of an open of `𝔸ⁿ` is torsion
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

theorem isPullback_mvPoly (n : ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap k K))))
      (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))) (specExt k K) := by
  letI : Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) K) :=
    MvPolynomial.algebraMvPolynomial
  have h := CommRingCat.isPushout_of_isPushout k K (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) K)
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ h).flip

theorem picK_of_open_spec_aux {n : ℕ} {V : Scheme.{u}}
    (ι : V ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) k))) [IsOpenImmersion ι] :
    ∀ x : (bcK K (ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))).picardGroup,
      IsOfFinAddOrder x := by
  have hP := isPullback_mvPoly (k := k) K n
  generalize hmp : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) (algebraMap k K))) = mp
    at hP
  set s' := ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) with hs'
  let j : bcK K s' ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) K)) :=
    hP.lift (pullback.fst s' (specExt k K) ≫ ι) (pullback.snd s' (specExt k K)) (by
      rw [Category.assoc]; exact pullback.condition)
  have hj1 : j ≫ mp = pullback.fst s' (specExt k K) ≫ ι := hP.lift_fst _ _ _
  have hj2 : j ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) =
      pullback.snd s' (specExt k K) := hP.lift_snd _ _ _
  have hL : IsPullback j (pullback.fst s' (specExt k K)) mp ι := by
    have outer : IsPullback (j ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))))
        (pullback.fst s' (specExt k K)) (specExt k K) s' := by
      rw [hj2]; exact (IsPullback.of_hasPullback s' (specExt k K)).flip
    exact IsPullback.of_right outer hj1 hP.flip
  haveI : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hL.flip ‹_›
  intro x
  exact isOfFinAddOrder_open_spec j x

theorem picK_of_open_spec {n : ℕ} {V : Scheme.{u}}
    (ι : V ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) k))) [IsOpenImmersion ι] :
    ∀ x : (bcK K ((ι ≫ KLOS.Ji.chart k n) ≫ Pn.toSpec k n)).picardGroup, IsOfFinAddOrder x := by
  rw [Category.assoc, chart_comp]
  exact picK_of_open_spec_aux K ι

end KLOS.Descent.PnExt

end
